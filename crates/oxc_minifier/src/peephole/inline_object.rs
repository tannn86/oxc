use rustc_hash::FxHashMap;

use oxc_ast::{StaticPropertyName, ast::*};
use oxc_ecmascript::{
    constant_evaluation::{ConstantEvaluation, ConstantValue, IsLiteralValue},
    side_effects::MayHaveSideEffects,
};
use oxc_span::GetSpan;
use oxc_syntax::number::ToJsString;

use super::PeepholeOptimizations;
use crate::{TraverseCtx, generated::ancestor::Ancestor, symbol_value::FreshValueKind};

pub struct ObjectReads<'a> {
    state: ReadState,
    properties: FxHashMap<StaticPropertyName<'a>, Property<'a>>,
}

enum ReadState {
    Collecting(usize),
    Ready,
}

#[derive(Default)]
struct Property<'a> {
    reads: usize,
    value: Option<ConstantValue<'a>>,
}

impl<'a> ObjectReads<'a> {
    fn register(
        ident: &BindingIdentifier<'a>,
        object: &ObjectExpression<'a>,
        ctx: &mut TraverseCtx<'a>,
    ) {
        let symbol_id = ident.symbol_id();
        let usage = ctx.state.symbols.usage(symbol_id);
        if object.properties.is_empty()
            || ctx.is_tree_shake_only()
            || !usage.has_reads()
            || usage.has_writes()
            || usage.has_only_member_write_target_reads()
            || ctx.state.symbols.is_implicitly_observable(symbol_id)
            || !matches!(
                ctx.ancestor(1),
                Ancestor::ProgramBody(_)
                    | Ancestor::FunctionBodyStatements(_)
                    | Ancestor::StaticBlockBody(_)
            )
            || !PeepholeOptimizations::can_remove_unused_declarators(ctx)
            || !ctx.scoping().symbol_redeclarations(symbol_id).is_empty()
            || !object.is_literal_value(false, ctx)
        {
            return;
        }
        ctx.state.symbols.object_reads.insert(
            symbol_id,
            Self { state: ReadState::Collecting(0), properties: FxHashMap::default() },
        );
    }

    pub(super) fn finish_pass(ctx: &mut TraverseCtx<'a>) {
        ctx.state.symbols.register_objects = false;
        let scoping = ctx.scoping.scoping();
        let mut revisit = false;
        ctx.state.symbols.object_reads.retain(|&symbol_id, object| {
            let ReadState::Collecting(count) = &mut object.state else { return false };
            if *count != 0 && *count == scoping.get_resolved_reference_ids(symbol_id).len() {
                object.state = ReadState::Ready;
                revisit = true;
            } else {
                *count = 0;
                object.properties.clear();
            }
            true
        });
        if revisit {
            ctx.notice_change();
        }
    }

    fn key(member: &MemberExpression<'a>) -> Option<StaticPropertyName<'a>> {
        match member {
            MemberExpression::ComputedMemberExpression(computed)
                if let Expression::NumericLiteral(number) = &computed.expression =>
            {
                Some(StaticPropertyName::Owned(number.value.to_js_compact_str()))
            }
            _ => member.static_property_info().map(|(_, name)| name.into()),
        }
    }

    pub(super) fn visit_read(expr: &mut Expression<'a>, ctx: &mut TraverseCtx<'a>) {
        if ctx.state.symbols.object_reads.is_empty() {
            return;
        }
        let member = match expr {
            Expression::ChainExpression(chain) => chain.expression.as_member_expression(),
            _ => expr.as_member_expression(),
        };
        let Some(member) = member else { return };
        let Expression::Identifier(ident) = member.object() else { return };
        let Some(symbol_id) = ctx.scoping().get_reference(ident.reference_id()).symbol_id() else {
            return;
        };
        if !ctx
            .state
            .symbols
            .value(symbol_id)
            .is_some_and(|value| value.kind == FreshValueKind::Object)
            || PeepholeOptimizations::is_delete_argument(ctx)
        {
            return;
        }
        let is_module = ctx.source_type().is_module();
        let Some(object) = ctx.state.symbols.object_reads.get_mut(&symbol_id) else { return };
        let Some(name) = Self::key(member) else { return };
        match &mut object.state {
            ReadState::Collecting(count) => {
                if !is_module
                    && ctx
                        .ancestry
                        .ancestors()
                        .any(|ancestor| matches!(ancestor, Ancestor::WithStatementBody(_)))
                {
                    return;
                }
                *count += 1;
                object.properties.entry(name).or_default().reads += 1;
            }
            ReadState::Ready => {
                if let Some(value) =
                    object.properties.get(&name).and_then(|entry| entry.value.clone())
                {
                    let replacement = ctx.value_to_expr(expr.span(), value);
                    ctx.replace_expression(expr, replacement);
                }
            }
        }
    }

    fn resolve(&mut self, object: &ObjectExpression<'a>, ctx: &TraverseCtx<'a>) -> Option<()> {
        for property in &object.properties {
            let ObjectPropertyKind::ObjectProperty(property) = property else { return None };
            let name = property.key.literal_name()?;
            if name == "__proto__"
                || !property.value.is_literal_value(false, ctx)
                || property.value.may_have_side_effects(ctx)
            {
                return None;
            }
            if let Some(entry) = self.properties.get_mut(&name) {
                entry.value = Some(property.value.evaluate_value(ctx)?);
            }
        }
        self.properties.values().all(|entry| entry.value.is_some()).then_some(())
    }
}

impl Property<'_> {
    fn should_inline(&self, key_len: usize) -> bool {
        if self.reads == 1 {
            return true;
        }
        let access_size = key_len + 2;
        let budget = access_size + 2 * access_size / (self.reads - 1);
        match self.value.as_ref().unwrap() {
            ConstantValue::String(value) => {
                PeepholeOptimizations::is_escaped_template_literal_shorter(*value, budget - 1)
            }
            ConstantValue::Number(value) => {
                PeepholeOptimizations::number_literal_source_len(*value)
                    .is_some_and(|len| len <= budget)
            }
            ConstantValue::BigInt(_) => false,
            ConstantValue::Null => budget >= 4,
            ConstantValue::Undefined => budget >= 6,
            ConstantValue::Boolean(_) => true,
        }
    }
}

impl<'a> PeepholeOptimizations {
    pub(super) fn init_object_properties(
        ident: &BindingIdentifier<'a>,
        object: &mut ObjectExpression<'a>,
        ctx: &mut TraverseCtx<'a>,
    ) {
        if ctx.state.symbols.register_objects {
            ObjectReads::register(ident, object, ctx);
            return;
        }
        let symbol_id = ident.symbol_id();
        let Some(reads) = ctx.state.symbols.object_reads.get(&symbol_id) else { return };
        if matches!(reads.state, ReadState::Collecting(_)) {
            return;
        }
        let mut reads = ctx.state.symbols.object_reads.remove(&symbol_id).unwrap();
        let frame = ctx.state.body_frames.last();
        if ctx.state.symbols.seen_references.has_bit(symbol_id.index())
            || frame.annex_b_functions.contains(&ident.name)
            || (frame.hoisted_var_inlining_unsafe
                && !Self::only_reachable_after_init(symbol_id, ctx))
            || reads.resolve(object, ctx).is_none()
        {
            return;
        }

        for (name, entry) in &mut reads.properties {
            if !entry.should_inline(name.as_js_str().len()) {
                entry.value = None;
            }
        }
        if reads.properties.values().any(|entry| entry.value.is_none()) {
            object.properties.retain(|property| {
                let ObjectPropertyKind::ObjectProperty(property) = property else { unreachable!() };
                let name = property.key.literal_name().unwrap();
                if reads.properties.get(&name).is_some_and(|entry| entry.value.is_none()) {
                    return true;
                }
                ctx.drop_expression(&property.value);
                ctx.notice_change();
                false
            });
        }
        ctx.state.symbols.object_reads.insert(symbol_id, reads);
    }
}
