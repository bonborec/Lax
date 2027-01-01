import Lax715214Proofs.Enumeration
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Assumption
import Lean.Meta.Tactic.Apply

namespace Lax715214Proofs

theorem Small.lift {I α : Type} [Pack α] [Ranked α] {C : Context I} {x : I → ℕ}
    (h : Small C x) (s : I → Finset α) : Small (C.bind s) (fun j => x j.1) :=
  h.extend _ _

open Lean Meta Elab Tactic

/-- Move a computation independent of the last bound variable out of
a comprehension. The function to lift can involve several projections. -/
private def liftBinder (g : MVarId) (ctx f : Expr) (can : Bool) : MetaM (Option MVarId) := do
  unless ctx.isAppOf ``Context.bind do return none
  let s := ctx.appArg!
  let c := ctx.appFn!.appArg!
  let i := ctx.getAppArgs[1]!
  let j := (← inferType f).bindingDomain!
  withLocalDeclD `j j fun y => withLocalDeclD `i i fun x => do
    let body := (mkApp f y).headBeta
    let reduced := body.replace fun e =>
      if e.isAppOfArity ``Sigma.fst 3 && e.appArg! == y then some x else none
    if reduced.containsFVar y.fvarId! then return none
    let prev ← mkLambdaFVars #[x] reduced
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM (if can then ``Can else ``Small) #[c,prev])
    let pf ← mkAppM (if can then ``Can.lift else ``Small.lift) #[goal,s]
    unless ← isDefEq (← inferType pf) (← g.getType) do return none
    g.assign pf
    return some goal.mvarId!

private def canRules (body : Expr) : List Name := Id.run do
  if body.isForall then
    if body.bindingBody!.hasLooseBVar 0 then return [``Can.all] else return [``Can.imp,``Can.all]
  match body.getAppFn.constName? with
  | some ``And => return [``Can.and]
  | some ``Or => return [``Can.or]
  | some ``Not => return [``Can.not]
  | some ``Ne => return [``Can.not]
  | some ``Iff => return [``Can.iffTest]
  | some ``Eq => return [``Can.eq]
  | some ``Exists => return [``Can.ex]
  | some ``HAdd.hAdd => return [``Can.add]
  | some ``HSub.hSub => return [``Can.sub]
  | some ``HMul.hMul => return [``Can.mul]
  | some ``HPow.hPow => return [``Can.pow]
  | some ``LE.le => return [``Can.le,``Can.subset]
  | some ``LT.lt => return [``Can.lt]
  | some ``GT.gt => return [``Can.lt]
  | some ``GE.ge => return [``Can.le]
  | some ``ite => return [``Can.ite]
  | some ``Prod.mk => return [``Can.pair]
  | some ``Prod.fst => return [``Can.fst]
  | some ``Prod.snd => return [``Can.snd]
  | some ``Subtype.val => return [``Can.member]
  | some ``bit => return [``Can.toBit]
  | some ``List.nil => return [``Can.nil]
  | some ``List.cons => return [``Can.cons]
  | some ``List.append => return [``Can.append]
  | some ``HAppend.hAppend => return [``Can.append]
  | some ``List.drop => return [``Can.drop]
  | some ``List.tail => return [``Can.tail]
  | some ``List.length => return [``Can.length]
  | some ``List.reverse => return [``Can.reverse]
  | some ``List.toFinset => return [``Can.toFinset]
  | some ``elems => return [``Can.elems]
  | some ``Membership.mem => return [``Can.mem,``Can.memList]
  | some ``HasSubset.Subset => return [``Can.subset]
  | some ``Disjoint => return [``Can.disjoint]
  | some ``EmptyCollection.emptyCollection => return [``Can.empty]
  | some ``Singleton.singleton => return [``Can.singleton]
  | some ``Insert.insert => return [``Can.insert]
  | some ``Union.union => return [``Can.union]
  | some ``Inter.inter => return [``Can.inter]
  | some ``SDiff.sdiff => return [``Can.sdiff]
  | some ``SProd.sprod => return [``Can.product]
  | some ``Finset.erase => return [``Can.erase]
  | some ``Finset.range => return [``Can.range]
  | some ``Finset.image => return [``Can.image]
  | some ``Finset.biUnion => return [``Can.biUnion]
  | some ``Finset.filter => return [``Can.filter]
  | some ``Finset.card => return [``Can.card]
  | some ``Finset.Nonempty => return [``Can.nonempty]
  | some ``Finset.powerset => return [``Can.powerset]
  | some ``choices => return [``Can.choices]
  | _ => return []

private def tryRules (g : MVarId) (rules : List Name) : MetaM (Option (List MVarId)) := do
  for r in rules do
    let saved ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels r)
      return some gs
    catch _ => saved.restore
  return none

private def canStep (g : MVarId) (extra : List Name) : MetaM (Option (List MVarId)) :=
  g.withContext do
    let type := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let can := type.isAppOf ``Can
    let small := type.isAppOf ``Small
    unless can || small do return none
    if ← withReducibleAndInstances g.assumptionCore then return some []
    let f := type.appArg!
    let c := type.appFn!.appArg!
    if let some prev ← liftBinder g c f can then return some [prev]
    let body := (mkApp f (.bvar 0)).headBeta.consumeMData
    if !body.hasLooseBVars then
      let rules := if can then [``Can.lit,``Can.prop] else [``Small.lit]
      if let some gs ← tryRules g rules then return some gs
    if can then
      if let some gs ← tryRules g (canRules body) then return some gs
    else
      if let some gs ← tryRules g [``Small.add,``Small.mul,``Small.pow,``Small.par] then return some gs
    tryRules g extra

private partial def canSolve (g : MVarId) (extra : List Name) : MetaM (List MVarId) :=
  withIncRecDepth do
    if ← g.isAssigned then return []
    let some gs ← canStep g extra | return [g]
    let mut pending := []
    for g' in gs do
      pending := pending ++ (← canSolve g' extra)
    return pending

/-- Apply the closure properties of parameterized computation. -/
syntax (name := fptTac) "fpt" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| fpt $[[$args:ident,*]]?) => do
    let mut rules := #[]
    if let some ids := args then
      for id in ids.getElems do
        rules := rules.push (← realizeGlobalConstNoOverloadWithInfo id)
    liftMetaTactic fun g => canSolve g rules.toList

end Lax715214Proofs
