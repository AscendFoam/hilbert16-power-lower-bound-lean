import Paper.Certificate.TemplateArithmeticTrace
import Paper.Certificate.Replay.Shared

/-!
# Construction of arithmetic replay evidence

Source: `literature/source/verify_template.py:17–81`. The elaborator computes proposed
integer witnesses and emits applications of the original `ArithmeticReplay` constructors.
The kernel checks every multiplication, remainder, guard and finite index; computation in
this metaprogram is not an axiom or a proof premise.
-/

namespace Hilbert16.Certificate.ArithmeticReplay.Construct
open IntervalProgram

/-- A reflected comparison supplies the active Taylor guard. -/
theorem activeGuard (q : ℤ) (h : decide (1 < q) = true) : 1 < q := of_decide_eq_true h

/-- A reflected comparison supplies the halted Taylor guard, including equality at one. -/
theorem haltedGuard (q : ℤ) (h : decide (q ≤ 1) = true) : q ≤ 1 := of_decide_eq_true h

/-- Reflection for the nonzero exponential branch. -/
theorem nonzeroGuard (x : ℤ) (h : decide (x = 0) = false) : x ≠ 0 :=
  of_decide_eq_false h

/-- Reflection for the inclusive negative cutoff. -/
theorem cutoffGuard (x : ℤ) (h : decide (x ≤ -(bits : ℤ) * scale) = true) :
    x ≤ -(bits : ℤ) * scale := of_decide_eq_true h

/-- Reflection for the branch above the cutoff. -/
theorem reducedGuard (x : ℤ) (h : decide (x ≤ -(bits : ℤ) * scale) = false) :
    ¬ x ≤ -(bits : ℤ) * scale := of_decide_eq_false h

/-- Positive inputs cannot enter the reciprocal branch. -/
theorem positiveGuard (x : ℤ) (h : decide (0 ≤ x) = true) : ¬ x < 0 :=
  not_lt.mpr (of_decide_eq_true h)

/-- Negative inputs cannot enter the identity branch. -/
theorem negativeGuard (x : ℤ) (h : decide (x < 0) = true) : ¬ 0 ≤ x :=
  not_le.mpr (of_decide_eq_true h)

/-- A finite literal table with its zero entry exposed. -/
def literalCons (α : Type) (n : ℕ) (x : α) (xs : Fin n → α) : Fin (n+1) → α :=
  Fin.cases x xs

/-- The empty literal table. -/
def literalEmpty (α : Type) : Fin 0 → α := Fin.elim0

/-- Distinct Boolean modes make the unused evidence field vacuous. -/
theorem boolMismatch (a b : Bool) (h : decide (a = b) = false) (e : a = b) : False :=
  (of_decide_eq_false h) e

meta section
open Lean Meta Elab Tactic
open Replay.Shared (c zi nn rz rn rb pair rp state S)

/-- Produce the original signed floor constructor, exposing the remainder certificate. -/
def floorEvidence (n d : Int) : Expr :=
  let q := n / d
  let r := n % d
  c ``ArithmeticReplay.floor
    #[zi n, zi d, zi q, zi (q*d), nn d.toNat, nn r.toNat,
      rz d, rz (q*d), rz n, rb true]

/-- Upward rounding certifies the floor of the negative numerator. -/
def ceilingEvidence (n d : Int) : Expr :=
  c ``ArithmeticReplay.ceiling #[zi n, zi d, zi (-((-n)/d)), floorEvidence (-n) d]

/-- Four-corner multiplication retains the original association and both directions. -/
def mulEvidence (X Y : Int × Int) : (Int × Int) × Expr := Id.run do
  let m := min (min (X.1*Y.1) (X.1*Y.2)) (min (X.2*Y.1) (X.2*Y.2))
  let M := max (max (X.1*Y.1) (X.1*Y.2)) (max (X.2*Y.1) (X.2*Y.2))
  let O := (m/S, -((-M)/S))
  return (O, c ``ArithmeticReplay.mul
    #[pair X, pair Y, pair O, zi m, zi M, rz m, rz M,
      floorEvidence m S, ceilingEvidence M S])

/-- The original directed square, with two scalar certificates. -/
def squareEvidence (X : Int × Int) : (Int × Int) × Expr :=
  let O := (X.1*X.1/S, -((-X.2*X.2)/S))
  (O, c ``ArithmeticReplay.square #[pair X, pair O,
    floorEvidence (X.1*X.1) S, ceilingEvidence (X.2*X.2) S])

/-- The reciprocal, taken before any squares. -/
def reciprocalEvidence (X : Int × Int) : (Int × Int) × Expr :=
  let O := (S*S/X.2, -((-S*S)/X.1))
  (O, c ``ArithmeticReplay.reciprocal #[pair X, pair O,
    floorEvidence (S*S) X.2, ceilingEvidence (S*S) X.1])

/-- Literal finite functions keep every entry, including repeated halted states. -/
def tuple (ty : Expr) (xs : Array Expr) : Expr := Id.run do
  let mut e := c ``literalEmpty #[ty]
  for j in [:xs.size] do
    let i := xs.size - 1 - j
    e := c ``literalCons #[ty, nn j, xs[i]!, e]
  return e

/-- Dependent finite elimination checks each entry at its original index. -/
partial def allFin (motive : Expr) (proofs : Array Expr) : MetaM Expr := do
  if proofs.isEmpty then
    return ← withLocalDeclD `i (mkApp (mkConst ``Fin) (nn 0)) fun i => do
      let body ← mkAppOptM ``Fin.elim0 #[some (mkApp motive i), some i]
      mkLambdaFVars #[i] body
  let n := proofs.size - 1
  let tailMotive ← withLocalDeclD `i (mkApp (mkConst ``Fin) (nn n)) fun i => do
    mkLambdaFVars #[i] (mkApp motive (mkApp2 (mkConst ``Fin.succ) (nn n) i))
  let tail ← if n = 0 then
      withLocalDeclD `i (mkApp (mkConst ``Fin) (nn 0)) fun i => do
        let body ← mkAppOptM ``Fin.elim0 #[some (mkApp tailMotive i), some i]
        mkLambdaFVars #[i] body
    else allFin tailMotive (proofs.extract 1 proofs.size)
  let u ← withLocalDeclD `i (mkApp (mkConst ``Fin) (nn (n+1))) fun i =>
    getLevel (mkApp motive i)
  return mkAppN (mkConst ``Fin.cases [u]) #[nn n, motive, proofs[0]!, tail]

/-- Generate evidence for all 48 guarded steps and the original sign reconstruction. -/
def expEvidence (x : Int) : MetaM ((Int × Int) × Expr) := do
  if x = 0 then
    return ((S,S), c ``ArithmeticReplay.expZero #[zi x, rz 0])
  let hz := c ``nonzeroGuard #[zi x, rb false]
  if x ≤ -960*S then
    return ((0,1), c ``ArithmeticReplay.expCutoff
      #[zi x, hz, c ``cutoffGuard #[zi x, rb true]])
  let a := x.natAbs
  let r := a.size - 940
  let d := S * (2^r : Nat)
  let mut k := 0
  let mut p := S
  let mut q := S
  let mut lo := S
  let mut hi := S
  let mut states := #[state k p q lo hi]
  let mut steps := #[]
  for _ in [:48] do
    let st := state k p q lo hi
    if q ≤ 1 then
      steps := steps.push (c ``ArithmeticReplay.taylorHalted
        #[nn a, zi d, st, c ``haltedGuard #[zi q, rb true]])
    else
      let p' := p*a / (d*(k+1))
      let q' := -((-q*a)/(d*(k+1)))
      steps := steps.push (c ``ArithmeticReplay.taylorActive
        #[nn a, zi d, st, zi p', zi q', zi (lo+p'), zi (hi+q'),
          c ``activeGuard #[zi q, rb true], rz (lo+p'), rz (hi+q'),
          floorEvidence (p*a) (d*(k+1)), ceilingEvidence (q*a) (d*(k+1))])
      k := k+1
      p := p'
      q := q'
      lo := lo+p'
      hi := hi+q'
    states := states.push (state k p q lo hi)
  let st := tuple (mkConst ``TaylorState) states
  let taylorMotive ← withLocalDeclD `i (mkApp (mkConst ``Fin) (nn 48)) fun i => do
    let req := c ``ArithmeticReplayRequest.taylor #[nn a, zi d,
      mkApp st (mkApp2 (mkConst ``Fin.castSucc) (nn 48) i),
      mkApp st (mkApp2 (mkConst ``Fin.succ) (nn 48) i)]
    mkLambdaFVars #[i] (mkApp (mkConst ``ArithmeticReplay) req)
  let ht ← allFin taylorMotive steps
  let X := (lo,hi+1)
  let (Y,hy) := if x < 0 then reciprocalEvidence X else (X,rp X)
  let mut sqs := #[pair Y]
  let mut sqSteps := #[]
  let mut O := Y
  for _ in [:r] do
    let (next,h) := squareEvidence O
    sqs := sqs.push (pair next)
    sqSteps := sqSteps.push h
    O := next
  let sq := tuple (mkConst ``ScaledInterval) sqs
  let squareMotive ← withLocalDeclD `i (mkApp (mkConst ``Fin) (nn r)) fun i => do
    let req := c ``ArithmeticReplayRequest.square
      #[mkApp sq (mkApp2 (mkConst ``Fin.castSucc) (nn r) i),
        mkApp sq (mkApp2 (mkConst ``Fin.succ) (nn r) i)]
    mkLambdaFVars #[i] (mkApp (mkConst ``ArithmeticReplay) req)
  let hs ← if r = 0 then
      withLocalDeclD `i (mkApp (mkConst ``Fin) (nn 0)) fun i => do
        let body ← mkAppOptM ``Fin.elim0 #[some (mkApp squareMotive i), some i]
        mkLambdaFVars #[i] body
    else allFin squareMotive sqSteps
  let hpos ← withLocalDeclD `h (← mkAppM ``LE.le #[zi 0, zi x]) fun h => do
    let body ← if x < 0 then
        mkAppOptM ``False.elim #[some (← mkEq (pair Y) (pair X)),
          some (mkApp (c ``negativeGuard #[zi x,rb true]) h)]
      else pure (rp X)
    mkLambdaFVars #[h] body
  let hneg ← withLocalDeclD `h (← mkAppM ``LT.lt #[zi x, zi 0]) fun h => do
    let body ← if x < 0 then pure hy else
      mkAppOptM ``False.elim #[some (mkApp (mkConst ``ArithmeticReplay)
        (c ``ArithmeticReplayRequest.reciprocal #[pair X,pair Y])),
        some (mkApp (c ``positiveGuard #[zi x,rb true]) h)]
    mkLambdaFVars #[h] body
  return (O, c ``ArithmeticReplay.expReduced
    #[zi x,zi d,nn a,nn r,st,pair X,pair Y,pair O,sq,hz,
      c ``reducedGuard #[zi x,rb false],rn a,rn r,rz d,
      Replay.Shared.refl (mkConst ``TaylorState) states[0]!,rp X,hpos,rp Y,rp O,ht,hneg,hs])

elab "arithmetic_exp " x:term:max : tactic => do
  let v ← Replay.Shared.readInt x
  let (_,pf) ← expEvidence v
  (← getMainGoal).assign pf
  replaceMainGoal []

elab "arithmetic_mul " a:term:max b:term:max d:term:max e:term:max : tactic => do
  let vals ← #[a,b,d,e].mapM Replay.Shared.readInt
  let (_,pf) := mulEvidence (vals[0]!,vals[1]!) (vals[2]!,vals[3]!)
  (← getMainGoal).assign pf
  replaceMainGoal []

/-- Interval evidence always carries both full signed endpoint requests. -/
def intervalEvidence (X : Int × Int) : MetaM ((Int × Int) × Expr) := do
  let (L,hl) ← expEvidence X.1
  let (H,hh) ← if X.1 = X.2 then pure (L,hl) else expEvidence X.2
  return ((L.1,H.2), c ``ArithmeticReplay.expInterval #[pair X,pair L,pair H,hl,hh])

/-- Prove a finite dependent field by cases on its original finite index. -/
def finiteField (ty : Expr) (proofs : Array Expr) : MetaM Expr := do
  let ty ← whnf ty
  unless ty.isForall do throwError "expected a finite dependent field"
  let motive := Expr.lam ty.bindingName! ty.bindingDomain! ty.bindingBody! .default
  allFin motive proofs

/-- The complete template evidence constructor, over the actual source input expressions. -/
def traceEvidence (target : Expr) : MetaM Expr := do
  let args := target.getAppArgs
  unless args.size = 7 do throwError "expected TemplateArithmeticTrace"
  let N ← unsafe evalExpr Nat (mkConst ``Nat) args[0]!
  let A ← unsafe evalExpr (Int × Int) (mkConst ``ScaledInterval) args[1]!
  let G ← unsafe evalExpr (Int × Int) (mkConst ``ScaledInterval) args[2]!
  let Z ← unsafe evalExpr (Int × Int) (mkConst ``ScaledInterval) args[5]!
  let mode ← unsafe evalExpr Bool (mkConst ``Bool) args[6]!
  let C ← unsafe evalExpr (Fin N → Int × Int) (← inferType args[3]!) args[3]!
  let B ← unsafe evalExpr (Fin N → Int × Int) (← inferType args[4]!) args[4]!
  let (E,hE) ← intervalEvidence Z
  let mut scaled := #[]
  let mut decay := #[]
  let mut weighted := #[]
  let mut summand := #[]
  let (initial,hInitial) := if mode then mulEvidence G A else (G,rp G)
  let mut prefixes := #[pair initial]
  let mut total := initial
  let mut scaledProofs := #[]
  let mut decayProofs := #[]
  let mut weightedProofs := #[]
  let mut summandProofs := #[]
  let mut stepProofs := #[]
  for i in List.finRange N do
    let (t,ht) := mulEvidence (B i) E
    let (u,hu) ← intervalEvidence (-t.2,-t.1)
    let (v,hv) := mulEvidence (C i) u
    let (w,hw) := if mode then mulEvidence v (A.1-t.2,A.2-t.1) else (v,rp v)
    scaled := scaled.push (pair t)
    decay := decay.push (pair u)
    weighted := weighted.push (pair v)
    summand := summand.push (pair w)
    total := (total.1+w.1,total.2+w.2)
    prefixes := prefixes.push (pair total)
    scaledProofs := scaledProofs.push ht
    decayProofs := decayProofs.push hu
    weightedProofs := weightedProofs.push hv
    summandProofs := summandProofs.push hw
    stepProofs := stepProofs.push (rp total)
  let (outerArg,hArg) := mulEvidence A Z
  let (outer,hOuter) ← intervalEvidence outerArg
  let mut result := c ``TemplateArithmeticTrace.mk (args ++
    #[pair E,pair outerArg,pair outer,tuple (mkConst ``ScaledInterval) scaled,
      tuple (mkConst ``ScaledInterval) decay,tuple (mkConst ``ScaledInterval) weighted,
      tuple (mkConst ``ScaledInterval) summand,tuple (mkConst ``ScaledInterval) prefixes,hE])
  for proofs in #[scaledProofs,decayProofs,weightedProofs] do
    let ty ← whnf (← inferType result)
    result := mkApp result (← finiteField ty.bindingDomain! proofs)
  for (required,proofs,finite) in
      #[(true,summandProofs,true),(false,summandProofs,true),
        (true,#[hInitial],false),(false,#[hInitial],false)] do
    let ty ← whnf (← inferType result)
    let fieldTy ← whnf ty.bindingDomain!
    let pf ← withLocalDeclD `h fieldTy.bindingDomain! fun h => do
      let bodyTy := fieldTy.bindingBody!.instantiate1 h
      let body ← if mode = required then
          if finite then finiteField bodyTy proofs else pure proofs[0]!
        else mkAppOptM ``False.elim #[some bodyTy,
          some (c ``boolMismatch #[mkConst (if mode then ``Bool.true else ``Bool.false),
            mkConst (if required then ``Bool.true else ``Bool.false),rb false,h])]
      mkLambdaFVars #[h] body
    result := mkApp result pf
  let ty ← whnf (← inferType result)
  result := mkApp result (← finiteField ty.bindingDomain! stepProofs)
  return mkAppN result #[hArg,hOuter]

elab "arithmetic_trace" : tactic => do
  let goal ← getMainGoal
  let target ← whnf (← goal.getType)
  goal.assign (← traceEvidence target)
  replaceMainGoal []

end
end Hilbert16.Certificate.ArithmeticReplay.Construct
