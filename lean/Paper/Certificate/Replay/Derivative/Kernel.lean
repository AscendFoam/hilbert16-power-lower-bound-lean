import Paper.Certificate.Replay.Shared
import Paper.Certificate.TemplateProgram
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Defs

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
/-!
# Derivative replay support

Source: `literature/source/verify_template.py:17–81,99–108`.
Reuse the landed `Replay.Shared` signed quotient, guarded Taylor and square proofs.
The local elaborator constructs their ordinary proof applications, retaining all 48
updates, all branch tests and the exact original input. It never introduces an axiom.
The displayed expression definitions are precisely the original numerator statement.
-/
namespace Hilbert16.Certificate.Replay.Derivative
open IntervalProgram TemplateProgram

/-- Integer quotient check using only multiplication and order. -/
def floorOK (n d q : ℤ) : Prop := 0 < d ∧ q * d ≤ n ∧ n < q * d + d
instance (n d q : ℤ) : Decidable (floorOK n d q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem floor_sound {n d q : ℤ} (h : floorOK n d q) : n / d = q :=
  (Int.ediv_eq_iff_of_pos h.1).mpr h.2

theorem ceil_sound {n d q : ℤ} (h : floorOK (-n) d (-q)) : ceilDiv n d = q := by
  unfold ceilDiv
  rw [floor_sound h, neg_neg]

/-- The original four-corner multiplication, certified by quotient bounds. -/
def mulOK (X Y Z : ScaledInterval) : Bool := decide (
  floorOK (min (min (X.1*Y.1) (X.1*Y.2)) (min (X.2*Y.1) (X.2*Y.2))) scale Z.1 ∧
  floorOK (-(max (max (X.1*Y.1) (X.1*Y.2)) (max (X.2*Y.1) (X.2*Y.2)))) scale (-Z.2))

theorem mul_sound (X Y Z : ScaledInterval) (h : mulOK X Y Z = true) : mul X Y = Z := by
  have h := of_decide_eq_true h
  exact Prod.ext (floor_sound h.1) (ceil_sound h.2)

/-- Connect the actual singleton or two-endpoint exponential branch. -/
theorem interval_sound (l h : ℤ) (L H : ScaledInterval)
    (hl : expAt l = L) (hh : expAt h = H) : expInterval (l,h) = (L.1,H.2) := by
  by_cases e : l = h
  · subst h
    have eq : L = H := hl.symm.trans hh
    simp only [expInterval, ↓reduceIte, hl, eq]
  · simp only [expInterval, e, ↓reduceIte, hl, hh]

/-- An original rounded term, including the A-minus-t factor in derivative mode. -/
def term (Z : ScaledInterval) (derivative : Bool) (i : Fin 49) : ScaledInterval :=
  let t := mul (exponentInterval i) (expInterval Z)
  let q := mul (coefficientInterval i) (expInterval (neg t))
  if derivative then mul q (sub aInterval t) else q

/-- The original initializer and exact sum of already rounded derivative terms. -/
def total (Z : ScaledInterval) : ScaledInterval :=
  let I := mul gammaInterval aInterval
  (I.1 + (List.ofFn fun i ↦ (term Z true i).1).sum,
   I.2 + (List.ofFn fun i ↦ (term Z true i).2).sum)

def corners (T V : ScaledInterval) : ScaledInterval :=
  (min (min (T.1 * V.1) (T.1 * V.2)) (min (T.2 * V.1) (T.2 * V.2)),
   max (max (T.1 * V.1) (T.1 * V.2)) (max (T.2 * V.1) (T.2 * V.2)))

def numerators (Z : ScaledInterval) : ScaledInterval :=
  corners (total Z) (expInterval (mul aInterval Z))

/-- Exactly the frozen numerator-reserve statement at one original bracket index. -/
def Margin (k : Fin 183) : Prop :=
  let U := rightInterval k
  let W : ScaledInterval := ((leftInterval k).1, U.2)
  let P := evalF 49 aInterval gammaInterval coefficientInterval exponentInterval U false
  let Q := evalF 49 aInterval gammaInterval coefficientInterval exponentInterval (neg U) false
  let J := numerators W
  let K := numerators (neg W)
  if Q.2 < P.1 then 2 * scale ≤ J.1 + K.1 else J.2 + K.2 ≤ -(2 * scale)

meta section
namespace Emit
open Lean Elab Tactic

def app (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs
def zi (x : Int) : Expr := mkIntLit x
def nn (x : Nat) : Expr := mkNatLit x
def refl (ty x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty x
def rz (x : Int) : Expr := refl (mkConst ``Int) (zi x)
def rn (x : Nat) : Expr := refl (mkConst ``Nat) (nn x)
def rb (x : Bool) : Expr := refl (mkConst ``Bool) (mkConst (if x then ``Bool.true else ``Bool.false))
def pair (x : Int × Int) : Expr := mkAppN (mkConst ``Prod.mk [0,0])
  #[mkConst ``Int, mkConst ``Int, zi x.1, zi x.2]
def rp (x : Int × Int) : Expr := refl (mkConst ``ScaledInterval) (pair x)
def state (k : Nat) (p q l h : Int) : Expr := app ``TaylorState.mk #[nn k,zi p,zi q,zi l,zi h]
def S : Int := 2^960

def division (n d : Int) (up : Bool := false) : Expr := Id.run do
  let n' := if up then -n else n
  let q := n' / d
  let r := n' % d
  return app (if up then ``Shared.ceilCert else ``Shared.divCert)
    #[zi n, zi q, zi (q*d), nn d.toNat, nn r.toNat, rz (q*d), rz n', rb true]

def squareProof (v : Int × Int) : (Int × Int) × Expr := Id.run do
  let w := (v.1*v.1/S, -((-v.2*v.2)/S))
  return (w, app ``Shared.squareCert #[zi v.1, zi v.2, zi w.1, zi w.2,
    division (v.1*v.1) S, division (v.2*v.2) S true])

def expProof (x : Int) : (Int × Int) × Expr := Id.run do
  if x == 0 then return ((S,S), rp (S,S))
  if x ≤ -960*S then return ((0,1), app ``Shared.cutoffCert #[zi x, rb false, rb true])
  let a := x.natAbs
  let r := a.size - 940
  let d := S * (2^r : Nat)
  let mut k := 0
  let mut p := S
  let mut q := S
  let mut lo := S
  let mut hi := S
  let mut st := state k p q lo hi
  let mut pf := refl (mkConst ``TaylorState) st
  for j in [:48] do
    let old := st
    let step ← if q ≤ 1 then pure (app ``Shared.stepHalted #[nn a, zi d, st, rb true]) else do
      let p' := p * a / (d*(k+1))
      let q' := -((-q*a)/(d*(k+1)))
      let next := app ``Shared.stepActive #[nn a, nn k, zi d, zi p, zi q, zi lo, zi hi,
        zi p', zi q', zi (lo+p'), zi (hi+q'), rb false,
        division (p*a) (d*(k+1)), division (q*a) (d*(k+1)) true, rz (lo+p'), rz (hi+q')]
      k := k+1
      p := p'
      q := q'
      lo := lo+p'
      hi := hi+q'
      st := state k p q lo hi
      pure next
    pf := app ``Shared.iterateSucc #[nn a, zi d, nn j, old, st, pf, step]
  let X := (lo,hi+1)
  let ht := app ``Shared.reducedCert #[nn a, zi d, st, zi X.1, zi X.2, pf, rz lo, rz (hi+1)]
  let (Y,hy) := if x < 0 then
      let Y := (S*S/X.2, -((-S*S)/X.1))
      let recip := app ``Shared.reciprocalCert #[zi X.1, zi X.2, zi Y.1, zi Y.2,
        division (S*S) X.2, division (S*S) X.1 true]
      (Y,app ``Shared.negativeCert #[zi x,pair X,pair Y,rb true,recip])
    else (X,app ``Shared.positiveCert #[zi x,pair X,rb false])
  let mut V := Y
  let mut hs := rp Y
  for j in [:r] do
    let (W,hw) := squareProof V
    hs := app ``Shared.squareSucc #[nn j, pair Y, pair V, pair W, hs, hw]
    V := W
  return (V,app ``Shared.expCert #[zi x,nn a,nn r,zi d,pair X,pair Y,pair V,
    rb false,rb false,rn a,rn r,rz d,ht,hy,hs])

elab "derivative_exp " x:term:max : tactic => do
  let xv ← match x with
    | `(term| $n:num) => pure (Int.ofNat n.getNat)
    | `(term| (-$n:num)) => pure (-Int.ofNat n.getNat)
    | _ => throwError "expected signed integer literal"
  let (_,pf) := expProof xv
  (← getMainGoal).assign pf
  replaceMainGoal []
end Emit
end


end Hilbert16.Certificate.Replay.Derivative
