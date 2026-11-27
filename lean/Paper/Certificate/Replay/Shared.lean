import Paper.Certificate.IntervalProgram
import Mathlib.Tactic.NormNum.DivMod

/-!
# Kernel proof construction for the original integer interval program

Source: `literature/source/verify_template.py:17-81`. Every replay produces applications
of the theorems below and reflexivity proofs for integer multiplication, addition and
comparison. The metaprogram proposes values; the kernel checks all equations, guards,
48 Taylor steps and reconstruction steps. No native proof-evaluation axiom is used.
-/

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

namespace Hilbert16.Certificate.Replay.Shared
open Hilbert16.Certificate
open Hilbert16.Certificate.IntervalProgram

/-- A signed Euclidean division certificate; only multiplication, addition and a
natural-number comparison remain in each closed instance. -/
theorem divCert (n q m : ℤ) (d r : ℕ)
    (hm : q * (d : ℤ) = m) (hn : (r : ℤ) + m = n)
    (hr : Nat.blt r d = true) : n / (d : ℤ) = q := by
  exact (Mathlib.Meta.NormNum.isInt_ediv
    (show Mathlib.Meta.NormNum.IsInt n n from ⟨rfl⟩)
    (show Mathlib.Meta.NormNum.IsNat (d : ℤ) d from ⟨rfl⟩) hm hn hr).out

/-- The same certificate also proves the signed remainder. -/
theorem modCert (n q m : ℤ) (d r : ℕ)
    (hm : q * (d : ℤ) = m) (hn : (r : ℤ) + m = n)
    (hr : Nat.blt r d = true) : n % (d : ℤ) = (r : ℤ) := by
  exact (Mathlib.Meta.NormNum.isInt_emod
    (show Mathlib.Meta.NormNum.IsInt n n from ⟨rfl⟩)
    (show Mathlib.Meta.NormNum.IsNat (d : ℤ) d from ⟨rfl⟩) hm hn hr).out

/-- Upward division uses the certificate for the negative numerator. -/
theorem ceilCert (n q m : ℤ) (d r : ℕ)
    (hm : q * (d : ℤ) = m) (hn : (r : ℤ) + m = -n)
    (hr : Nat.blt r d = true) : ceilDiv n (d : ℤ) = -q :=
  congrArg Neg.neg (divCert (-n) q m d r hm hn hr)

/-- One active source update, exposing both independently rounded divisions. -/
theorem stepActive (a k : ℕ) (d p q lo hi p' q' lo' hi' : ℤ)
    (guard : decide (q ≤ 1) = false)
    (hp : p * (a : ℤ) / (d * ((k + 1 : ℕ) : ℤ)) = p')
    (hq : ceilDiv (q * (a : ℤ)) (d * ((k + 1 : ℕ) : ℤ)) = q')
    (hl : lo + p' = lo') (hh : hi + q' = hi') :
    taylorStep a d ⟨k, p, q, lo, hi⟩ = ⟨k+1, p', q', lo', hi'⟩ := by
  simp only [taylorStep, of_decide_eq_false guard, ↓reduceIte, hp, hq, hl, hh]

/-- The guarded source update fixes a halted state. -/
theorem stepHalted (a : ℕ) (d : ℤ) (s : TaylorState)
    (guard : decide (s.termHi ≤ 1) = true) : taylorStep a d s = s := by
  simp only [taylorStep, of_decide_eq_true guard, ↓reduceIte]

/-- Compositional equality for a source loop; no accumulated computation is unfolded. -/
theorem iterateSucc (a : ℕ) (d : ℤ) (j : ℕ) (s t : TaylorState)
    (hs : taylorIterate a d j = s) (ht : taylorStep a d s = t) :
    taylorIterate a d (j+1) = t := by
  rw [taylorIterate, hs, ht]

/-- Directed square certified by its two divisions. -/
theorem squareCert (l h l' h' : ℤ) (hl : l^2 / scale = l')
    (hh : ceilDiv (h^2) scale = h') : square (l,h) = (l',h') := by
  exact Prod.ext hl hh

/-- Reciprocal must be certified before any directed squaring. -/
theorem reciprocalCert (l h l' h' : ℤ) (hl : scale^2 / h = l')
    (hh : ceilDiv (scale^2) l = h') : reciprocal (l,h) = (l',h') := by
  exact Prod.ext hl hh

/-- Compositional equality for the source square iterator. -/
theorem squareSucc (j : ℕ) (x y z : ScaledInterval)
    (h : squareIterate j x = y) (hs : square y = z) :
    squareIterate (j+1) x = z := by
  rw [squareIterate, h, hs]



/-- Close the reduced Taylor interval with its one-unit upper allowance. -/
theorem reducedCert (a : ℕ) (d : ℤ) (s : TaylorState) (l h : ℤ)
    (hs : taylorIterate a d 48 = s) (hl : s.lo = l) (hh : s.hi + 1 = h) :
    reducedTaylorInterval a d = (l,h) := by
  simp only [reducedTaylorInterval, reducedTaylorState, hs, hl, hh]

/-- Non-cutoff reconstruction, retaining the original branch order. -/
theorem expCert (x : ℤ) (a r : ℕ) (d : ℤ) (X Y V : ScaledInterval)
    (hz : decide (x = 0) = false) (hc : decide (x ≤ -(bits : ℤ) * scale) = false)
    (ha : x.natAbs = a) (hr : reductionSteps a = r) (hd : reductionDenominator a = d)
    (ht : reducedTaylorInterval a d = X)
    (hy : (if x < 0 then reciprocal X else X) = Y)
    (hs : squareIterate r Y = V) : expAt x = V := by
  simp only [expAt, of_decide_eq_false hz, of_decide_eq_false hc, ↓reduceIte,
    ha, hd, hr, ht, hy, hs]

/-- The reflected branch takes the reciprocal before any square. -/
theorem negativeCert (x : ℤ) (X Y : ScaledInterval)
    (h : decide (x < 0) = true) (he : reciprocal X = Y) :
    (if x < 0 then reciprocal X else X) = Y := by
  rw [ite_eq_left (of_decide_eq_true h), he]

/-- The nonnegative branch retains the Taylor result. -/
theorem positiveCert (x : ℤ) (X : ScaledInterval)
    (h : decide (x < 0) = false) : (if x < 0 then reciprocal X else X) = X := by
  rw [ite_eq_right (of_decide_eq_false h)]

/-- Inclusive negative cutoff. -/
theorem cutoffCert (x : ℤ) (hz : decide (x = 0) = false)
    (hc : decide (x ≤ -(bits : ℤ) * scale) = true) : expAt x = (0,1) := by
  simp only [expAt, of_decide_eq_false hz, of_decide_eq_true hc, ↓reduceIte]

/-- Lift separately replayed endpoints; valid also for equal endpoints. -/
theorem intervalCert (l h : ℤ) (L H : ScaledInterval)
    (hl : expAt l = L) (hh : expAt h = H) : expInterval (l,h) = (L.1,H.2) := by
  by_cases e : l = h
  · subst h
    have eq : L = H := hl.symm.trans hh
    simp only [expInterval, ↓reduceIte, hl, eq]
  · simp only [expInterval, e, ↓reduceIte, hl, hh]

/-- Four-corner multiplication followed by its two directed divisions. -/
theorem mulCert (X Y : ScaledInterval) (m M l h : ℤ)
    (hm : min (min (X.1*Y.1) (X.1*Y.2)) (min (X.2*Y.1) (X.2*Y.2)) = m)
    (hM : max (max (X.1*Y.1) (X.1*Y.2)) (max (X.2*Y.1) (X.2*Y.2)) = M)
    (hl : m / scale = l) (hh : ceilDiv M scale = h) : mul X Y = (l,h) := by
  simp only [mul, hm, hM, hl, hh]
end Hilbert16.Certificate.Replay.Shared

namespace Hilbert16.Certificate.Replay.Shared
open Lean Elab Tactic
open Hilbert16.Certificate.IntervalProgram
meta section

def c (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs
def zi (x : Int) : Expr := mkIntLit x
def nn (x : Nat) : Expr := mkNatLit x
def refl (ty x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty x
def rz (x : Int) : Expr := refl (mkConst ``Int) (zi x)
def rn (x : Nat) : Expr := refl (mkConst ``Nat) (nn x)
def rb (x : Bool) : Expr := refl (mkConst ``Bool) (mkConst (if x then ``Bool.true else ``Bool.false))
def pair (x : Int × Int) : Expr := mkAppN (mkConst ``Prod.mk [0,0])
  #[mkConst ``Int, mkConst ``Int, zi x.1, zi x.2]
def rp (x : Int × Int) : Expr := refl (mkConst ``ScaledInterval) (pair x)
def state (k : Nat) (p q l h : Int) : Expr := c ``TaylorState.mk #[nn k, zi p, zi q, zi l, zi h]
def S : Int := 2^960

def division (n d : Int) (up : Bool := false) : Expr := Id.run do
  let n' := if up then -n else n
  let q := n' / d
  let r := n' % d
  return c (if up then ``ceilCert else ``divCert)
    #[zi n, zi q, zi (q*d), nn d.toNat, nn r.toNat, rz (q*d), rz n', rb true]

def squareProof (v : Int × Int) : (Int × Int) × Expr := Id.run do
  let w := (v.1*v.1/S, -((-v.2*v.2)/S))
  return (w, c ``squareCert #[zi v.1, zi v.2, zi w.1, zi w.2,
    division (v.1*v.1) S, division (v.2*v.2) S true])

def expProof (x : Int) : (Int × Int) × Expr := Id.run do
  if x == 0 then return ((S,S), rp (S,S))
  if x ≤ -960*S then return ((0,1), c ``cutoffCert #[zi x, rb false, rb true])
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
    let step ← if q ≤ 1 then pure (c ``stepHalted #[nn a, zi d, st, rb true]) else do
      let p' := p * a / (d*(k+1))
      let q' := -((-q*a)/(d*(k+1)))
      let next := c ``stepActive #[nn a, nn k, zi d, zi p, zi q, zi lo, zi hi,
        zi p', zi q', zi (lo+p'), zi (hi+q'), rb false,
        division (p*a) (d*(k+1)), division (q*a) (d*(k+1)) true, rz (lo+p'), rz (hi+q')]
      k := k+1
      p := p'
      q := q'
      lo := lo+p'
      hi := hi+q'
      st := state k p q lo hi
      pure next
    pf := c ``iterateSucc #[nn a, zi d, nn j, old, st, pf, step]
  let X := (lo,hi+1)
  let ht := c ``reducedCert #[nn a, zi d, st, zi X.1, zi X.2, pf, rz lo, rz (hi+1)]
  let (Y,hy) := if x < 0 then
      let Y := (S*S/X.2, -((-S*S)/X.1))
      let recip := c ``reciprocalCert #[zi X.1, zi X.2, zi Y.1, zi Y.2,
        division (S*S) X.2, division (S*S) X.1 true]
      (Y,c ``negativeCert #[zi x,pair X,pair Y,rb true,recip])
    else (X,c ``positiveCert #[zi x,pair X,rb false])
  let mut V := Y
  let mut hs := rp Y
  for j in [:r] do
    let (W,hw) := squareProof V
    hs := c ``squareSucc #[nn j, pair Y, pair V, pair W, hs, hw]
    V := W
  return (V,c ``expCert #[zi x,nn a,nn r,zi d,pair X,pair Y,pair V,
    rb false,rb false,rn a,rn r,rz d,ht,hy,hs])

def readInt (s : Syntax) : TacticM Int := do
  match s with
  | `(term| $n:num) => pure n.getNat
  | `(term| (-$n:num)) => pure (-Int.ofNat n.getNat)
  | `(term| ($n:num)) => pure n.getNat
  | _ => throwError "expected signed integer literal, got {s}"

elab "replay_exp " l:num h:num : tactic => do
  let (L,hl) := expProof l.getNat
  let (H,hh) := expProof h.getNat
  let pf := c ``intervalCert #[zi l.getNat,zi h.getNat,pair L,pair H,hl,hh]
  (← getMainGoal).assign pf
  replaceMainGoal []

elab "replay_exp_signed " l:term:max h:term:max : tactic => do
  let lv ← readInt l
  let hv ← readInt h
  let (L,hl) := expProof lv
  let (H,hh) := expProof hv
  (← getMainGoal).assign (c ``intervalCert #[zi lv,zi hv,pair L,pair H,hl,hh])
  replaceMainGoal []

elab "replay_mul " a:term:max b:term:max d:term:max e:term:max : tactic => do
  let vals ← #[a,b,d,e].mapM fun t => readInt t
  let X := (vals[0]!,vals[1]!)
  let Y := (vals[2]!,vals[3]!)
  let m := min (min (X.1*Y.1) (X.1*Y.2)) (min (X.2*Y.1) (X.2*Y.2))
  let M := max (max (X.1*Y.1) (X.1*Y.2)) (max (X.2*Y.1) (X.2*Y.2))
  (← getMainGoal).assign (c ``mulCert #[pair X,pair Y,zi m,zi M,zi (m/S),zi (-((-M)/S)),
    rz m,rz M,division m S,division M S true])
  replaceMainGoal []
end
end Hilbert16.Certificate.Replay.Shared
