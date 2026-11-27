import Paper.Certificate.IntervalProgram
import Mathlib.Tactic.NormNum.DivMod

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

namespace Hilbert16.Certificate.OriginActiveResidueReplay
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
end Hilbert16.Certificate.OriginActiveResidueReplay
