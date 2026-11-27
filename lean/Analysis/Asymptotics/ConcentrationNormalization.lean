import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Dividing a concentration remainder by its positive mass

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG: `G08_ConcentrationNormalization`.
-/

namespace Hilbert16

/-- The mass lower bound of order `T⁻¹ᐟ²` converts a remainder bound of order
`log T / T` into a relative error of order `log T / sqrt T`.

Source: §2.3, lines 243–251. Proof: the positive mass permits division, and
`sqrt T ^ 2 = T` simplifies the quotient of the two bounds. The center `δ` is arbitrary,
so this applies both to diagonal remainders (`δ = 1`) and off-diagonal ones (`δ = 0`).
No sign assumption on `K` is needed: its upper bound is already forced nonnegative.
-/
theorem concentration_normalization_bound {A L δ c K T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hL : c / Real.sqrt T ≤ L)
    (herror : |A - δ * L| ≤ K * Real.log T / T) :
    0 < L ∧ |A / L - δ| ≤ (K / c) * Real.log T / Real.sqrt T := by
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hbase : 0 < c / Real.sqrt T := div_pos hc hsqrt
  have hpos : 0 < L := lt_of_lt_of_le hbase hL
  refine ⟨hpos, ?_⟩
  calc
    |A / L - δ| = |A - δ * L| / L := by
      have heq : A / L - δ = (A - δ * L) / L := by field_simp
      rw [heq, abs_div, abs_of_pos hpos]
    _ ≤ (K * Real.log T / T) / (c / Real.sqrt T) :=
      div_le_div₀ ((abs_nonneg _).trans herror) herror hbase hL
    _ = (K / c) * Real.log T / Real.sqrt T := by
      field_simp
      rw [Real.sq_sqrt hT.le]

end Hilbert16
