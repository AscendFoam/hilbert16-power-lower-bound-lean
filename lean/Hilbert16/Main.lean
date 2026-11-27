import Hilbert16.Target
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Paper.Exponent
import Hilbert16.Paper.FiniteWitnesses

/-!
# Asymptotic lower bound for Hilbert's sixteenth problem

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, main theorem in §1.2
(lines 109–121) and its proof in §4.2 (lines 409–451). The interpretation and local source
corrections are recorded in `coord/PROOF_ROUTE.md` and DAG node `T01_Main`.

This module states the unconditional target using the frozen definitions in `Hilbert16.Target`.
Its proof is a stage 3 obligation. The quantitative construction and exact exponent estimate
are the separate DAG obligations `A06_FiniteWitnesses` and `A05_Exponent`.
-/

/-- The source's asymptotic lower bound, with exact exponent `555251 / 250000` and finitely
many geometrically distinct hyperbolic isolated limit cycles of one field for each degree.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.2 main theorem
(lines 109–121), and §4.2, especially the constructed count at line 444. This is DAG node
`T01_Main`; the definitions in `Hilbert16.Target` and the external comparator reference
are used unchanged.

Proof: Put `e = Hilbert16Target.exponent`, `λ = 101 + Real.sqrt 10593`, `q = Real.sqrt λ`,
and `β = Real.log 367 / Real.log q`. Since `λ > 0`, `Real.log_sqrt` gives
`Real.log q = Real.log λ / 2`; hence `β = 2 * Real.log 367 / Real.log λ`.
The exact exponent estimate `A05_Exponent` gives `e < β`, in particular `e ≤ β`.
This input must certify the full rational exponent; the source's weaker estimate
`2221 / 1000 < β` alone does not suffice.

Choose `c = ((343 : ℝ) ^ e)⁻¹` and `D₀ = 343`. The real power of the positive base 343
is positive by `Real.rpow_pos_of_pos`, so `c > 0`. For each natural `D ≥ D₀`, apply
`A06_FiniteWitnesses` to obtain one field `X`, a natural count `k`, and an injective map
`O : Fin k → Set Hilbert16Target.Plane` such that each component of `X` has total degree
at most `D`, each `O j` satisfies `Hilbert16Target.HyperbolicLimitCycle X (O j)`, and
`((D : ℝ) / 343) ^ β < (k : ℝ)`. Keep all these witnesses unchanged.

After casting the degree inequality to the reals, `1 ≤ (D : ℝ) / 343`. Thus
`Real.rpow_le_rpow_of_exponent_le` and `e ≤ β` give
`((D : ℝ) / 343) ^ e ≤ ((D : ℝ) / 343) ^ β`. Both bases in the quotient are nonnegative,
so `Real.div_rpow`, division as multiplication by an inverse, and commutativity give
`c * (D : ℝ) ^ e = ((D : ℝ) / 343) ^ e`. Combining these facts with the strict count
bound gives `c * (D : ℝ) ^ e < (k : ℝ)`, hence the required weak inequality.
Package `c`, `D₀`, their positivity, and the same `X`, `k`, `O` with the degree,
injectivity, and cycle proofs to obtain exactly `Hilbert16Target.MainClaim`.

At `D = 343` the comparison of the two powers is equality; the constructed count still
gives `1 < k`. No strict comparison between these powers at base 1 is used. Degrees below
343 are excluded by the chosen threshold. The two project inputs remain unconditional
proof obligations in the DAG, not hypotheses of this declaration.
-/
theorem hilbert16_power_lower_bound : Hilbert16Target.MainClaim := by
  let β : ℝ := Real.log 367 / Real.log (Real.sqrt (101 + Real.sqrt 10593))
  have hlam : 0 ≤ (101 : ℝ) + Real.sqrt 10593 := by positivity
  have hβ : Hilbert16Target.exponent ≤ β := by
    dsimp [β]
    rw [Real.log_sqrt hlam, div_div_eq_mul_div, mul_comm (Real.log 367) 2]
    exact Hilbert16.exponent_lower_bound.le
  refine ⟨((343 : ℝ) ^ Hilbert16Target.exponent)⁻¹, 343, ?_, ?_⟩
  · exact inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  · intro D hD
    obtain ⟨_, X, k, O, _, _, _, _, hdegree, hcount, hinj, hcycles⟩ :=
      Hilbert16.Paper.finite_witnesses D hD
    refine ⟨X, k, O, hdegree, ?_, hinj, hcycles⟩
    have hbase : 1 ≤ (D : ℝ) / 343 := by
      apply (one_le_div (by norm_num : (0 : ℝ) < 343)).2
      exact_mod_cast hD
    calc
      ((343 : ℝ) ^ Hilbert16Target.exponent)⁻¹ * (D : ℝ) ^ Hilbert16Target.exponent =
          ((D : ℝ) / 343) ^ Hilbert16Target.exponent := by
        rw [Real.div_rpow (Nat.cast_nonneg D) (by norm_num)]
        simp only [div_eq_mul_inv, mul_comm]
      _ ≤ ((D : ℝ) / 343) ^ β := Real.rpow_le_rpow_of_exponent_le hbase hβ
      _ ≤ (k : ℝ) := hcount.le
