import Mathlib.Analysis.ODE.Basic
import Paper.Geometry.NominalFactorCofactors
import Paper.Geometry.ChebyshevFactorDerivatives
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Group.Bounded

/-! # A nominal source factor initially zero stays zero
Source: manuscript §2.2, line 209, and §2.4, lines 269–280.
-/
noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostSourceFamily
open Hilbert16Target

/-- The nominal field preserves each zero factor along a supplied finite trajectory.
Source: §2.2, line 209. The polynomial cofactor identity gives a scalar homogeneous
linear equation. Bound its continuous coefficient on the compact time interval and
apply Gronwall uniqueness from zero. This requires no sign assumption on `T`. -/
theorem nominalFactorZero {s : ℕ} (d : Data s) (T : ℝ)
    {b : ℝ} {path : ℝ → Plane} (i : Fin 3)
    (hpath : IsIntegralCurveOn path (fun _ ↦ parameterField d T 0) (Icc 0 b))
    (h0 : ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path 0)) = 0) :
    ∀ t ∈ Icc 0 b,
      ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path t)) = 0 := by
  obtain ⟨K, hKcont, hK⟩ := nominalFactorCofactors d T
  have hcont : ContinuousOn path (Icc 0 b) :=
    fun t ht ↦ (hpath t ht).continuousWithinAt
  have hsmooth : ContDiff ℝ ∞
      (fun z : Plane ↦ ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) z)) := by
    obtain ⟨hA, hB, hC, _⟩ := ChebyshevData.factor_derivatives s
    have he := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).contDiff (n := ∞)
    fin_cases i
    · exact hA.comp he
    · exact hB.comp he
    · exact hC.comp he
  let f := fun t ↦ ChebyshevGeometry.factor s i ((finTwoArrowEquiv ℝ) (path t))
  have hf (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivWithinAt f (K i (path t) * f t) (Icc 0 b) t := by
    have hd := ((hsmooth.differentiable (by simp) (path t)).hasFDerivAt).comp_hasDerivWithinAt t (hpath t ht)
    simpa only [f, Function.comp_def, hK] using hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hKcont i).comp_continuousOn hcont)
  have hright : ∀ t ∈ Ico 0 b, HasDerivWithinAt f (K i (path t) * f t) (Ici t) t := by
    intro t ht
    apply (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
      (Icc_subset_Icc ht.1 le_rfl)
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht ↦ (hf t ht).continuousWithinAt) hright h0
    (fun t ht ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))

end Hilbert16.HostSourceFamily
