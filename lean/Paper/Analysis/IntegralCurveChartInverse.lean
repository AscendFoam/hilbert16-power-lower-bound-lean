import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Pulling integral curves back through a smooth chart

Source: manuscript §2.4, corrected forward Dulac direction; PROOF_ROUTE §2 item 4.
This proves the coordinate comparison for arbitrary physical integral curves, without
assuming the entry and exit face equalities of the selected passage.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- Pull back an actual integral curve through a smooth chart conjugating two vector
fields. Differentiate the chart's left inverse and apply the chain rule to the physical
curve. This works with within derivatives, including both interval endpoints. -/
theorem integralCurveOn_chart_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : OpenPartialHomeomorph (ℝ × ℝ) E) (box : Set (ℝ × ℝ))
    (hbox : IsOpen box) (hsource : box ⊆ H.source)
    (hH : ContDiffOn ℝ 1 H box) (hI : ContDiffOn ℝ 1 H.symm (H '' box))
    (X : E → E) (Y : (ℝ × ℝ) → ℝ × ℝ)
    (hfield : ∀ z ∈ box, fderiv ℝ H z (Y z) = X (H z))
    (path : ℝ → E) (J : Set ℝ)
    (hode : IsIntegralCurveOn path (fun _ ↦ X) J)
    (hmem : ∀ t ∈ J, path t ∈ H '' box) :
    IsIntegralCurveOn (fun t ↦ H.symm (path t)) (fun _ ↦ Y) J := by
  intro t ht
  obtain ⟨z, hz, he⟩ := hmem t ht
  have hd := (hH.contDiffAt (hbox.mem_nhds hz)).differentiableAt (by simp)
  have hdi := (hI.contDiffAt
    ((H.isOpen_image_of_subset_source hbox hsource).mem_nhds ⟨z, hz, rfl⟩)).differentiableAt
      (by simp)
  have hleft : (fderiv ℝ H.symm (H z)).comp (fderiv ℝ H z) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    exact ((hdi.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm (H.eventually_left_inverse (hsource hz)))).unique (hasFDerivAt_id z)
  have hvector : fderiv ℝ H.symm (H z) (X (H z)) = Y z := by
    rw [← hfield z hz, ← ContinuousLinearMap.comp_apply, hleft]
    rfl
  have hpath := hode t ht
  rw [← he] at hpath
  have hdi' : HasFDerivAt H.symm (fderiv ℝ H.symm (H z)) (path t) := by
    rw [← he]
    exact hdi.hasFDerivAt
  have hcomp := hdi'.comp_hasDerivWithinAt t hpath
  simpa only [Function.comp_def, hvector, ← he, H.left_inv (hsource hz)] using hcomp

end Hilbert16
