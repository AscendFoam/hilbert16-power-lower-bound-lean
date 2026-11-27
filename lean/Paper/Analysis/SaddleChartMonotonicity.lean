import Paper.Analysis.IntegralCurveChartInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Strict coordinate monotonicity in a positive saddle chart
Source: manuscript §2.4, corrected forward Dulac direction; PROOF_ROUTE §2 item 4.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- In positive saddle coordinates, every actual orbit has strictly decreasing first
coordinate and strictly increasing second coordinate, hence is injective on the time
interval. The proof uses the inverse-chart ODE and the mean value theorem; it does not
assert any avoidance of a general transverse section. -/
theorem saddleChart_orbit_strictMonotone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : OpenPartialHomeomorph (ℝ × ℝ) E) (box : Set (ℝ × ℝ))
    (hbox : IsOpen box) (hsource : box ⊆ H.source)
    (hH : ContDiffOn ℝ 1 H box) (hI : ContDiffOn ℝ 1 H.symm (H '' box))
    (X : E → E) (A B : (ℝ × ℝ) → ℝ)
    (hfield : ∀ z ∈ box, fderiv ℝ H z (-z.1 * A z, z.2 * B z) = X (H z))
    (hpos : ∀ z ∈ box, 0 < A z ∧ 0 < B z)
    (path : ℝ → E) (a b : ℝ)
    (hode : IsIntegralCurveOn path (fun _ ↦ X) (Icc a b))
    (hmem : ∀ t ∈ Icc a b, path t ∈ H '' {z ∈ box | 0 < z.1 ∧ 0 < z.2}) :
    StrictAntiOn (fun t ↦ (H.symm (path t)).1) (Icc a b) ∧
    StrictMonoOn (fun t ↦ (H.symm (path t)).2) (Icc a b) ∧
    InjOn path (Icc a b) := by
  have hm (t) (ht : t ∈ Icc a b) :
      H.symm (path t) ∈ box ∧ 0 < (H.symm (path t)).1 ∧ 0 < (H.symm (path t)).2 := by
    obtain ⟨z, ⟨hz, hzp⟩, he⟩ := hmem t ht
    rw [← he, H.left_inv (hsource hz)]
    exact ⟨hz, hzp⟩
  have hpull := integralCurveOn_chart_inverse H box hbox hsource hH hI X
    (fun z ↦ (-z.1 * A z, z.2 * B z)) hfield path (Icc a b) hode
    (fun t ht ↦ by
      obtain ⟨z, hz, he⟩ := hmem t ht
      exact ⟨z, hz.1, he⟩)
  have hanti : StrictAntiOn (fun t ↦ (H.symm (path t)).1) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hpull.continuousOn.fst
    intro t ht
    have ht' := interior_subset ht
    have hd := (hpull t ht').hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    rw [hd.hasFDerivAt.fst.hasDerivAt.deriv]
    simpa using mul_neg_of_neg_of_pos (neg_neg_of_pos (hm t ht').2.1)
      (hpos _ (hm t ht').1).1
  have hmono : StrictMonoOn (fun t ↦ (H.symm (path t)).2) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hpull.continuousOn.snd
    intro t ht
    have ht' := interior_subset ht
    have hd := (hpull t ht').hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
    rw [hd.hasFDerivAt.snd.hasDerivAt.deriv]
    simpa using mul_pos (hm t ht').2.2 (hpos _ (hm t ht').1).2
  refine ⟨hanti, hmono, ?_⟩
  intro t ht r hr he
  exact hmono.injOn ht hr (congrArg (fun z ↦ (H.symm z).2) he)

end Hilbert16
