import Paper.Geometry.HostSectionGaps
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Nominal saddle charts before orientation and recutting
Source: §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- A jointly smooth exact-field chart with the prescribed forward ratio and both
half-orbit/confinement characterizations. The positive half-axis choices and the
identification of the inner quadrant with the source domain are not part of this data.
Source: §2.4, lines 265–280. DAG: D_HostNominalSaddleChartData. -/
structure HostNominalSaddleChartData {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ : HostSectionGaps.Data d T) (k : Edge s) where
  W : Set (Parameters s)
  radius : ℝ
  c : ℝ
  H : Parameters s → OpenPartialHomeomorph (ℝ × ℝ) Plane
  A : Parameters s → (ℝ × ℝ) → ℝ
  B : Parameters s → (ℝ × ℝ) → ℝ
  valid :
      let box := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
      IsOpen W ∧ (0 : Parameters s) ∈ W ∧ W ⊆ D₀.parameters ∧
      0 < radius ∧ 0 < c ∧
      (∀ p ∈ W, box ⊆ (H p).source ∧ H p 0 = HostSectionGaps.vertexPoint d k) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ H z.1 z.2) (W ×ˢ box) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × Plane ↦ (H z.1).symm z.2)
        {z | z.1 ∈ W ∧ z.2 ∈ H z.1 '' box} ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ A z.1 z.2) (W ×ˢ box) ∧
      ContDiffOn ℝ ∞ (fun z : Parameters s × (ℝ × ℝ) ↦ B z.1 z.2) (W ×ˢ box) ∧
      (∀ p ∈ W, A p 0 / B p 0 = perturbedRatio d p.2 k ∧
        ∀ z ∈ box, c ≤ A p z ∧ c ≤ B p z ∧
          fderiv ℝ (H p) z (-z.1 * A p z, z.2 * B p z) =
            parameterField d T p (H p z)) ∧
      (∀ p ∈ W, ∀ a ∈ Ioo (-radius) radius, ∃ u : ℝ → ℝ, u 0 = a ∧
        (∀ t ∈ Ici 0, u t ∈ Ioo (-radius) radius ∧
          HasDerivAt u (-u t * A p (u t, 0)) t ∧
          HasDerivAt (fun t ↦ H p (u t, 0)) (parameterField d T p (H p (u t, 0))) t ∧
          |u t| ≤ |a| * Real.exp (-c * t)) ∧
        Tendsto (fun t ↦ H p (u t, 0)) atTop (𝓝 (HostSectionGaps.vertexPoint d k))) ∧
      (∀ p ∈ W, ∀ a ∈ Ioo (-radius) radius, ∃ v : ℝ → ℝ, v 0 = a ∧
        (∀ t ∈ Iic 0, v t ∈ Ioo (-radius) radius ∧
          HasDerivAt v (v t * B p (0, v t)) t ∧
          HasDerivAt (fun t ↦ H p (0, v t)) (parameterField d T p (H p (0, v t))) t ∧
          |v t| ≤ |a| * Real.exp (c * t)) ∧
        Tendsto (fun t ↦ H p (0, v t)) atBot (𝓝 (HostSectionGaps.vertexPoint d k))) ∧
      (∀ p ∈ W, ∀ path : ℝ → Plane,
        (∀ t ∈ Ici 0, path t ∈ H p '' box ∧
          HasDerivAt path (parameterField d T p (path t)) t) →
        ((H p).symm (path 0)).2 = 0) ∧
      (∀ p ∈ W, ∀ path : ℝ → Plane,
        (∀ t ∈ Iic 0, path t ∈ H p '' box ∧
          HasDerivAt path (parameterField d T p (path t)) t) →
        ((H p).symm (path 0)).1 = 0)

end Hilbert16.HostCyclicPassage
