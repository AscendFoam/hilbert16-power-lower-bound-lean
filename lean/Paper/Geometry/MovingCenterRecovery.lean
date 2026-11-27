import Paper.Geometry.HostSectionGaps

/-! # Recovering smoothness of a moving section center
Source: manuscript §2.4, lines 265–280; PROOF_ROUTE Section 2 items 4–5.
This is a logical check of the unchanged moving-coordinate requirement.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)

/-- A smooth initial physical point at a fixed valid centered input determines a smooth
supplied center. Source: §2.4, moving section coordinates; DAG G11_MovingCenterRecovery.
Proof: the centered interval puts center+x in the original signed interval. Compose
with its original smooth inverse coordinate and subtract x. The left-inverse identity
identifies this smooth function with the supplied center on a neighborhood. No
regularity of the supplied center is assumed. This promotes the checked w009 diagnostic. -/
theorem movingCenter_contDiffAt_of_initialPoint
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (e : Edge s) (p : Parameters s) (x : ℝ)
    (c : Parameters s → Plane) (hc : ContDiffAt ℝ ∞ c p)
    (hlocal : ∀ᶠ q in 𝓝 p,
      x ∈ centeredInterval D q e ∧ c q = centeredParametrization D q e x) :
    ContDiffAt ℝ ∞ (fun q ↦ movingCenter D q e) p := by
  let S := (D.localData e).crossSection
  have hcoord (q : Parameters s) (hq :
      x ∈ centeredInterval D q e ∧ c q = centeredParametrization D q e x) :
      movingCenter D q e + x ∈ Ioo (-S.radius) S.radius := by
    have hx := hq.1
    change -S.radius - movingCenter D q e < x ∧
      x < S.radius - movingCenter D q e at hx
    constructor <;> linarith [hx.1, hx.2]
  have hbase := hlocal.self_of_nhds
  have hcp : c p ∈ S.coordinateDomain := by
    rw [hbase.2]
    exact S.image_in_domain _ (hcoord p hbase)
  have hs : ContDiffAt ℝ ∞ (fun q ↦ S.coordinate (c q) - x) p :=
    ((S.coordinate_smooth.contDiffAt (S.coordinateDomain_open.mem_nhds hcp)).comp p hc).sub
      contDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hlocal] with q hq
  rw [hq.2]
  change movingCenter D q e = S.coordinate (S.parametrization (movingCenter D q e + x)) - x
  rw [S.left_inverse _ (hcoord q hq)]
  simp


end Hilbert16.HostCyclicPassage
