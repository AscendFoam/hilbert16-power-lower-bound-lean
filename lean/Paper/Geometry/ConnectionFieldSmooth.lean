import Paper.Geometry.ConnectionData

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
open Hilbert16Target (Plane)
variable {I : Type*} [Fintype I]

/-- The physical family is jointly smooth on every parameter/state product.
Source: the finite linear perturbation formula in §2.3, lines 233–236. -/
theorem field_joint_smooth (D : ConnectionData I) (T : ℝ) (U : Set (I → ℝ)) :
    ContDiffOn ℝ ∞ (fun p : (I → ℝ) × Plane ↦ D.field T p.1 p.2)
      (U ×ˢ D.domain) := by
  classical
  have hX : ContDiffOn ℝ ∞ (fun p : (I → ℝ) × Plane ↦ D.X0 p.2) (U ×ˢ D.domain) := D.X0_smooth.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have hZ : ContDiffOn ℝ ∞ (fun p : (I → ℝ) × Plane ↦ D.Z p.2) (U ×ˢ D.domain) := D.Z_smooth.comp contDiffOn_snd (fun _ hp ↦ hp.2)
  have hY (b : I) : ContDiffOn ℝ ∞ (fun p : (I → ℝ) × Plane ↦ D.Y b p.2) (U ×ˢ D.domain) := (D.Y_smooth b).comp contDiffOn_snd (fun _ hp ↦ hp.2)
  exact (contDiffOn_const.add (contDiffOn_const.mul hZ)).smul hX |>.add
    (ContDiffOn.sum (fun b _ ↦
      ((contDiff_apply ℝ ℝ b).comp contDiff_fst).contDiffOn.smul (hY b)))

end Hilbert16.Melnikov.ConnectionData
