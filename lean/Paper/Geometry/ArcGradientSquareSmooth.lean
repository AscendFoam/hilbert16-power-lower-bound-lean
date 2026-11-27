import Paper.Geometry.ConnectionData

/-! Analytic detail of the Melnikov density, source §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov.ConnectionData
variable {I : Type*} [Fintype I]

/-- The squared Euclidean gradient, evaluated on the given arc, is smooth. -/
theorem gradientSquare_smooth (D : ConnectionData I) :
    ContDiffOn ℝ ∞ (fun s ↦ ∑ j : Fin 2,
      (fderiv ℝ D.F (D.curve s) (Pi.single j 1)) ^ 2) D.arcDomain := by
  apply ContDiffOn.sum
  intro j _
  exact (((D.F_smooth.fderiv_of_isOpen D.domain_open (by simp)).comp D.curve_smooth
    D.curve_mem_domain).clm_apply contDiffOn_const).pow 2

end Hilbert16.Melnikov.ConnectionData
