import Paper.Geometry.InvariantSaddles
import Mathlib.Analysis.Analytic.Polynomial

/-! # Transport polynomial field derivatives to ordinary pair coordinates

Source: the coordinate change in §2.2, lines 207–213 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG node: `G05_PolynomialPairJet`.
-/

noncomputable section
namespace Hilbert16.InvariantSaddles
open Hilbert16Target

/-- The analytic derivative in pair coordinates is conjugation by the standard
continuous linear equivalence. Source: §2.2, lines 207–213. Polynomial evaluations
are differentiable in each coordinate. Apply the chain rule to the input equivalence,
the evaluated field, and the output equivalence. -/
theorem pairValue_fderiv (X : PolynomialVectorField) (p v : ℝ × ℝ) :
    fderiv ℝ (pairValue X) p v =
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
        (fderiv ℝ (fieldValue X) (coordinates p) (coordinates v)) := by
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hd : DifferentiableAt ℝ (fieldValue X) (coordinates p) := by
    apply differentiableAt_pi.mpr
    intro i
    exact ((AnalyticOnNhd.eval_mvPolynomial (X i)) _ (Set.mem_univ _)).differentiableAt
  have h := E.hasFDerivAt.comp p (hd.hasFDerivAt.comp p E.symm.hasFDerivAt)
  change HasFDerivAt (pairValue X) _ p at h
  rw [h.fderiv]
  rfl

end Hilbert16.InvariantSaddles
