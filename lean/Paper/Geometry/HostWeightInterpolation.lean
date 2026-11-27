import Paper.Geometry.HostSourceAlgebra
import Paper.Geometry.HostInterpolationBounds
import Paper.Geometry.HostRowHeights

/-! # Positivity and interpolation of the specified source weights

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 199–213.
DAG node: `G05_HostWeightInterpolation`. This uses the actual root finsets, including
the auxiliary bottom nodes, and the actual parameter-dependent table.
-/

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The actual weights are positive everywhere and interpolate the full source table.

Source: §2.2, lines 199–213. Apply `positiveInterpolation` using distinct heights,
`interpolationRows_card`, and `nodalValue_pos`. Empty rows, if any, are handled by
the existing positive interpolant; no root membership is assumed here.
-/
theorem sourceWeightInterpolation {s : ℕ} (d : Data s) (τ : ℝ)
    (hτ : |τ| < ratioRadius d) :
    ∀ F : PerturbationFamily.Component,
      (∀ z : Hilbert16Target.Plane, 0 < MvPolynomial.eval z (weight d F τ)) ∧
      (∀ j, ∀ x ∈ interpolationRows s j,
        MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then x else rowHeight s j)
          (weight d F τ) = nodalValue d F τ j x) := by
  intro F
  have h := positiveInterpolation s d.two_le (rowHeight s) (rowHeight_injective s)
    (interpolationRows s) (interpolationRows_card d) (nodalValue d F τ)
    (fun j x _ ↦ nodalValue_pos d F τ hτ j x)
  exact ⟨h.1, h.2.1⟩

end Hilbert16.HostSourceFamily
