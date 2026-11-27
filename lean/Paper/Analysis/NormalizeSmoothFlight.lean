import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Normalizing the time of a smooth finite flight
Source: manuscript §2.4, lines 269–280, local regularity of composed return flights.
-/
open Set
open scoped ContDiff
namespace Hilbert16

/-- A positive smooth flight duration gives a smooth normalized path on an open
neighborhood of the whole closed unit-time strip. The normalized velocity includes
the duration factor. Source: §2.4, lines 269–280, expanded local regularity step.
Proof: pull back the open physical-time product by (x,u) maps to (x,u*tau(x)).
The substitution is smooth on the open set W times R. Positivity of tau puts the
closed normalized strip in the pullback. Composition proves smoothness, and the
one-variable chain rule supplies exactly tau times the physical velocity.
-/
theorem normalizeSmoothFlight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (W L : Set ℝ) (hW : IsOpen W) (hL : IsOpen L)
    (τ : ℝ → ℝ) (hτ : ContDiffOn ℝ ∞ τ W) (hpos : ∀ x ∈ W, 0 < τ x)
    (P : ℝ → ℝ → E)
    (hstrip : ∀ x ∈ W, Icc 0 (τ x) ⊆ L)
    (hP : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ P z.1 z.2) (W ×ˢ L))
    (hode : ∀ x ∈ W, ∀ t ∈ L, HasDerivAt (P x) (X (P x t)) t) :
    let Ω : Set (ℝ × ℝ) := {z | z.1 ∈ W ∧ z.2 * τ z.1 ∈ L}
    let η : ℝ → ℝ → E := fun x u ↦ P x (u * τ x)
    IsOpen Ω ∧ W ×ˢ Icc 0 1 ⊆ Ω ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω ∧
      ∀ z ∈ Ω, HasDerivAt (η z.1) ((τ z.1) • X (η z.1 z.2)) z.2 := by
  let Ω : Set (ℝ × ℝ) := {z | z.1 ∈ W ∧ z.2 * τ z.1 ∈ L}
  let g : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 * τ z.1)
  have hg : ContDiffOn ℝ ∞ g (W ×ˢ (univ : Set ℝ)) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.mul
      (hτ.comp contDiffOn_fst (fun z hz ↦ hz.1)))
  have heq : Ω = (W ×ˢ (univ : Set ℝ)) ∩ g ⁻¹' (W ×ˢ L) := by
    ext z
    simp [Ω, g]
  have hmem (z : ℝ × ℝ) (hz : z ∈ W ×ˢ Icc (0 : ℝ) 1) : z ∈ Ω := by
    refine ⟨hz.1, hstrip z.1 hz.1 ?_⟩
    have := (hpos z.1 hz.1).le
    exact ⟨mul_nonneg hz.2.1 this, by nlinarith [hz.2.2]⟩
  refine ⟨?_, hmem, ?_, ?_⟩
  · change IsOpen Ω
    rw [heq]
    exact hg.continuousOn.isOpen_inter_preimage (hW.prod isOpen_univ) (hW.prod hL)
  · exact hP.comp (hg.mono (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)) (fun _ hz ↦ hz)
  · intro z hz
    simpa only [Function.comp_def, id_eq, one_mul] using
      (hode z.1 hz.1 (z.2 * τ z.1) hz.2).scomp z.2
        ((hasDerivAt_id z.2).mul_const (τ z.1))

end Hilbert16
