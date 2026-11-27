import Paper.Geometry.SeparatrixGap

/-! # Locating possible closed-section contacts of a stable half-orbit

Source: manuscript §2.3, lines 239–250, and §2.4, lines 253–280; the whole-section
identification step in PROOF_ROUTE Section 2 items 3–5.
-/

noncomputable section
open Set
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- A stable half-orbit can meet the closed section only at an endpoint, before its
permanent entry into the section-free ball and after an already excluded initial interval.

Source: manuscript §2.3, lines 239–250, and §2.4, lines 253–280. This isolates the
finite obstruction in identifying a smooth local branch with the supplied stable hit.
Proof: an open ball disjoint from the section is also disjoint from its closure.
Thus a contact occurs before the tail time and hence in the given corridor. The
initial avoidance puts it strictly after `hi`. Write the contact using the closed
coordinate interval. An interior coordinate would contradict open-section avoidance,
so the coordinate is one of the two endpoints. No exclusion of those endpoints in
the remaining finite interval is assumed or asserted.
-/
theorem stableHalfOrbitBoundaryObstruction
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)}
    {S : SignedSection} (B : BranchRoute U V Ω S) (q : Q) (hq : q ∈ U)
    (γ : ℝ → Plane) (τ hi : ℝ)
    (htail : ∀ t, τ ≤ t → γ t ∈ Metric.ball (B.equilibrium q) B.radius)
    (hcorridor : ∀ t ∈ Icc 0 τ, γ t ∈ B.corridor)
    (havoid : ∀ t > 0, γ t ∉ S.image)
    (hclosure : closure S.image = S.parametrization '' Icc (-S.radius) S.radius)
    (hinitial : ∀ t ∈ Ioc (0 : ℝ) hi, γ t ∉ closure S.image) :
    ∀ t > 0, γ t ∈ closure S.image →
      t ∈ Ioo hi τ ∧ γ t ∈ B.corridor ∧
        (γ t = S.parametrization (-S.radius) ∨ γ t = S.parametrization S.radius) := by
  have hball : Disjoint (Metric.ball (B.equilibrium q) B.radius) (closure S.image) :=
    (B.ball_avoids_section q hq).closure_right Metric.isOpen_ball
  intro t ht hcontact
  have hlt : t < τ := lt_of_not_ge (fun hτ ↦
    Set.disjoint_left.mp hball (htail t hτ) hcontact)
  have hhi : hi < t := lt_of_not_ge (fun hthi ↦ hinitial t ⟨ht, hthi⟩ hcontact)
  refine ⟨⟨hhi, hlt⟩, hcorridor t ⟨ht.le, hlt.le⟩, ?_⟩
  rw [hclosure] at hcontact
  obtain ⟨r, hr, heq⟩ := hcontact
  by_cases hlo : r = -S.radius
  · exact Or.inl (heq.symm.trans (congrArg S.parametrization hlo))
  by_cases hhi : r = S.radius
  · exact Or.inr (heq.symm.trans (congrArg S.parametrization hhi))
  exact False.elim (havoid t ht ⟨r,
    ⟨lt_of_le_of_ne hr.1 (Ne.symm hlo), lt_of_le_of_ne hr.2 hhi⟩, heq⟩)

end Hilbert16.SeparatrixGap
