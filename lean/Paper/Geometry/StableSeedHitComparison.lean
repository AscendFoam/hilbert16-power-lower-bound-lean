import Paper.Geometry.SaddleHalfOrbitComparison
import Paper.Analysis.ForwardHalfOrbitGluing

/-! # Locating the supplied stable hit on a transported finite seed segment

Source: manuscript §2.3, lines 232–250, and §2.4, lines 265–280.
The candidate segment is allowed to have additional section hits. No closed-section
avoidance, continuity of the supplied center, or corridor containment is assumed.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- A transported stable seed either lands at the supplied stable coordinate or
passes through it strictly between the seed and its selected section endpoint.

Source: §2.3–2.4, finite transport and identification of stable separatrices.
DAG: G11_StableSeedHitComparison.

Proof: reverse the finite segment and append the forward stable tail. Its limit and
normalized ray agree with the supplied stable hit. Compare the two half-orbits in
the globally smooth field domain. The supplied orbit cannot pass through the candidate
endpoint at positive time, since that endpoint is in the original section. Therefore
the supplied endpoint lies on the constructed half-orbit. A time at or beyond the seam
is impossible because the tail avoids the section, including its initial point. At
time zero, the section left inverse gives equality of coordinates. Every other time
gives the asserted strict interior hit after reversing the finite segment again.
-/
theorem stableSeedHitComparison
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {U : Set Q} {X : Q → Plane → Plane}
    (D : LocalData U X)
    (hX : ContDiff ℝ ∞ (fun z : Q × Plane ↦ X z.1 z.2))
    (q : Q) (hq : q ∈ U) (L r : ℝ) (hL : 0 < L)
    (hr : r ∈ Ioo (-D.crossSection.radius) D.crossSection.radius)
    (c ζ : ℝ → Plane)
    (hc : ∀ t ∈ Icc 0 L, HasDerivAt c (-X q (c t)) t)
    (hcL : c L = D.crossSection.parametrization r) (hjoin : c 0 = ζ 0)
    (hζ : IsIntegralCurveOn ζ (fun _ ↦ X q) (Ici 0))
    (hζlimit : Tendsto ζ atTop (𝓝 (D.incoming.equilibrium q)))
    (hζray : Tendsto
      (fun t ↦ ‖ζ t - D.incoming.equilibrium q‖⁻¹ • (ζ t - D.incoming.equilibrium q))
      atTop (𝓝 (D.incoming.ray q)))
    (hζavoid : ∀ t ≥ 0, ζ t ∉ D.crossSection.image) :
    D.stableCoordinate q = r ∨ ∃ t ∈ Ioo 0 L,
      c t = D.crossSection.parametrization (D.stableCoordinate q) := by
  have hfinite : IsIntegralCurveOn (fun t ↦ c (L - t)) (fun _ ↦ X q) (Icc 0 L) := by
    intro t ht
    have htime : L - t ∈ Icc 0 L := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd := (hc (L - t) htime).scomp t
      ((hasDerivAt_const t L).sub (hasDerivAt_id t))
    simpa only [Function.comp_def, zero_sub, neg_smul, one_smul, neg_neg]
      using hd.hasDerivWithinAt
  have hshift : IsIntegralCurveOn (fun t ↦ ζ (t - L)) (fun _ ↦ X q) (Ici L) := by
    apply (hζ.comp_sub L).mono
    intro t ht
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change 0 ≤ -L + t
    linarith [show L ≤ t from ht]
  obtain ⟨α, hα, hleft, hright⟩ := forwardHalfOrbitGluing
    (fun _ ↦ X q) 0 L hL.le (fun t ↦ c (L - t)) (fun t ↦ ζ (t - L))
    hfinite hshift (by simpa only [sub_self] using hjoin)
  have hα0 : α 0 = D.crossSection.parametrization r := by
    calc
      α 0 = c (L - 0) := hleft ⟨le_rfl, hL.le⟩
      _ = D.crossSection.parametrization r := by simpa only [sub_zero] using hcL
  have hevent : α =ᶠ[atTop] (fun t ↦ ζ (t - L)) :=
    (eventually_ge_atTop L).mono (fun t ht ↦ hright ht)
  have htime : Tendsto (fun t : ℝ ↦ t - L) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      tendsto_atTop_add_const_right atTop (-L)
        (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
  have hαlim : Tendsto α atTop (𝓝 (D.incoming.equilibrium q)) :=
    (hζlimit.comp htime).congr' hevent.symm
  have hαray : Tendsto
      (fun t ↦ ‖α t - D.incoming.equilibrium q‖⁻¹ • (α t - D.incoming.equilibrium q))
      atTop (𝓝 (D.incoming.ray q)) := by
    apply (hζray.comp htime).congr'
    filter_upwards [hevent] with t ht
    simp only [Function.comp_def, ht]
  obtain ⟨hs, _, η, _, hη, hη0, hηlim, hηray, _, _, hηavoid⟩ := D.stable_hit q hq
  let B : BranchRoute U X univ D.crossSection := {
    D.incoming with
    ball_in_domain := fun _ _ _ _ ↦ mem_univ _
    corridor_in_domain := fun _ _ _ _ ↦ mem_univ _ }
  have hcompare := saddleHalfOrbitComparison isOpen_univ hX.contDiffOn B q hq
    (-1) (Or.inr rfl)
    (by simpa only [neg_one_mul, neg_pos] using D.incoming_rate_neg q hq) α η
    (hα.mono (by intro t ht; simpa using ht))
    (hη.mono (by intro t ht; simpa using ht)) (by simp) (by simp)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hαlim.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hηlim.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hαray.comp tendsto_neg_atBot_atTop)
    (by simpa only [neg_one_mul, Function.comp_def] using
      hηray.comp tendsto_neg_atBot_atTop)
  have hηmem : η 0 ∈ D.crossSection.image := ⟨_, hs, hη0.symm⟩
  have hαmem : α 0 ∈ D.crossSection.image := ⟨r, hr, hα0.symm⟩
  have hzero (he : α 0 = η 0) : D.stableCoordinate q = r := by
    have h := congrArg D.crossSection.coordinate (hη0.symm.trans (he.symm.trans hα0))
    simpa only [D.crossSection.left_inverse _ hs, D.crossSection.left_inverse _ hr] using h
  rcases hcompare with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · have ht0 : 0 ≤ t := by simpa only [neg_one_mul, neg_nonpos] using ht
    by_cases hz : t = 0
    · exact Or.inl (hzero (hz ▸ he))
    · have htL : t < L := by
        by_contra! hn
        apply hζavoid (t - L) (sub_nonneg.mpr hn)
        have hrt : α t = ζ (t - L) := hright hn
        exact (hrt.symm.trans he).symm ▸ hηmem
      exact Or.inr ⟨L - t, ⟨sub_pos.mpr htL, by linarith [lt_of_le_of_ne ht0 (Ne.symm hz)]⟩,
        (hleft ⟨ht0, htL.le⟩).symm.trans (he.trans hη0)⟩
  · have ht0 : 0 ≤ t := by simpa only [neg_one_mul, neg_nonpos] using ht
    have hz : t = 0 := ht0.eq_or_lt.resolve_right
      (fun hpos ↦ hηavoid t hpos (he.symm ▸ hαmem)) |>.symm
    exact Or.inl (hzero (hz ▸ he.symm))

end Hilbert16.SeparatrixGap
