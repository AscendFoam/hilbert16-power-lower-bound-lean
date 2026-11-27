import Paper.Geometry.SeparatrixGap
import Paper.Analysis.SmoothNonautonomousFlow
import Paper.Analysis.SelectedSectionHit

/-! # Transporting a smooth stable seed back to the original section
Source: manuscript §2.3, lines 232–250, and §2.4, lines 265–280.
-/
noncomputable section
open Set
open scoped ContDiff Topology
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- A smooth family of seeds on a finite forward reference solution has a smooth
selected backward hit on the unchanged signed section, at any interior coordinate.

Source: manuscript §2.3, lines 232–250, and §2.4, lines 265–280; the finite
transport step of separatrix continuation. DAG: G11_StableSeedSectionHit.

Proof: extend the reference solution by smooth finite-time ODE dependence, with
initial time at its terminal seed. Compose with the smooth moving seed and reverse
the observation time. Translate only the scalar coordinate by the fixed reference
hit, inside a smaller interval contained in the original section. The selected-hit
implicit function theorem gives smooth time and coordinate functions. Translating
the coordinate back yields a hit on the original section. Agreement with the base
solution and the reversed ODE follow from the flow. Only within derivatives of the
original reference curve are used, including at its endpoints. This does not assert
avoidance of other section hits or identify the hit with a supplied stable center.
-/
theorem stableSeedSectionHit
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiff ℝ ∞ (fun z : Q × Plane ↦ X z.1 z.2))
    (S : SignedSection) (r : ℝ) (hr : r ∈ Ioo (-S.radius) S.radius)
    (L : ℝ) (hL : 0 < L) (γ : ℝ → Plane)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ X p) (Icc 0 L))
    (hstart : γ 0 = S.parametrization r)
    (htrans : deriv S.parametrization r 0 * X p (γ 0) 1 -
      deriv S.parametrization r 1 * X p (γ 0) 0 ≠ 0)
    (b : Q → Plane) (hb : ContDiffOn ℝ ∞ b U) (hbp : b p = γ L) :
    ∃ (W : Set Q) (δ : ℝ) (τ h : Q → ℝ) (c : Q → ℝ → Plane),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ τ W ∧ ContDiffOn ℝ ∞ h W ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ c z.1 z.2) (W ×ˢ Ioo (-δ) (L + δ)) ∧
      τ p = L ∧ h p = r ∧
      (∀ t ∈ Icc 0 L, c p t = γ (L - t)) ∧
      ∀ q ∈ W, τ q ∈ Ioo 0 (L + δ) ∧ h q ∈ Ioo (-S.radius) S.radius ∧
        c q 0 = b q ∧ c q (τ q) = S.parametrization (h q) ∧
        ∀ t ∈ Ioo (-δ) (L + δ), HasDerivAt (c q) (-X q (c q t)) t := by
  obtain ⟨δ, A, Φ, hδ, hA, hpA, _, hΦ, hinit, _, hode, href, _⟩ :=
    smoothNonautonomousFlow univ (fun q _ z ↦ X q z) isOpen_univ
      (hX.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffOn
      0 L L p γ hL.le ⟨hL.le, le_rfl⟩ hγ.continuousOn
      (fun t ht ↦ (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ mem_univ _)
  let data : Q → Q × ℝ × Plane := fun q ↦ (q, L, b q)
  have hdata : ContDiffOn ℝ ∞ data U :=
    contDiffOn_id.prodMk (contDiffOn_const.prodMk hb)
  let V := U ∩ data ⁻¹' A
  have hV : IsOpen V := hdata.continuousOn.isOpen_inter_preimage hU hA
  have hpV : p ∈ V := ⟨hp, by simpa only [mem_preimage, data, hbp] using hpA⟩
  let c : Q → ℝ → Plane := fun q t ↦ Φ (data q) (L - t)
  have htime (t : ℝ) (ht : t ∈ Ioo (-δ) (L + δ)) :
      L - t ∈ Ioo (0 - δ) (L + δ) := by constructor <;> linarith [ht.1, ht.2]
  have hc : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ c z.1 z.2)
      (V ×ˢ Ioo (-δ) (L + δ)) :=
    hΦ.comp ((hdata.comp contDiffOn_fst (fun _ hz ↦ hz.1.1)).prodMk
      (contDiffOn_const.sub contDiffOn_snd)) (fun _ hz ↦ ⟨hz.1.2, htime _ hz.2⟩)
  have hcinit (q : Q) (hq : q ∈ V) : c q 0 = b q := by
    simpa only [c, sub_zero] using hinit (data q) hq.2
  have hcref (t : ℝ) (ht : t ∈ Icc 0 L) : c p t = γ (L - t) := by
    simpa only [c, data, hbp] using href (L - t) (by constructor <;> linarith [ht.1, ht.2])
  have hcode (q : Q) (hq : q ∈ V) (t : ℝ) (ht : t ∈ Ioo (-δ) (L + δ)) :
      HasDerivAt (c q) (-X q (c q t)) t := by
    simpa only [c, data, Function.comp_def, zero_sub, neg_smul, one_smul] using
      (hode (data q) hq.2 (L - t) (htime t ht)).scomp t
        ((hasDerivAt_const t L).sub (hasDerivAt_id t))
  let ρ := min (r + S.radius) (S.radius - r) / 2
  have hρ : 0 < ρ := half_pos (lt_min (by linarith [hr.1]) (sub_pos.mpr hr.2))
  have hsmall (x : ℝ) (hx : x ∈ Ioo (-ρ) ρ) : r + x ∈ Ioo (-S.radius) S.radius := by
    have hl := min_le_left (r + S.radius) (S.radius - r)
    have hu := min_le_right (r + S.radius) (S.radius - r)
    dsimp [ρ] at hx
    constructor <;> linarith [hx.1, hx.2, hr.1, hr.2]
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let o : Q → ℝ → ℝ × ℝ := fun _ x ↦ E (S.parametrization (r + x))
  have ho : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ o z.1 z.2) (U ×ˢ Ioo (-ρ) ρ) :=
    E.contDiff.comp_contDiffOn (S.parametrization_smooth.comp
      (contDiffOn_const.add contDiffOn_snd) (fun _ hz ↦ hsmall _ hz.2))
  have hdo : deriv (o p) 0 = E (deriv S.parametrization r) := by
    have hd := (S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
    have hd' : HasDerivAt S.parametrization (deriv S.parametrization r) (r + 0) := by
      simpa only [add_zero] using hd.hasDerivAt
    convert! (E.hasFDerivAt.comp_hasDerivAt 0
      (hd'.scomp 0 ((hasDerivAt_const 0 r).add (hasDerivAt_id 0)))).deriv using 1
    simp
  have hbase : E (c p L) = o p 0 := by rw [hcref L ⟨hL.le, le_rfl⟩]; simp [o, hstart]
  have hvel : HasDerivAt (fun t ↦ E (c p t)) (E (-X p (γ 0))) L := by
    have hd := E.hasFDerivAt.comp_hasDerivAt L
      (hcode p hpV L (by constructor <;> linarith))
    convert! hd using 1
    rw [hcref L ⟨hL.le, le_rfl⟩, sub_self]
    rfl
  have hdet : (deriv (o p) 0).1 * (E (-X p (γ 0))).2 -
      (deriv (o p) 0).2 * (E (-X p (γ 0))).1 ≠ 0 := by
    rw [hdo]
    change deriv S.parametrization r 0 * (-X p (γ 0) 1) -
      deriv S.parametrization r 1 * (-X p (γ 0) 0) ≠ 0
    convert neg_ne_zero.mpr htrans using 1
    ring
  obtain ⟨B, R, w, τ, h, hB, hpB, hBV, hR, hRρ, hw, hwL, hwδ,
    hτ, hh, hτp, hhp, hτmem, hhmem, hhit, _⟩ :=
    selectedSectionHit U p hU hp ρ hρ o ho (V ×ˢ univ) L δ
      (fun q _ t ↦ E (c q t)) (hV.prod isOpen_univ) ⟨hpV, mem_univ _⟩ hL hδ
      (E.contDiff.comp_contDiffOn (hc.comp
        (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun _ hz ↦ ⟨hz.1.1, hz.2⟩)))
      hbase (E (-X p (γ 0))) hvel hdet
  let W : Set Q := {q | (q, (0 : ℝ)) ∈ B}
  have hWV (q : Q) (hq : q ∈ W) : q ∈ V := (hBV hq).1
  refine ⟨W, δ, fun q ↦ τ q 0, fun q ↦ r + h q 0, c,
    hB.preimage (continuous_id.prodMk continuous_const), hpB,
    (fun q hq ↦ (hWV q hq).1), hδ,
    hτ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hq ↦ hq),
    contDiffOn_const.add (hh.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hq ↦ hq)),
    hc.mono (prod_mono hWV Subset.rfl), hτp, by simp only [hhp, add_zero], hcref, ?_⟩
  intro q hq
  have hτq := hτmem (q, 0) hq
  have hhq := hhmem (q, 0) hq
  refine ⟨⟨by linarith [hτq.1], by linarith [hτq.2]⟩,
    hsmall _ ⟨by linarith [hhq.1], hhq.2.trans hRρ⟩,
    hcinit q (hWV q hq), E.injective (hhit (q, 0) hq), hcode q (hWV q hq)⟩

end Hilbert16.SeparatrixGap
