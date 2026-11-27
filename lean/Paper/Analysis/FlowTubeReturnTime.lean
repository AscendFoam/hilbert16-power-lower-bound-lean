import Paper.Analysis.FlowTubeHalfOrbit

/-! # A lower bound for return times to a flow-tube section

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

open Set

namespace Hilbert16

/-- A positive return to the time-zero slice of an injective flow tube takes at
least the full length of its time interval. The two transverse coordinates may
be different, and neither half of the comparison requires an auxiliary support.

Source: manuscript §2.4, regular transport; DAG `G11_FlowTubeReturnTime`.
Proof: suppose the return time `L` is smaller than `hi - lo`. Choose a time `a`
strictly between `max 0 (L + lo)` and `min L hi`. The original solution agrees
with its initial tube line at `a`, by forward uniqueness. Backward uniqueness on
`[a,L]`, starting from the return point, identifies it also with the returning
tube line at time coordinate `a-L`. Apply the chart's left inverse to both
representations: their time coordinates give `a = a-L`, contradicting `L>0`.
Only a non-strict bound is asserted, since the two open tube segments need not
overlap when `L = hi-lo`.
-/
theorem integralCurve_flowTube_return_time
    {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph (Q × (ℝ × ℝ)) (Q × E))
    (p : Q) (X : E → E) (hX : ContDiff ℝ 1 X)
    (lo hi r r' : ℝ) (hlo : lo < 0) (hhi : 0 < hi)
    (hsource : ∀ t ∈ Ioo lo hi, ∀ a ∈ ({r, r'} : Set ℝ),
      (p, (t, a)) ∈ e.source)
    (hparam : ∀ z ∈ e.source, (e z).1 = z.1)
    (hode : ∀ t ∈ Ioo lo hi, ∀ a ∈ ({r, r'} : Set ℝ),
      HasDerivAt (fun b ↦ (e (p, (b, a))).2) (X (e (p, (t, a))).2) t)
    (γ : ℝ → E) (hγ : IsIntegralCurveOn γ (fun _ ↦ X) (Ici 0))
    (hγ0 : γ 0 = (e (p, (0, r))).2)
    (L : ℝ) (hL : 0 < L) (hγL : γ L = (e (p, (0, r'))).2) :
    hi - lo ≤ L := by
  by_contra! hshort
  have hr : r ∈ ({r, r'} : Set ℝ) := by simp
  have hr' : r' ∈ ({r, r'} : Set ℝ) := by simp
  have hgap : max 0 (L + lo) < min L hi := by
    exact max_lt (lt_min hL hhi) (lt_min (by linarith) (by linarith))
  obtain ⟨a, ha₁, ha₂⟩ := exists_between hgap
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha₁
  have halo : L + lo < a := (le_max_right _ _).trans_lt ha₁
  have haL : a < L := ha₂.trans_le (min_le_left _ _)
  have hahi : a < hi := ha₂.trans_le (min_le_right _ _)
  have hforward := integralCurve_eq_flowTube e p X hX hi r hhi
    (fun t ht ↦ hsource t ⟨hlo.trans_le ht.1, ht.2⟩ r hr) hparam
    (fun t ht ↦ hode t ⟨hlo.trans_le ht.1, ht.2⟩ r hr) γ hγ hγ0 a ⟨ha0.le, hahi⟩
  have hshift (t : ℝ) (ht : t ∈ Icc a L) : t - L ∈ Ioo lo hi :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbackode (t : ℝ) (ht : t ∈ Icc a L) :
      HasDerivAt (fun b ↦ (e (p, (b - L, r'))).2)
        (X (e (p, (t - L, r'))).2) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hode (t - L) (hshift t ht) r' hr').scomp t ((hasDerivAt_id t).sub_const L)
  have hsub : Icc a L ⊆ Ici 0 := fun _ ht ↦ ha0.le.trans ht.1
  have hback := continuousEndpointUniqueness univ X isOpen_univ hX.contDiffOn
    (Icc a L) ordConnected_Icc L ⟨haL.le, le_rfl⟩ γ
    (fun t ↦ (e (p, (t - L, r'))).2) (hγ.mono hsub).continuousOn
    (fun t ht ↦ (hbackode t ht).continuousAt.continuousWithinAt)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hγ.mono hsub t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))
    (fun t ht ↦ hbackode t (interior_subset ht)) (by simpa using hγL)
  have he : e (p, (a - L, r')) = (p, γ a) :=
    Prod.ext (hparam _ (hsource _ (hshift a ⟨le_rfl, haL.le⟩) r' hr'))
      (hback ⟨le_rfl, haL.le⟩).symm
  have hinv := e.left_inv (hsource _ (hshift a ⟨le_rfl, haL.le⟩) r' hr')
  rw [he, hforward.2] at hinv
  have ht := congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.1) hinv
  dsimp at ht
  linarith

end Hilbert16
