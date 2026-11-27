import Paper.Analysis.ContinuousEndpointUniqueness
import Mathlib.Analysis.ODE.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Finite-interval return times to a flow-tube section

Source: manuscript §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

open Set

namespace Hilbert16

/-- Two hits of the time-zero slice by a finite integral curve are separated by
at least the full tube time width.

Source: manuscript §2.4, lines 265–280, finite regular transport.
DAG: G11_FlowTubeFiniteReturnTime.
Proof: if the flight is shorter than the tube width, the initial forward tube line
and final backward tube line overlap. ODE uniqueness on two closed subintervals
identifies both with the supplied finite curve. Applying the tube inverse at an
overlap point gives incompatible time coordinates. No half-orbit extension is needed.
-/
theorem integralCurveOn_flowTube_return_time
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
    (L : ℝ) (hL : 0 < L)
    (γ : ℝ → E) (hγ : IsIntegralCurveOn γ (fun _ ↦ X) (Icc 0 L))
    (hγ0 : γ 0 = (e (p, (0, r))).2)
    (hγL : γ L = (e (p, (0, r'))).2) :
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
  have hfirstsub : Icc 0 a ⊆ Icc 0 L := Icc_subset_Icc le_rfl haL.le
  have hfirst (t : ℝ) (ht : t ∈ Icc 0 a) : t ∈ Ioo lo hi :=
    ⟨hlo.trans_le ht.1, ht.2.trans_lt hahi⟩
  have hforward := continuousEndpointUniqueness univ X isOpen_univ hX.contDiffOn
    (Icc 0 a) ordConnected_Icc 0 ⟨le_rfl, ha0.le⟩ γ
    (fun t ↦ (e (p, (t, r))).2) (hγ.mono hfirstsub).continuousOn
    (fun t ht ↦ (hode t (hfirst t ht) r hr).continuousAt.continuousWithinAt)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hγ.mono hfirstsub t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht))
    (fun t ht ↦ hode t (hfirst t (interior_subset ht)) r hr) hγ0
  have hshift (t : ℝ) (ht : t ∈ Icc a L) : t - L ∈ Ioo lo hi :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbackode (t : ℝ) (ht : t ∈ Icc a L) :
      HasDerivAt (fun b ↦ (e (p, (b - L, r'))).2)
        (X (e (p, (t - L, r'))).2) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hode (t - L) (hshift t ht) r' hr').scomp t ((hasDerivAt_id t).sub_const L)
  have hsub : Icc a L ⊆ Icc 0 L := Icc_subset_Icc ha0.le le_rfl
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
  have hea : e (p, (a, r)) = (p, γ a) :=
    Prod.ext (hparam _ (hsource a ⟨hlo.trans ha0, hahi⟩ r hr))
      (hforward ⟨ha0.le, le_rfl⟩).symm
  rw [he, ← hea, e.left_inv (hsource a ⟨hlo.trans ha0, hahi⟩ r hr)] at hinv
  have ht := congrArg (fun z : Q × (ℝ × ℝ) ↦ z.2.1) hinv
  dsimp at ht
  linarith

end Hilbert16
