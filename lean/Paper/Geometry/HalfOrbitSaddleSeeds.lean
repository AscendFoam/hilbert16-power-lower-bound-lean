import Paper.Geometry.ParameterOrientedSaddleChart
import Paper.Geometry.NormalizedPositiveCurve

/-!
# Saddle branch seeds in a prescribed ball

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 232–250
and §2.4 lines 265–274; `coord/PROOF_ROUTE.md`, Section 2, items 3–4.
This is the local branch continuation adapter needed before finite transport to the
original whole section. The ball radius is supplied by the caller.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- The prescribed-ball seed construction needs only the backward reference half-orbit.

Source: manuscript §2.3 lines 232–250 and §2.4 lines 265–274; the same local saddle
continuation argument as `prescribedBallSaddleSeeds`. DAG: G11_HalfOrbitSaddleSeeds.

Proof: restrict the eventual reference tail to times below -1. On that open part
of the half-line the within-derivative is an ordinary derivative, so backward
confinement, inverse-chart continuity and the normalized-ray limit identify a
positive axis coordinate. Choose one sufficiently late seed and use the smooth
parameter charts and their complete negative axis trajectories. Joint continuity
keeps these trajectories inside the prescribed ball. No reference solution at
positive times, nor derivative across time zero, is required.
-/
theorem prescribedBallSaddleSeedsOn
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) (U ×ˢ univ))
    (a : Plane) (hequilibrium : ∀ q ∈ U, X q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (X q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurveOn γ (fun _ ↦ X 0) (Iic 0))
    (hγregular : ∀ t ≤ 0, X 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ray))
    (R : ℝ) (hR : 0 < R) :
    ∃ (W : Set Q) (L : ℝ) (b : Q → Plane) (ζ : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < L ∧
      ContDiffOn ℝ ∞ b W ∧ b 0 = γ (-L) ∧
      (∀ t ≤ -L, γ t ∈ Metric.ball a R) ∧
      (∀ q ∈ W, ζ q 0 = b q ∧
        (∀ t ≤ 0, HasDerivAt (ζ q) (X q (ζ q t)) t) ∧
        (∀ t ≤ 0, ζ q t ∈ Metric.ball a R ∧ ζ q t ≠ a) ∧
        Tendsto (ζ q) atBot (𝓝 a) ∧
        Tendsto (fun t ↦ ‖ζ q t - a‖⁻¹ • (ζ q t - a)) atBot (𝓝 ray)) := by
  classical
  obtain ⟨W₀, d, c, k, H, hchart⟩ := parameterOrientedSaddleChart U hU hzero
    (U ×ˢ univ) (hU.prod isOpen_univ) X hX a (fun _ hq ↦ ⟨hq, mem_univ _⟩)
    hequilibrium ray hunit rate hrate hpositive heigenvector hopposite
  dsimp only at hchart
  obtain ⟨hW₀, h0W₀, hW₀U, hd, hc, hsource, hH, hder, hpaths, hbackward⟩ := hchart
  let B := Ioo (-d) d ×ˢ Ioo (-d) d
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simpa using hd, hd⟩, ⟨by simpa using hd, hd⟩⟩
  -- Joint continuity puts a common short axis segment in the prescribed ball.
  have hHcont : ContinuousAt (fun p : Q × (ℝ × ℝ) ↦ H p.1 p.2) (0, 0) :=
    hH.continuousOn.continuousAt
      ((hW₀.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨h0W₀, hB0⟩)
  have hHball : ∀ᶠ p : Q × (ℝ × ℝ) in 𝓝 (0, 0), H p.1 p.2 ∈ Metric.ball a R := by
    apply hHcont.eventually
    change Metric.ball a R ∈ 𝓝 (H 0 0)
    rw [(hsource 0 h0W₀).2]
    exact Metric.ball_mem_nhds a hR
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hHball
  let W := W₀ ∩ Metric.ball (0 : Q) ρ
  have hW : IsOpen W := hW₀.inter Metric.isOpen_ball
  have h0W : (0 : Q) ∈ W := ⟨h0W₀, Metric.mem_ball_self hρ⟩
  have hWW₀ : W ⊆ W₀ := inter_subset_left
  have hWU : W ⊆ U := hWW₀.trans hW₀U
  have haxisBall (q : Q) (hq : q ∈ W) (v : ℝ) (hv : |v| < ρ) :
      H q (0, v) ∈ Metric.ball a R := by
    apply hρball (y := (q, (0, v)))
    simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
      sub_zero, abs_zero, max_lt_iff] using
      And.intro (Metric.mem_ball.mp hq.2) (And.intro hρ hv)
  -- Lift the reference tail through the base inverse chart. Backward confinement
  -- puts every point of that tail on the unstable axis.
  let C := H 0 '' B
  have hC : IsOpen C := (H 0).isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_Ioo) (hsource 0 h0W₀).1
  have haC : a ∈ C := ⟨0, hB0, (hsource 0 h0W₀).2⟩
  obtain ⟨A₀, hA₀⟩ := eventually_atBot.mp (hlimit.eventually (hC.mem_nhds haC))
  let A := min A₀ (-1)
  have hA (t : ℝ) (ht : t ≤ A) : γ t ∈ C := hA₀ t (ht.trans (min_le_left _ _))
  have hAneg : A < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let v : ℝ → ℝ := fun t ↦ ((H 0).symm (γ t)).2
  have hvaxis (t : ℝ) (ht : t ≤ A) : γ t = H 0 (0, v t) := by
    have hpath : ∀ s ≤ 0, γ (s + t) ∈ C ∧
        HasDerivAt (fun s ↦ γ (s + t)) (X 0 (γ (s + t))) s := by
      intro s hs
      refine ⟨hA _ (by linarith), ?_⟩
      have hshift : HasDerivAt (fun s : ℝ ↦ s + t) 1 s := by
        simpa using (hasDerivAt_id s).add_const t
      simpa only [Function.comp_def, one_smul] using ((hγ (s + t) (by change s + t ≤ 0; linarith)).hasDerivAt
        (Iic_mem_nhds (by linarith))).scomp s hshift
    have hfirst := hbackward 0 h0W₀ (fun s ↦ γ (s + t)) hpath
    simp only [zero_add] at hfirst
    obtain ⟨z, hz, hzeq⟩ := hA t ht
    have hinv : (H 0).symm (γ t) = z := by
      rw [← hzeq, (H 0).left_inv ((hsource 0 h0W₀).1 hz)]
    have hzaxis : z = (0, v t) := Prod.ext (by simpa only [hinv] using hfirst)
      (congrArg Prod.snd hinv).symm
    rw [← hzaxis]
    exact hzeq.symm
  have hvne (t : ℝ) (ht : t ≤ A) : v t ≠ 0 := by
    intro hz
    have heq := hvaxis t ht
    rw [hz, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W₀).2] at heq
    exact hγregular t (ht.trans hAneg.le) (heq ▸ hequilibrium 0 hzero)
  have hatarget : a ∈ (H 0).target := by
    rw [← (hsource 0 h0W₀).2]
    exact (H 0).map_source ((hsource 0 h0W₀).1 hB0)
  have hinv0 : (H 0).symm a = 0 := by
    rw [← (hsource 0 h0W₀).2, (H 0).left_inv ((hsource 0 h0W₀).1 hB0)]
  have hvlim : Tendsto v atBot (𝓝 0) := by
    simpa only [v, Function.comp_def, hinv0, Prod.snd_zero] using
      (continuous_snd.continuousAt.tendsto.comp
        ((H 0).continuousAt_symm hatarget).tendsto).comp hlimit
  -- A scalar projection detects the prescribed orientation without choosing a
  -- sign for each reference time.
  have hray0 : ray ≠ 0 := by intro hz; simp [hz] at hunit
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ray i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hray0 (funext hn)
  let π : Plane →L[ℝ] ℝ := (ray i)⁻¹ • ContinuousLinearMap.proj i
  have hπ : π ray = 1 := by simp [π, hi]
  have hproj : ∀ᶠ t in atBot, 0 < π (γ t - a) := by
    have hh : Tendsto (fun t ↦ π (‖γ t - a‖⁻¹ • (γ t - a))) atBot (𝓝 1) := by
      simpa only [Function.comp_def, hπ] using π.continuous.continuousAt.tendsto.comp hray
    filter_upwards [(tendsto_order.mp hh).1 0 zero_lt_one] with t ht
    rw [map_smul, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (norm_nonneg _))
  have hvpunct : Tendsto v atBot (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hvlim, (eventually_le_atBot A).mono (fun t ht ↦ hvne t ht)⟩
  have hsl : Tendsto (fun t ↦ (v t)⁻¹ • (γ t - a)) atBot (𝓝 (k 0 • ray)) := by
    have hh := (hder 0 h0W₀).2.tendsto_slope.comp hvpunct
    apply hh.congr'
    filter_upwards [eventually_le_atBot A] with t ht
    simp only [Function.comp_def, slope_def_module, sub_zero]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W₀).2]
    rw [← hvaxis t ht]
  have hslπ : Tendsto (fun t ↦ (v t)⁻¹ * π (γ t - a)) atBot (𝓝 (k 0)) := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul, hπ, mul_one] using
      π.continuous.continuousAt.tendsto.comp hsl
  have hvpos : ∀ᶠ t in atBot, 0 < v t := by
    filter_upwards [hproj, (tendsto_order.mp hslπ).1 0 (hder 0 h0W₀).1] with t ht hs
    exact inv_pos.mp (pos_of_mul_pos_left hs ht.le)
  have hsmall : ∀ᶠ t in atBot, v t < min d ρ :=
    (tendsto_order.mp hvlim).2 _ (lt_min hd hρ)
  obtain ⟨A', hA'⟩ := eventually_atBot.mp
    ((eventually_le_atBot A).and (hvpos.and hsmall))
  let T := max 1 (-A')
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htA' : -T ≤ A' := by dsimp only [T]; linarith [le_max_right (1 : ℝ) (-A')]
  have hseed := hA' (-T) htA'
  let x := v (-T)
  have hx : 0 < x := hseed.2.1
  have hxd : x < d := (lt_min_iff.mp hseed.2.2).1
  have hxρ : x < ρ := (lt_min_iff.mp hseed.2.2).2
  let b : Q → Plane := fun q ↦ H q (0, x)
  have hb : ContDiffOn ℝ ∞ b W := hH.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦
      ⟨hWW₀ hq, ⟨⟨by linarith, hd⟩, ⟨by linarith, hxd⟩⟩⟩)
  have hb0 : b 0 = γ (-T) := (hvaxis _ hseed.1).symm
  have hrefTail : ∀ t ≤ -T, γ t ∈ Metric.ball a R := by
    intro t ht
    have hh := hA' t (ht.trans htA')
    rw [hvaxis t hh.1]
    exact haxisBall 0 h0W _ (by rw [abs_of_pos hh.2.1]; exact (lt_min_iff.mp hh.2.2).2)
  have pathExists (q : Q) (hq : q ∈ W) : ∃ ζ : ℝ → Plane,
      ζ 0 = b q ∧ (∀ t ≤ 0, HasDerivAt ζ (X q (ζ t)) t) ∧
      Tendsto ζ atBot (𝓝 a) ∧
      Tendsto (fun t ↦ ‖ζ t - a‖⁻¹ • (ζ t - a)) atBot (𝓝 ray) ∧
      ∀ t ≤ 0, ζ t ∈ Metric.ball a R ∧ ζ t ≠ a := by
    obtain ⟨u, hu0, hulim, hu⟩ := hpaths q (hWW₀ hq) x ⟨hx, hxd⟩
    have hubound (t : ℝ) (ht : t ≤ 0) : u t ≤ x := by
      have he : Real.exp (c * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le ht)
      exact (hu t ht).2.1.trans ((mul_le_mul_of_nonneg_left he hx.le).trans_eq (mul_one x))
    have haxiscont : ContinuousAt (fun z : ℝ ↦ H q (0, z)) 0 := (hder q (hWW₀ hq)).2.continuousAt
    refine ⟨fun t ↦ H q (0, u t), by simp only [hu0, b],
      (fun t ht ↦ (hu t ht).2.2), ?_, ?_, ?_⟩
    · simpa only [Function.comp_def, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl,
        (hsource q (hWW₀ hq)).2] using haxiscont.tendsto.comp hulim
    · exact normalizedPositiveCurve (hder q (hWW₀ hq)).2 (hsource q (hWW₀ hq)).2
        (hder q (hWW₀ hq)).1 hunit hulim
        ((eventually_le_atBot 0).mono (fun t ht ↦ (hu t ht).1))
    · intro t ht
      have hupos := (hu t ht).1
      refine ⟨haxisBall q hq _ (by rw [abs_of_pos hupos]; exact (hubound t ht).trans_lt hxρ), ?_⟩
      intro heq
      have hmem : ((0 : ℝ), u t) ∈ B :=
        ⟨⟨by linarith, hd⟩, ⟨by linarith, (hubound t ht).trans_lt hxd⟩⟩
      have hinj := (H q).injOn ((hsource q (hWW₀ hq)).1 hmem)
        ((hsource q (hWW₀ hq)).1 hB0) (heq.trans (hsource q (hWW₀ hq)).2.symm)
      exact (ne_of_gt hupos) (congrArg Prod.snd hinj)
  let ζ : Q → ℝ → Plane := fun q ↦ if hq : q ∈ W then (pathExists q hq).choose else fun _ ↦ a
  refine ⟨W, T, b, ζ, hW, h0W, hWU, hT, hb, hb0, hrefTail, ?_⟩
  intro q hq
  have hs := (pathExists q hq).choose_spec
  simp only [ζ, dite_eq_left hq]
  exact ⟨hs.1, hs.2.1, hs.2.2.2.2, hs.2.2.1, hs.2.2.2.1⟩

/-- The forward-time version of `prescribedBallSaddleSeedsOn`.
Source: manuscript §2.3 lines 232–250. Reverse both physical time and the field;
the negative stable eigenvalue becomes positive, and the selected unit ray stays
unchanged. Reverse the constructed tails back to get the original forward ODE.
DAG: G11_HalfOrbitSaddleSeeds. -/
theorem prescribedBallStableSeedsOn
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) (U ×ˢ univ))
    (a : Plane) (hequilibrium : ∀ q ∈ U, X q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hnegative : ∀ q ∈ U, rate q < 0)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (X q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      0 < r ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurveOn γ (fun _ ↦ X 0) (Ici 0))
    (hγregular : ∀ t ≥ 0, X 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atTop (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atTop (𝓝 ray))
    (R : ℝ) (hR : 0 < R) :
    ∃ (W : Set Q) (L : ℝ) (b : Q → Plane) (ζ : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < L ∧
      ContDiffOn ℝ ∞ b W ∧ b 0 = γ L ∧
      (∀ t ≥ L, γ t ∈ Metric.ball a R) ∧
      (∀ q ∈ W, ζ q 0 = b q ∧
        (∀ t ≥ 0, HasDerivAt (ζ q) (X q (ζ q t)) t) ∧
        (∀ t ≥ 0, ζ q t ∈ Metric.ball a R ∧ ζ q t ≠ a) ∧
        Tendsto (ζ q) atTop (𝓝 a) ∧
        Tendsto (fun t ↦ ‖ζ q t - a‖⁻¹ • (ζ q t - a)) atTop (𝓝 ray)) := by
  let Y : Q → Plane → Plane := fun q z ↦ -X q z
  have heigen (q : Q) (hq : q ∈ U) :
      fderiv ℝ (Y q) a ray = (-rate q) • ray := by
    rw [show Y q = fun z ↦ -X q z from rfl, fderiv_fun_neg]
    simp [heigenvector q hq]
  have hopp (q : Q) (hq : q ∈ U) : ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (Y q) a w = r • w := by
    obtain ⟨r, w, hr, hw, he⟩ := hopposite q hq
    refine ⟨-r, w, neg_neg_of_pos hr, hw, ?_⟩
    rw [show Y q = fun z ↦ -X q z from rfl, fderiv_fun_neg]
    simp [he]
  have hrev : IsIntegralCurveOn (fun t ↦ γ (-t)) (fun _ ↦ Y 0) (Iic 0) := by
    intro t ht
    have hn : -t ∈ Ici (0 : ℝ) := by exact neg_nonneg.mpr (show t ≤ 0 from ht)
    simpa only [Y, Function.comp_def, neg_smul, one_smul] using
      (hγ (-t) hn).scomp t (hasDerivAt_id t).neg.hasDerivWithinAt
        (show MapsTo (fun t : ℝ ↦ -t) (Iic 0) (Ici 0) from
          by intro x hx; exact neg_nonneg.mpr (show x ≤ 0 from hx))
  obtain ⟨W, L, b, η, hW, h0W, hWU, hL, hb, hb0, htail, hη⟩ :=
    prescribedBallSaddleSeedsOn U hU hzero Y hX.neg a
      (fun q hq ↦ by simp [Y, hequilibrium q hq]) ray hunit (fun q ↦ -rate q)
      hrate.neg (fun q hq ↦ neg_pos.mpr (hnegative q hq)) heigen hopp
      (fun t ↦ γ (-t)) hrev
      (fun t ht ↦ neg_ne_zero.mpr (hγregular (-t) (neg_nonneg.mpr ht)))
      (hlimit.comp tendsto_neg_atBot_atTop) (hray.comp tendsto_neg_atBot_atTop) R hR
  refine ⟨W, L, b, fun q t ↦ η q (-t), hW, h0W, hWU, hL, hb,
    by simpa using hb0, ?_, ?_⟩
  · intro t ht
    simpa using htail (-t) (neg_le_neg ht)
  · intro q hq
    obtain ⟨hη0, hηode, hηball, hηlim, hηray⟩ := hη q hq
    refine ⟨by simpa using hη0, ?_, fun t ht ↦ hηball (-t) (neg_nonpos.mpr ht),
      hηlim.comp tendsto_neg_atTop_atBot, hηray.comp tendsto_neg_atTop_atBot⟩
    intro t ht
    simpa only [Y, Function.comp_def, neg_smul, one_smul, neg_neg] using
      (hηode (-t) (neg_nonpos.mpr ht)).scomp t (hasDerivAt_id t).neg

end Hilbert16.SeparatrixGap
