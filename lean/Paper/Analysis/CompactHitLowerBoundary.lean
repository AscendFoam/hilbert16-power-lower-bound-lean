import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! # A concrete lower-endpoint obstruction to smooth hit identification
Source: manuscript §2.4, lines 265–280, finite transport of stable branches.
-/

open Set Filter
open scoped Topology
namespace Hilbert16

/-- Either competing hits agree locally with the selected hit, or the reference
curve meets the lower section endpoint a positive time before its selected hit.

Source: manuscript §2.4, lines 265–280; DAG G11_CompactHitLowerBoundary.
Proof: if no such endpoint contact exists, the compact rectangle
`[0,L-gap/2] × [-R,R-epsilon]` contains no base contact. At its lower coordinate
endpoint use the assumed absence of a boundary contact; at every other coordinate
use open-section avoidance. Joint continuity and compactness preserve all these
non-equalities on one parameter neighborhood. Continuity of the selected time puts
every competing hit in that rectangle, contradicting the non-equalities.
The lower coordinate bound on the competing hits and continuity at the original
lower endpoint are essential. No continuity of the supplied coordinate is assumed.
-/
theorem compactHitLowerBoundaryAlternative {Q E : Type*}
    [TopologicalSpace Q] [MetricSpace E]
    (U : Set Q) (p : Q) (hU : IsOpen U) (hp : p ∈ U)
    (L δ R ε gap : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hgap : 0 < gap)
    (c : Q → ℝ → E) (σ : ℝ → E) (τ m h : Q → ℝ)
    (hc : ContinuousOn (fun z : Q × ℝ ↦ c z.1 z.2) (U ×ˢ Ioo (-δ) (L + δ)))
    (hσ : ∀ y ∈ Ico (-R) R, ContinuousAt σ y)
    (hτ : ContinuousAt τ p) (hτp : τ p = L)
    (hbounds : ∀ q ∈ U, -R < m q ∧ m q + ε ≤ R)
    (hbase : ∀ t ∈ Ico 0 L, ∀ y ∈ Ioo (-R) R, c p t ≠ σ y)
    (hcompare : ∀ q ∈ U, m q = h q ∨ ∃ t ∈ Ioo 0 (τ q),
      gap ≤ τ q - t ∧ c q t = σ (m q)) :
    (m =ᶠ[𝓝 p] h) ∨ ∃ t ∈ Icc 0 (L - gap / 2), c p t = σ (-R) := by
  by_cases hend : ∃ t ∈ Icc 0 (L - gap / 2), c p t = σ (-R)
  · exact Or.inr hend
  left
  let K : Set (ℝ × ℝ) := Icc 0 (L - gap / 2) ×ˢ Icc (-R) (R - ε)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have havoid : {z : Q × (ℝ × ℝ) | c z.1 z.2.1 ≠ σ z.2.2} ∈
      𝓝 p ×ˢ nhdsSet K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    have ht : z.1 ∈ Ico 0 L := ⟨hz.1.1, by linarith [hz.1.2]⟩
    have hy : z.2 ∈ Ico (-R) R := ⟨hz.2.1, by linarith [hz.2.2]⟩
    rw [← nhds_prod_eq]
    have hc' : ContinuousAt (fun w : Q × (ℝ × ℝ) ↦ c w.1 w.2.1) (p, z) :=
      (hc.continuousAt ((hU.prod isOpen_Ioo).mem_nhds
        ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)).comp
          (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have hs' : ContinuousAt (fun w : Q × (ℝ × ℝ) ↦ σ w.2.2) (p, z) :=
      (hσ z.2 hy).comp (f := fun w : Q × (ℝ × ℝ) ↦ w.2.2)
        (x := (p, z)) continuous_snd.snd.continuousAt
    apply (hc'.ne_iff_eventually_ne hs').mp
    by_cases he : z.2 = -R
    · exact fun heq ↦ hend ⟨z.1, hz.1, he ▸ heq⟩
    · exact hbase z.1 ht z.2 ⟨lt_of_le_of_ne hy.1 (Ne.symm he), hy.2⟩
  obtain ⟨V, hV, Z, hZ, hVZ⟩ := Filter.mem_prod_iff.mp havoid
  have hnear : ∀ᶠ q in 𝓝 p, τ q < L + gap / 2 :=
    hτ.eventually (isOpen_Iio.mem_nhds
      (show τ p < L + gap / 2 by rw [hτp]; linarith))
  filter_upwards [hU.mem_nhds hp, hV, hnear] with q hq hqV hqτ
  rcases hcompare q hq with heq | ⟨t, ht, htime, heq⟩
  · exact heq
  · have hmem : (t, m q) ∈ K :=
      ⟨⟨ht.1.le, by linarith⟩,
        ⟨(hbounds q hq).1.le, by linarith [(hbounds q hq).2]⟩⟩
    exact False.elim (hVZ (a := (q, (t, m q)))
      ⟨hqV, subset_of_mem_nhdsSet hZ hmem⟩ heq)

end Hilbert16
