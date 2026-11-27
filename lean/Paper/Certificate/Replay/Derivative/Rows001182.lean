import Paper.Certificate.Replay.Derivative.Kernel
import Paper.Certificate.DerivativeEndpointCandidateLink
import Paper.Certificate.DerivativeCandidateReserve

/-!
# Original derivative numerator margins for indices 1 through 182

Source: `literature/source/verify_template.py`, lines 17–81, 99–108 and 123–125,
with the unchanged independent witness in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_DerivativeMarginRows001182`.

The twice-scale raw numerator reserve is an agent-written sufficient condition for the
original rounded derivative sign check. The existing `Margin` definition retains the
original right-endpoint value selector and every original rounded operation. The theorem
below states its remaining 182 instances; it does not introduce a replacement predicate.
Its proof is postponed to stage 3. The two imported arithmetic obligations are themselves
still open, and neither external computation nor a successful check is a premise.
-/

namespace Hilbert16.Certificate.Replay.Derivative

/-- The original numerator reserve holds at every nonzero bracket index.

Source: `literature/source/verify_template.py`, lines 17–81, 99–108 and 123–125;
the unchanged independent witness and the agent-written twice-scale strengthening.
DAG node: `R02_DerivativeMarginRows001182`.

Natural-language proof, using the two unconditional child obligations:

1. Fix `k : Fin 183` with `k.val ≠ 0`. Write `U = rightInterval k` and
`W = ((leftInterval k).1, U.2)`, and destructure `derivativeEndpointCandidates k`
as `(p, (q, (TW, (VW, (TN, VN)))))`. Apply `derivative_endpoint_candidate_link`
at this same `k`. Its first two equalities identify the actual value-mode outputs
`P.1` and `Q.2` at `U` and `neg U` with `p` and `q`. Its four interval equalities
identify `total W`, `expInterval (mul aInterval W)`, `total (neg W)` and
`expInterval (mul aInterval (neg W))` with `TW`, `VW`, `TN` and `VN`.
The accumulator expressions agree by unfolding `total` and the true branch of `term`:
both use `mul gammaInterval aInterval` and the same 49 already-rounded summands.

2. Unfold `Margin`, `numerators` and `corners`, and substitute those six equalities.
The original selector becomes exactly `q < p`; the four products in each minimum
and maximum become the corresponding products of `TW,VW` and `TN,VN`. In the
`q < p` branch, `derivative_candidate_reserve k` gives the sum of the two minima
at least `2 * scale`. Otherwise it gives the sum of the two maxima at most
`-(2 * scale)`. These are exactly the two required branches, so the reserve theorem
proves the rewritten proposition. Quantify over the arbitrary nonzero `k`.

The linkage and candidate reserve must each be proved independently; this argument
does not assume them as additional hypotheses of the present theorem. No rounded
product is moved across a sum, and no final derivative division is substituted for
the raw numerator reserve.

Edge cases: `k.val ≠ 0` includes exactly indices 1 through 182; index 0 is handled
separately by `row000` in `Assembly`. Equality of selector operands selects the
negative branch. Weak inequalities include equality at either reserve threshold.
Full endpoint-swapping negation of the whole hull and all four corner products are
retained, with no endpoint-order or sign hypothesis. This is the only placeholder
in this module.
-/
theorem rows001182 : ∀ k : Fin 183, k.val ≠ 0 → Margin k := by
  intro k _
  let row := derivativeEndpointCandidates k
  set_option maxRecDepth 2048 in
    obtain ⟨hP, hQ, hTW, hVW, hTN, hVN⟩ := derivative_endpoint_candidate_link k
    change _ = row.1 at hP
    change _ = row.2.1 at hQ
    change total ((TemplateProgram.leftInterval k).1, (TemplateProgram.rightInterval k).2) =
      row.2.2.1 at hTW
    change IntervalProgram.expInterval (IntervalProgram.mul TemplateProgram.aInterval
      ((TemplateProgram.leftInterval k).1, (TemplateProgram.rightInterval k).2)) =
      row.2.2.2.1 at hVW
    change total (IntervalProgram.neg
      ((TemplateProgram.leftInterval k).1, (TemplateProgram.rightInterval k).2)) =
      row.2.2.2.2.1 at hTN
    change IntervalProgram.expInterval (IntervalProgram.mul TemplateProgram.aInterval
      (IntervalProgram.neg
        ((TemplateProgram.leftInterval k).1, (TemplateProgram.rightInterval k).2))) =
      row.2.2.2.2.2 at hVN
    dsimp only [Margin, numerators]
    rw [hP, hQ, hTW, hVW, hTN, hVN]
    exact derivative_candidate_reserve k

end Hilbert16.Certificate.Replay.Derivative
