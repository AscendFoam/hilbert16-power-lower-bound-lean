import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172LeftExactEvaluation
import Paper.Certificate.Replay.Values.Row172LeftReflectedExactEvaluation

/-!
# Left endpoint numerator reserve for bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172LeftNegativeReserve`.

The inclusive `2 * scale` raw-numerator reserve is an agent-written sufficient condition
for the source's strict sign test, not a numerical assertion quoted from the paper.
All expressions below reuse the original value-mode program and its fixed witness inputs.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The original left endpoint of bracket 172 has a negative raw-numerator reserve.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`, using the original
`a`, `gamma`, all 49 pairs, and `roots[172]` in
`literature/source/hilbert16_367_roots.json:2223-2232`.
The reserve `2 * scale` is an internal strengthening of the rounded strict sign test.

Proof. Fix `k = ⟨172, by decide⟩ : Fin 183` and `S = scale = 2^960`.
Set `L = TemplateProgram.leftInterval k` and `N = IntervalProgram.neg L`.
The original left endpoint is `(75594349576781660415379196, -82)`, so `L` is the
singleton with endpoint `75594349576781660415379196 * 2^878`; `N` is its
endpoint-swapped reflection. These abbreviations retain the existing program inputs.

Write `T = total L`, `V = outer L`, `R = total N`, and `W = outer N`.
Let `p00 = T.1*V.1`, `p01 = T.1*V.2`, `p10 = T.2*V.1`, `p11 = T.2*V.2`,
and `q00 = R.1*W.1`, `q01 = R.1*W.2`, `q10 = R.2*W.1`, `q11 = R.2*W.2`.
By the existing definitions, `upper L = max (max p00 p01) (max p10 p11)` and
`lower N = min (min q00 q01) (min q10 q11)`.

The four unconditional arithmetic dependencies
`R02_ValueNumeratorRow172LeftCorner00Reserve`,
`R02_ValueNumeratorRow172LeftCorner01Reserve`,
`R02_ValueNumeratorRow172LeftCorner10Reserve`, and
`R02_ValueNumeratorRow172LeftCorner11Reserve` each bound the corresponding `pab + 2*S`
by all four `qcd`. For each of the four `pab`, apply `le_min` to the first two
inequalities and the last two, and then to those two results. This gives
`pab + 2*S ≤ lower N`, hence `pab ≤ lower N - 2*S` by integer additive cancellation.
Apply `max_le` to the bounds for `p00,p01` and for `p10,p11`, then once more to
obtain `upper L ≤ lower N - 2*S`. Subtract `lower N` and cancel to obtain
`upper L - lower N ≤ -(2*S)`, exactly the stated reserve.

This is the complete assembly argument relative to the four named arithmetic nodes;
their concrete comparisons remain separate proof obligations. All sixteen corner
comparisons are retained. The assembly needs no endpoint-order or positivity premise,
works with arbitrary integer corner values, and includes equality at the threshold.
All 49 original rounded terms and the gamma initializer remain in each `total`.
No final directed division, replacement evaluator, or external checker assumption is used.
-/
theorem row172_left_reserve :
    upper (TemplateProgram.leftInterval ⟨172, by decide⟩) -
      lower (IntervalProgram.neg (TemplateProgram.leftInterval ⟨172, by decide⟩)) ≤
        -(2 * scale) := by
  unfold upper lower
  rw [row172_left_exact_evaluation.1, row172_left_exact_evaluation.2,
      row172_left_reflected_exact_evaluation.1, row172_left_reflected_exact_evaluation.2]
  set_option exponentiation.threshold 2048 in
    norm_num [scale, bits, max_def, min_def]

end Hilbert16.Certificate.Replay.Values
