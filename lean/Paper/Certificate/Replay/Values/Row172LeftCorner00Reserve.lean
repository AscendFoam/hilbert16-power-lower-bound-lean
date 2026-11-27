import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172LeftExactEvaluation
import Paper.Certificate.Replay.Values.Row172LeftReflectedExactEvaluation

/-!
# Left corner 00 reserve at bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172LeftCorner00Reserve`.

This is one of four corner blocks used to assemble the left negative numerator reserve.
It uses the existing original value-mode expressions and compares raw products before
final directed division. The `2 * scale` reserve is an internal sufficient condition,
stronger than the source's rounded strict-sign test, not a numerical assertion of the paper.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The left 00 product plus `2 * scale` lies below all four reflected corner products.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`; the original
`a`, `gamma`, all 49 pairs and `roots[172]` in `literature/source/hilbert16_367_roots.json`.
The complete literal arithmetic is recorded in the corresponding DAG node's
`arithmetic_evidence`, with original-input traces in the two exact-evaluation dependencies.

Proof. Let `k = ⟨172, by decide⟩ : Fin 183`, `S = scale = 2^960`,
`L = TemplateProgram.leftInterval k` and `N = IntervalProgram.neg L`.
The original left raw endpoint is `(75594349576781660415379196, -82)`, hence
`L = (m * 2^878, m * 2^878)` for that literal mantissa `m`. The definition of `neg`
swaps and negates endpoints, so `N = (-m * 2^878, -m * 2^878)`.
Set `T = total L`, `V = outer L`, `R = total N` and `W = outer N`.

Apply `R02_ValueNumeratorRow172LeftExactEvaluation` to identify `T` and `V` with
its two exact decimal pairs. Apply `R02_ValueNumeratorRow172LeftReflectedExactEvaluation`
to identify `R` and `W` with its two exact decimal pairs. These unconditional dependencies
retain the original input lookups, gamma initializer, all 49 summands, and every internal
rounding operation. Their proofs are separate obligations, not hypotheses of this theorem.

Let `p = T.1 * V.1`, `q00 = R.1 * W.1`, `q01 = R.1 * W.2`,
`q10 = R.2 * W.1` and `q11 = R.2 * W.2`. Substitute the exact pairs and multiply
as integers. Subtract `p + 2 * 2^960` separately from each of the four `q` values.
The four exact differences are supplied, digit for digit, in this node's
`arithmetic_evidence.comparisons` in order 00, 01, 10, 11. Each is a positive
541-digit integer beginning with 51511953260278522188; in particular, each separately
satisfies `5 * 10^540 ≤ q - p - 2 * 2^960 < 6 * 10^540` by integer arithmetic.
Thus each difference is nonnegative. Add `p + 2*S` to each nonnegativity inequality to obtain
`p + 2*S ≤ q00`, `p + 2*S ≤ q01`, `p + 2*S ≤ q10` and `p + 2*S ≤ q11`.
Conjoin those four conclusions in that order, and substitute the original definitions.
This is the requested conjunction, including equality at the reserve threshold.

No winning reflected corner is inferred from endpoint order or positivity. In particular,
singleton inputs do not justify collapsing interval outputs to singletons. Cutoff terms
retain their upper contributions. The reserve is `2*S` on raw products, not `2*S^2`,
and no final division or derivative-mode expression is introduced. The exact evaluations
and subsequent four comparisons must ultimately be checked by Lean; external arithmetic
execution is only a diagnostic and is not a proof premise.
-/
theorem row172_left_corner_00_reserve :
    let L := TemplateProgram.leftInterval ⟨172, by decide⟩
    let N := IntervalProgram.neg L
    let T := total L
    let V := outer L
    let R := total N
    let W := outer N
    (T.1 * V.1 + 2 * scale ≤ R.1 * W.1) ∧
    (T.1 * V.1 + 2 * scale ≤ R.1 * W.2) ∧
    (T.1 * V.1 + 2 * scale ≤ R.2 * W.1) ∧
    (T.1 * V.1 + 2 * scale ≤ R.2 * W.2) := by
  dsimp only
  rw [row172_left_exact_evaluation.1, row172_left_exact_evaluation.2,
    row172_left_reflected_exact_evaluation.1, row172_left_reflected_exact_evaluation.2]
  set_option exponentiation.threshold 1024 in
    norm_num [scale, bits]

end Hilbert16.Certificate.Replay.Values
