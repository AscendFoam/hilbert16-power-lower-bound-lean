import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172LeftEvaluation
import Paper.Certificate.Replay.Values.Row172ReflectedLeftEvaluation

/-!
# Upper-upper left corner reserve for bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172LeftCorner11Reserve`.

This scalar component of the left negative reserve uses the independent 960-bit witness
specified in `coord/PROOF_ROUTE.md`, in the context of the manuscript's finite certificate
(`literature/source/Hilbert16_PowerLowerBound_Proof.tex:386-405`). The raw `2 * scale`
reserve is an internal sufficient condition for the source's rounded strict-sign test.
It is not a numerical assertion quoted from the manuscript or its missing attachment.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The upper-upper left product, with reserve `2 * scale`, lies below all reflected products.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`, using the original
`a`, `gamma`, all 49 pairs and `roots[172]` from `literature/source/hilbert16_367_roots.json`.
The numerical proof is recorded in
`dag/nodes/R02_ValueNumeratorRow172LeftCorner11Reserve.json`, including all eight operands,
the five products and the four positive gaps in its `terminal_evidence` field.

Proof. Fix `k = ⟨172, by decide⟩ : Fin 183` and `S = scale = 2^960`. The original left
dyadic is `(75594349576781660415379196, -82)`. Its decoded interval `L` is the singleton
whose endpoint is that mantissa times `2^878`. Let `N = IntervalProgram.neg L`, with
the existing endpoint swap and negation. Set `T = total L`, `V = outer L`, `R = total N`
and `W = outer N` using the original rounded value-mode expressions.

Apply the unconditional equality nodes `R02_ValueNumeratorRow172LeftEvaluation` and
`R02_ValueNumeratorRow172ReflectedLeftEvaluation` to replace these four pairs by their
literal endpoints. These are precisely the `T`, `V`, `R`, `W` operands in the cited
`terminal_evidence`; no candidate table is substituted for the original input. Those
dependencies retain the gamma initializer, every coefficient/exponent pair, signed
division, the inclusive cutoff, the 48 guarded Taylor updates, and reciprocal-before-
squares reconstruction. Their proofs supply the link from the literals to the program.

Multiply the upper endpoints of `T` and `V` to obtain the literal `p` in that evidence.
For `cd = 00, 01, 10, 11`, multiply the corresponding endpoints of `R` and `W` to obtain
`q[cd]`. Direct integer multiplication and addition verify each exact identity
`q[cd] = p + 2*S + gap[cd]`, where the four explicitly recorded gaps are positive
integers. Consequently `p + 2*S ≤ q[cd]` for each of the four choices. Substitute
the products back and introduce the conjunction in the order `00, 01, 10, 11`.
This completes the proof relative to the two exact-evaluation dependencies; the
external arithmetic record is evidence to replay in Lean, not a proof hypothesis.

Corner label `11` means projections `.2` and `.2`. The input is singleton, but rounded
output endpoints need not coincide. The conclusion retains all four reflected corners,
allows equality at the reserve threshold, and performs no final directed division.
There is no positivity, ordering, certificate-acceptance or orientation hypothesis.
-/
theorem row172_left_corner_11_reserve :
    let L := TemplateProgram.leftInterval ⟨172, by decide⟩
    let N := IntervalProgram.neg L
    let T := total L
    let V := outer L
    let R := total N
    let W := outer N
    (T.2 * V.2 + 2 * scale ≤ R.1 * W.1) ∧
      (T.2 * V.2 + 2 * scale ≤ R.1 * W.2) ∧
      (T.2 * V.2 + 2 * scale ≤ R.2 * W.1) ∧
      (T.2 * V.2 + 2 * scale ≤ R.2 * W.2) := by
  dsimp only
  rw [row172_left_evaluation.1, row172_left_evaluation.2,
    row172_reflected_left_evaluation.1, row172_reflected_left_evaluation.2]
  set_option exponentiation.threshold 1024 in
    norm_num [scale, bits]

end Hilbert16.Certificate.Replay.Values
