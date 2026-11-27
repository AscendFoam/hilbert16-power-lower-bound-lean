import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172LeftReserve
import Paper.Certificate.Replay.Values.Row172RightPositiveReserve

/-!
# Original value numerator reserves for bracket 172

Source: `literature/source/verify_template.py:17-81,99-112,119-125` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172]`.
DAG node: `R02_ValueNumeratorRow172`.

This is the 173rd bracket of the independent 960-bit witness. The existing `Margins`
predicate retains both orientations and the inclusive `2 * scale` raw-numerator reserves.
The reserves strengthen the source's rounded strict-sign test; they are internal proof
obligations, not a quoted numerical assertion of the paper. The two endpoint reserve
nodes carry the arithmetic; this node only assembles their conclusions.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The original value-mode numerator reserves at zero-based bracket 172.

Source: `literature/source/verify_template.py:17-81,99-112,119-125`, with the original
parameters, all 49 pairs, and `roots[172]` in `literature/source/hilbert16_367_roots.json`.
The `2 * scale` strengthening is internal to this formalization.

Proof. Set `k = ⟨172, by decide⟩ : Fin 183`, `S = scale = 2^960`,
`L = TemplateProgram.leftInterval k`, and `U = TemplateProgram.rightInterval k`.
The original raw endpoints are `(75594349576781660415379196, -82)` and
`(75594349576781660415379197, -82)`. Their decoded singleton endpoints are the
respective mantissas times `2^878`; thus this is precisely the 173rd source bracket.
Keep `IntervalProgram.neg`, `lower` and `upper` as defined, including all rounded
value-mode summands and all four corner products.

Apply the unconditional dependency `R02_ValueNumeratorRow172RightPositiveReserve`
to obtain `2*S ≤ lower U - upper (IntervalProgram.neg U)`. Apply the unconditional
dependency `R02_ValueNumeratorRow172LeftNegativeReserve` at the same index to obtain
`upper L - lower (IntervalProgram.neg L) ≤ -(2*S)`. Introduce their conjunction in
that order, then introduce the left disjunct. Unfolding `Margins` identifies the
result with the claimed statement. This is the complete assembly proof relative
to those two DAG dependencies, whose arithmetic proofs remain open.

The statement has no orientation or certificate hypothesis and includes equality
at either reserve threshold. No adjacent-row fact, parity rule, derivative bound,
or external numerical output is used as a premise. Both dependencies must retain
all original inputs and rounding rules; they are not replaced by strict rounded signs.
-/
theorem row172 : Margins ⟨172, by decide⟩ := by
  exact Or.inl ⟨row172_right_positive_reserve, row172_left_reserve⟩

end Hilbert16.Certificate.Replay.Values
