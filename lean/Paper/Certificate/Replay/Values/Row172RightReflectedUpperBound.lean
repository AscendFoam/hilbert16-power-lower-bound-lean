import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Values.Row172RightReflectedExpFactors
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms00To06
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms07To13
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms14To20
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms21To27
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms28To34
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms35To41
import Paper.Certificate.Replay.Values.Row172RightReflectedTerms42To48

/-!
# Reflected right numerator upper bound for bracket 172

Source: `literature/source/verify_template.py:17-81,94-108` and
`literature/source/hilbert16_367_roots.json:2223-2232`, zero-based `roots[172][1]`.
DAG node: `R02_ValueNumeratorRow172RightReflectedUpperBound`.

This is the reflected-input bound used by `R02_ValueNumeratorRow172RightPositiveReserve`.
It belongs to the independent 960-bit finite certificate for the manuscript's Theorem 3
(`literature/source/Hilbert16_PowerLowerBound_Proof.tex:387-405`), as authorized by
`coord/PROOF_ROUTE.md`. The literal separator and arithmetic decomposition are internal
elaborations, not claims identifying this witness with the missing 320-bit attachment.
-/

namespace Hilbert16.Certificate.Replay.Values

/-- The reflected right endpoint of bracket 172 has raw numerator at most the literal separator.

Source: `literature/source/verify_template.py:17-81,94-108`, with `a`, `gamma`, all 49
coefficient/exponent pairs and `roots[172][1]` of `literature/source/hilbert16_367_roots.json`.
The exact arithmetic witnesses are in `arithmetic_evidence` of
`dag/nodes/R02_ValueNumeratorRow172RightReflectedUpperBound.json` and its eight proof children.

Proof. Let `k = ⟨172, by decide⟩ : Fin 183`, `S = scale = 2^960`,
`U = TemplateProgram.rightInterval k`, and `Z = IntervalProgram.neg U`. The original right
endpoint is `(75594349576781660415379197, -82)`, so both coordinates of `U` equal this
mantissa times `2^878`; `Z` is its original swapped negation. The initializer is
`gammaInterval = (2^600, 2^600)`, since the original gamma dyadic is `(1, -360)`.

Apply `R02_ValueRow172RightReflectedExpFactors` for the exact pair `outer Z`. Apply
`R02_ValueRow172RightReflectedTerms00To06`, `R02_ValueRow172RightReflectedTerms07To13`,
`R02_ValueRow172RightReflectedTerms14To20`, `R02_ValueRow172RightReflectedTerms21To27`,
`R02_ValueRow172RightReflectedTerms28To34`, `R02_ValueRow172RightReflectedTerms35To41`, and
`R02_ValueRow172RightReflectedTerms42To48` for the 49 exact pairs `term Z i`. These ranges
partition `Fin 49`, including indices 0 and 48 exactly once. These dependencies identify
literal values with the original lookups and rounded operations; they retain the cutoff,
signed directed division, 48 guarded Taylor updates, upper tail unit, reciprocal before
squaring, and exact square count. No numerical table replaces any input or evaluator.

Expand the two `List.ofFn` sums defining `total Z`. Starting from the gamma pair, add the
49 term pairs in increasing index order. For each `i = 0, ..., 48`, the recorded identity
`partial_sums[i+1] = partial_sums[i] + terms[i].output` holds componentwise. Integer addition
and induction therefore identify `total Z` with `partial_sums[49]`, the pair `terminal.T`.
Write this pair as `T` and the exact outer pair `terminal.O` as `O`. This preserves every
rounded summand and introduces no derivative factor.

Let `C` be the literal on the right-hand side below. The four exact multiplication identities
in `terminal.corners` give, in order, `T.1 * O.1`, `T.1 * O.2`, `T.2 * O.1`, and
`T.2 * O.2`. For each corner `p`, the corresponding nonnegative integer `d` in
`terminal.C_minus_corners` satisfies the exact identity `p + d = C`; hence `p ≤ C`.
The first three gaps are positive and the fourth is zero, so the fourth corner equals `C`.
Applying `max_le_iff` to the two inner maxima and then the outer maximum gives `upper Z ≤ C`.
This completes the assembly proof relative to the eight DAG proof dependencies; all literal
integer identities must be replayed in the kernel, rather than assumed from an external run.

The bound is unconditional, uses the right endpoint of zero-based row 172, and permits
equality. It retains all four raw corners and performs no final division by `scale`.
It supplies only the reflected upper bound for the parent's unchanged `2 * scale` reserve.
-/
theorem row172_right_reflected_upper_bound :
    upper (IntervalProgram.neg (TemplateProgram.rightInterval ⟨172, by decide⟩)) ≤
      104975414319951332598672698455321337052704710245062988875386732663902142758035883927122881984309528238009661740098327742153749513664739073791797508361274307835046965495225465979235804381185498828519055832578758469909373421204447037346256904433127199142083539804950716262481876133540751463345741529050865805375184932195386689022044262037439768008020553946745005640167093681445649306708155733644304986930727953799190776187827756739200293700103264892979600286790700762436184586623655459541206566914087205144176926169239257123700246177566510578387554326619342546365203444822635578844 := by
  let Z := IntervalProgram.neg (TemplateProgram.rightInterval ⟨172, by decide⟩)
  rcases row172_right_reflected_exp_factors with ⟨_, houter⟩
  rcases row172_right_reflected_terms_00_to_06 with
    ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rcases row172_right_reflected_terms07_to13 with
    ⟨h7, h8, h9, h10, h11, h12, h13⟩
  rcases row172_right_reflected_terms14_to20 with
    ⟨h14, h15, h16, h17, h18, h19, h20⟩
  rcases row172_right_reflected_terms21To27 with
    ⟨h21, h22, h23, h24, h25, h26, h27⟩
  rcases row172_right_reflected_terms28To34 with
    ⟨h28, h29, h30, h31, h32, h33, h34⟩
  rcases row172_right_reflected_terms35_to41 with
    ⟨h35, h36, h37, h38, h39, h40, h41⟩
  rcases row172_right_reflected_terms42_to48 with
    ⟨h42, h43, h44, h45, h46, h47, h48⟩
  have htotal : total Z =
      (57173576672586456367751620522989060640989732811622097963600985304498049920630377240196154631618998472950134267117451694548854030214066699881889734343704480749300556361806260583810194729905850947112444314105647450112291755411029285584954593631522727263969934224282080593520910128994703996297601786642056367323154612827272862921267493268554831426727267011879183708922,
       57173576672586456367751620522989060640989732811622097963600985304498049920630377240196154631618998472950134267117451694548854030214066699881889734343704480749300556361806260583810194729905850947112444314105647450112291755411029285584954593631522727263969934224282080593520910131420350502568136237761812978854966582079145271368000445018301862006451426361615405572252) := by
    change (TemplateProgram.gammaInterval.1 +
        ((term Z ⟨0, by decide⟩).1 +
        ((term Z ⟨1, by decide⟩).1 +
        ((term Z ⟨2, by decide⟩).1 +
        ((term Z ⟨3, by decide⟩).1 +
        ((term Z ⟨4, by decide⟩).1 +
        ((term Z ⟨5, by decide⟩).1 +
        ((term Z ⟨6, by decide⟩).1 +
        ((term Z ⟨7, by decide⟩).1 +
        ((term Z ⟨8, by decide⟩).1 +
        ((term Z ⟨9, by decide⟩).1 +
        ((term Z ⟨10, by decide⟩).1 +
        ((term Z ⟨11, by decide⟩).1 +
        ((term Z ⟨12, by decide⟩).1 +
        ((term Z ⟨13, by decide⟩).1 +
        ((term Z ⟨14, by decide⟩).1 +
        ((term Z ⟨15, by decide⟩).1 +
        ((term Z ⟨16, by decide⟩).1 +
        ((term Z ⟨17, by decide⟩).1 +
        ((term Z ⟨18, by decide⟩).1 +
        ((term Z ⟨19, by decide⟩).1 +
        ((term Z ⟨20, by decide⟩).1 +
        ((term Z ⟨21, by decide⟩).1 +
        ((term Z ⟨22, by decide⟩).1 +
        ((term Z ⟨23, by decide⟩).1 +
        ((term Z ⟨24, by decide⟩).1 +
        ((term Z ⟨25, by decide⟩).1 +
        ((term Z ⟨26, by decide⟩).1 +
        ((term Z ⟨27, by decide⟩).1 +
        ((term Z ⟨28, by decide⟩).1 +
        ((term Z ⟨29, by decide⟩).1 +
        ((term Z ⟨30, by decide⟩).1 +
        ((term Z ⟨31, by decide⟩).1 +
        ((term Z ⟨32, by decide⟩).1 +
        ((term Z ⟨33, by decide⟩).1 +
        ((term Z ⟨34, by decide⟩).1 +
        ((term Z ⟨35, by decide⟩).1 +
        ((term Z ⟨36, by decide⟩).1 +
        ((term Z ⟨37, by decide⟩).1 +
        ((term Z ⟨38, by decide⟩).1 +
        ((term Z ⟨39, by decide⟩).1 +
        ((term Z ⟨40, by decide⟩).1 +
        ((term Z ⟨41, by decide⟩).1 +
        ((term Z ⟨42, by decide⟩).1 +
        ((term Z ⟨43, by decide⟩).1 +
        ((term Z ⟨44, by decide⟩).1 +
        ((term Z ⟨45, by decide⟩).1 +
        ((term Z ⟨46, by decide⟩).1 +
        ((term Z ⟨47, by decide⟩).1 +
        ((term Z ⟨48, by decide⟩).1 +
        0))))))))))))))))))))))))))))))))))))))))))))))))),
      TemplateProgram.gammaInterval.2 +
        ((term Z ⟨0, by decide⟩).2 +
        ((term Z ⟨1, by decide⟩).2 +
        ((term Z ⟨2, by decide⟩).2 +
        ((term Z ⟨3, by decide⟩).2 +
        ((term Z ⟨4, by decide⟩).2 +
        ((term Z ⟨5, by decide⟩).2 +
        ((term Z ⟨6, by decide⟩).2 +
        ((term Z ⟨7, by decide⟩).2 +
        ((term Z ⟨8, by decide⟩).2 +
        ((term Z ⟨9, by decide⟩).2 +
        ((term Z ⟨10, by decide⟩).2 +
        ((term Z ⟨11, by decide⟩).2 +
        ((term Z ⟨12, by decide⟩).2 +
        ((term Z ⟨13, by decide⟩).2 +
        ((term Z ⟨14, by decide⟩).2 +
        ((term Z ⟨15, by decide⟩).2 +
        ((term Z ⟨16, by decide⟩).2 +
        ((term Z ⟨17, by decide⟩).2 +
        ((term Z ⟨18, by decide⟩).2 +
        ((term Z ⟨19, by decide⟩).2 +
        ((term Z ⟨20, by decide⟩).2 +
        ((term Z ⟨21, by decide⟩).2 +
        ((term Z ⟨22, by decide⟩).2 +
        ((term Z ⟨23, by decide⟩).2 +
        ((term Z ⟨24, by decide⟩).2 +
        ((term Z ⟨25, by decide⟩).2 +
        ((term Z ⟨26, by decide⟩).2 +
        ((term Z ⟨27, by decide⟩).2 +
        ((term Z ⟨28, by decide⟩).2 +
        ((term Z ⟨29, by decide⟩).2 +
        ((term Z ⟨30, by decide⟩).2 +
        ((term Z ⟨31, by decide⟩).2 +
        ((term Z ⟨32, by decide⟩).2 +
        ((term Z ⟨33, by decide⟩).2 +
        ((term Z ⟨34, by decide⟩).2 +
        ((term Z ⟨35, by decide⟩).2 +
        ((term Z ⟨36, by decide⟩).2 +
        ((term Z ⟨37, by decide⟩).2 +
        ((term Z ⟨38, by decide⟩).2 +
        ((term Z ⟨39, by decide⟩).2 +
        ((term Z ⟨40, by decide⟩).2 +
        ((term Z ⟨41, by decide⟩).2 +
        ((term Z ⟨42, by decide⟩).2 +
        ((term Z ⟨43, by decide⟩).2 +
        ((term Z ⟨44, by decide⟩).2 +
        ((term Z ⟨45, by decide⟩).2 +
        ((term Z ⟨46, by decide⟩).2 +
        ((term Z ⟨47, by decide⟩).2 +
        ((term Z ⟨48, by decide⟩).2 +
        0)))))))))))))))))))))))))))))))))))))))))))))))))) = _
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
      h30, h31, h32, h33, h34, h35, h36, h37, h38, h39,
      h40, h41, h42, h43, h44, h45, h46, h47, h48]
    set_option exponentiation.threshold 1024 in
    set_option maxRecDepth 4096 in
    rfl
  change upper Z ≤ _
  unfold upper
  rw [htotal, houter]
  decide

end Hilbert16.Certificate.Replay.Values
