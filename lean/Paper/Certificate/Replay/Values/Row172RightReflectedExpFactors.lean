import Paper.Certificate.Replay.Values.Definitions
import Paper.Certificate.Replay.Shared

/-!
# Exponential factors at the reflected right endpoint of bracket 172

Source: `literature/source/verify_template.py:17-81,94-108` and the original fields
`a`, `roots[172][1]` in `literature/source/hilbert16_367_roots.json`.
DAG node: `R02_ValueRow172RightReflectedExpFactors`.
Manuscript correspondence: `literature/source/Hilbert16_PowerLowerBound_Proof.tex:387-405`,
section 4.1, the finite certificate for Theorem 3.

This is an exact intermediate evaluation for the independent 960-bit witness authorized in
`coord/PROOF_ROUTE.md`. It supplies the common inner exponential to the seven reflected-right
term blocks (indices 00--06 through 42--48), and the outer exponential to
`R02_ValueNumeratorRow172RightReflectedUpperBound`. The original inputs and integer evaluator
are used directly. These intermediate identities are an elaboration of the certificate route;
they do not identify this witness with the missing 320-bit attachment.
-/

namespace Hilbert16.Certificate.Replay.Values

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 2048 in
/-- Exact common exponential and outer exponential at the reflected right endpoint of row 172.

Source: `literature/source/verify_template.py:17-81,94-108`, with original witness fields
`a` and `roots[172][1]` in `literature/source/hilbert16_367_roots.json:2223-2232`.
All record names in this proof refer to `arithmetic_evidence` in
`dag/nodes/R02_ValueRow172RightReflectedExpFactors.json`; its literal integer witnesses
are retained there for the stage-3 kernel replay.

Proof. Set `S = scale = 2^960`, `k = (172 : Fin 183)`, `U = rightInterval k` and `Z = neg U`.

1. The original `bracketRaw k` right component is `(75594349576781660415379197, -82)`.
   Since `-82 + 960 = 878`, decoding gives `U = (u,u)` with
   `u = 75594349576781660415379197 * 2^878`. Swapping and negating endpoints gives
   `Z = (-u,-u)`. Likewise the original `aRaw` is `(3619630669166631734475479811931096,-108)`;
   its shift is 852, so `aInterval = (A,A)` with
   `A = 3619630669166631734475479811931096 * 2^852`.
   These are the literal pairs `U`, `Z`, and `a_interval` in the node.

2. Every division record `[l,h,rl,rh]` for numerators `nl,nh` and positive denominators
   `dl,dh` supplies `nl = l*dl + rl` and `-nh = (-h)*dh + rh`, with
   `0 <= rl < dl` and `0 <= rh < dh`. These equalities and bounds force the exact floor
   `nl/dl = l` and ceiling `ceilDiv nh dh = h`, by `Shared.divCert` and `Shared.ceilCert`.
   For the sole multiplication record, all four products of endpoints of `(A,A)` and `Z`
   coincide. Their minimum and maximum are the stored `min` and `max`. Its two division
   denominators are `S` and its remainders are both zero. Apply `Shared.mulCert` to obtain
   exactly `mul aInterval Z = outer_exp.input`. In particular, this signed multiplication
   uses the original outward rounding; its input is the right reflected endpoint.

3. The two `exps` records have scalar inputs `Z.1` and `outer_exp.input.1`. Both satisfy
   `-960*S < x < 0`, so neither the zero branch nor the inclusive cutoff applies. Their
   magnitudes `a = abs x` satisfy `2^(size-1) <= a < 2^size`, with sizes 964 and 968.
   Thus the original `Nat.size` reduction gives `r = size - 940`, respectively 24 and 28,
   and denominator `d = S * 2^r` in each case.

4. Start each original Taylor loop at `(k,p,q,lo,hi) = (0,S,S,S,S)`.
   For the j-th `updates` row `[p',q',rp,rq]`, the previous `q` is greater than 1.
   Apply step 2 with numerators `p*a,q*a` and both denominators `d*j` to obtain the new
   terms `p',q'`. The new state is `(j,p',q',lo+p',hi+q')`. `Shared.stepActive` and
   `Shared.iterateSucc` identify these states with the original guarded iterator.
   Each record has exactly 40 active rows. Its stored `final_state` is the state obtained
   by these additions and has `q <= 1`; `Shared.stepHalted` supplies the remaining 8
   unchanged updates, completing exactly 48 updates. `Shared.reducedCert` now gives
   the stored `reduced = (lo,hi+1)`, including exactly one upper tail unit.

5. Each reduced lower endpoint is positive. Apply step 2 to `reciprocal` using numerators
   `S^2,S^2` and denominators `reduced.2,reduced.1`. `Shared.reciprocalCert` and
   `Shared.negativeCert` identify the stored `before_squares` with the original negative
   branch. This reciprocal occurs before any square. For each `squares` row the
   numerators are the squares of the preceding endpoints and both denominators are `S`.
   Step 2, `Shared.squareCert`, and `Shared.squareSucc` prove by induction exactly
   24 or 28 directed squares. `Shared.expCert` then gives each literal scalar `output`.

6. The endpoint links in `exp_Z` are `[0,0]` and those in `outer_exp` are `[1,1]`.
   Apply `Shared.intervalCert` to each scalar equality twice. Singleton inputs retain
   both output endpoints: the first output has width 107 and the second width 1.
   Thus `expInterval Z` is exactly `exp_Z.output`, the first pair below. Step 2 identifies
   the argument of the second interval exponential with `mul aInterval Z`. Unfolding
   `outer` gives exactly `outer_exp.output`, the second pair below. Conjoin the equalities.

The 80 active updates, 16 halted updates, 52 squares, two reciprocals and one multiplication
account for every operation used here, including all 135 pairs of directed divisions.
The literal arithmetic witnesses and these finite inductions provide the proof route;
external computation is only a diagnostic, never a hypothesis. Stage 3 must check the
identities, bounds, input lookups and substitutions in the Lean kernel.
-/
theorem row172_right_reflected_exp_factors :
    let Z := IntervalProgram.neg (TemplateProgram.rightInterval ⟨172, by decide⟩)
    IntervalProgram.expInterval Z =
      (1583681208867335715850299944092501403434069015606800201377126402554189074745495005653482344898207325692176861035998226737956494682724549705537964341663123314446956415160871373654098443777693135326974539925669137157293663537530487519763168886516991256907157248548628282515061419401164,
       1583681208867335715850299944092501403434069015606800201377126402554189074745495005653482344898207325692176861035998226737956494682724549705537964341663123314446956415160871373654098443777693135326974539925669137157293663537530487519763168886516991256907157248548628282515061419401271) ∧
    outer Z =
      (1836082687656741710706489007157689618975203475986705753090803584472602920504622359270463055118217300172881590188224074109582327270309908924889273824931786429221399013440012698250997584890917811310207410297469685296,
       1836082687656741710706489007157689618975203475986705753090803584472602920504622359270463055118217300172881590188224074109582327270309908924889273824931786429221399013440012698250997584890917811310207410297469685297) := by
  dsimp only
  constructor
  · replay_exp_signed (-152344060768781440112010935919188332886943468083855892184415602285854714668949354867864686771330237258978117351016615504317655053526604355495063283350081953590110513142496418838472211436506709970260380658727216846945328764706132959486876825187815458998873684313496690959734080593632761479168) (-152344060768781440112010935919188332886943468083855892184415602285854714668949354867864686771330237258978117351016615504317655053526604355495063283350081953590110513142496418838472211436506709970260380658727216846945328764706132959486876825187815458998873684313496690959734080593632761479168)
  · unfold outer
    have hm : IntervalProgram.mul TemplateProgram.aInterval
        (IntervalProgram.neg (TemplateProgram.rightInterval ⟨172, by decide⟩)) =
        ((-1699222520276838690847538904236678034889033988858233544962777206705717719442397971759222476582840852424811837904410910685893943258395571818777192432887880785594051587461146251366827647937434036621757669935804003776552681716460209876653050738332798222582584798426282846423231879566511401074688), (-1699222520276838690847538904236678034889033988858233544962777206705717719442397971759222476582840852424811837904410910685893943258395571818777192432887880785594051587461146251366827647937434036621757669935804003776552681716460209876653050738332798222582584798426282846423231879566511401074688)) := by
      replay_mul 108697752651304424458170145666402238383535839363422782534289742754459585397773174616678183070184625693559313175732133981512940737651974473783684020712283423301549939155336268280796053703751074139191072698314095412106952380021882015003153753714919306183362863347901150849809839039629928431616 108697752651304424458170145666402238383535839363422782534289742754459585397773174616678183070184625693559313175732133981512940737651974473783684020712283423301549939155336268280796053703751074139191072698314095412106952380021882015003153753714919306183362863347901150849809839039629928431616 (-152344060768781440112010935919188332886943468083855892184415602285854714668949354867864686771330237258978117351016615504317655053526604355495063283350081953590110513142496418838472211436506709970260380658727216846945328764706132959486876825187815458998873684313496690959734080593632761479168) (-152344060768781440112010935919188332886943468083855892184415602285854714668949354867864686771330237258978117351016615504317655053526604355495063283350081953590110513142496418838472211436506709970260380658727216846945328764706132959486876825187815458998873684313496690959734080593632761479168)
    rw [hm]
    replay_exp_signed (-1699222520276838690847538904236678034889033988858233544962777206705717719442397971759222476582840852424811837904410910685893943258395571818777192432887880785594051587461146251366827647937434036621757669935804003776552681716460209876653050738332798222582584798426282846423231879566511401074688) (-1699222520276838690847538904236678034889033988858233544962777206705717719442397971759222476582840852424811837904410910685893943258395571818777192432887880785594051587461146251366827647937434036621757669935804003776552681716460209876653050738332798222582584798426282846423231879566511401074688)

end Hilbert16.Certificate.Replay.Values
