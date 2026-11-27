import Hilbert16.Paper.Template
import Paper.Certificate.WitnessData
import Paper.Certificate.IntervalExponentials
import Mathlib.Analysis.Calculus.Deriv.Basic
import Paper.Certificate.TemplateEnclosure
import Paper.Certificate.FiniteAcceptance
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum

/-!
# Real inequalities certified by the fixed independent witness

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.1, lines 389–401;
the independent replacement `literature/source/hilbert16_367_roots.json` and
`literature/source/verify_template.py`, lines 92–132. DAG node: `R02_CertificateChecks`.

The statement uses the exact real values of the literal witness, the source template,
and Mathlib's ordinary derivative. Each derivative sign holds on the entire closed
bracket, including both endpoints. The sign may differ between brackets.

The conclusion is unconditional: neither successful external execution nor an abstract
certificate-validity hypothesis is an input. The proof is postponed to stage 3, using
interval soundness, template enclosure, and kernel-checked finite acceptance. This
module does not count roots; that is the purpose of `R03_RootCertification`.
-/

namespace Hilbert16.Certificate

open WitnessData

/-- All parameter, bracket, and derivative inequalities for the fixed independent witness.

Source: manuscript §4.1, lines 389–401, and the independent 960-bit checker
`literature/source/verify_template.py`, lines 92–132, applied to the literal data in
`WitnessData`. DAG node: `R02_CertificateChecks`.

Proof. Set S = 2^960 > 0. Use `R02_FiniteAcceptance` to obtain every successful test
of the closed Boolean in `D_R02_TemplateProgram`. This is a theorem about the actual
integer computation, to be proved in Lean; a Python report supplies no premise.
The finite tuple types ensure that exactly the 49 coefficient pairs and 183 brackets
are used in their original order. Interpret every raw pair (m,e) as m*2^e through
`dyadicValue`. In particular gammaRaw = (1,-360) gives gamma = 2^(-360).

By `R01_IntervalExponentials`, decoding each raw parameter gives an ordered interval
enclosing its exact real value. The accepted parameter tests make the integer lower
endpoints strictly positive. Dividing these lower bounds by S proves positivity of
a, gamma, and every alpha i and b i.

For bracket k, write L_k and U_k for the decoded left and right endpoints. The
accepted ordering tests give
prev < L_k.low <= L_k.high < U_k.low <= U_k.high < 22*S,
where prev is zero for the first bracket and U_(k-1).high thereafter. Decoder soundness
gives L_k.low/S <= u k <= L_k.high/S and U_k.low/S <= v k <= U_k.high/S.
Division by S > 0 proves u k < v k < 22 and, for successive brackets,
v (k-1) < u k. The first lower bound is positive; induction gives positivity of
every u k. Chaining the successive strict inequalities gives v k < u l for k < l.

Apply `R02_TemplateEnclosure` in value mode to L_k and U_k. Its outputs enclose
H (u k) and H (v k), respectively, for the same source-defined template H in the
statement. Primitive sign soundness from `R01_IntervalExponentials` converts each
accepted sign into a strict real sign. The endpoint signs are opposite, so their
product is negative, by the two possible sign cases. A failed sign test is rejected
and cannot contribute any of these conclusions.

The ordered integer hull W_k = (L_k.low, U_k.high) encloses every real point in
Set.Icc (u k) (v k), by the decoder bounds just established. Apply
`R02_TemplateEnclosure` in derivative mode to this one hull. The same output interval
encloses deriv H x for every x in the bracket; it is not merely an endpoint estimate.
The accepted derivative sign is either +1 or -1. Sign soundness therefore gives
either a positive derivative throughout the bracket or a negative derivative
throughout the bracket, with the disjunction outside the quantifier over x.
The checker's additional equality of derivative sign and right endpoint sign is
retained in the finite acceptance proof and is compatible with this conclusion.

For the origin use the singleton interval (0,0), which encloses zero. Derivative-mode
enclosure and the accepted sign -1 give deriv H 0 < 0. The derivative identity used
by template enclosure is H'(z) = F'(z) + F'(-z), since H(z) = F(z) - F(-z);
it is the ordinary derivative of the source template. The strict sign at each
bracket point and at zero implies the two explicit nonvanishing conclusions.
Assemble all these inequalities. This proof uses the authorized independent witness,
with no identification with the unavailable original 320-bit attachment.

Edge cases: positivity excludes zero parameters; u k < v k makes each bracket
nonempty, and strict separation excludes touching brackets. The origin lies outside
all positive brackets. Decoded intervals are used only as enclosures of the exact
dyadics, not as substitutes for them. No assertion excludes additional roots.
The only proof placeholder in this module is this named theorem.
-/
theorem certificate_checks :
    let H := Hilbert16.template 49 a gamma alpha b
    0 < a ∧ 0 < gamma ∧ gamma = (2 : ℝ) ^ (-360 : ℤ) ∧
      (∀ i : Fin 49, 0 < alpha i ∧ 0 < b i) ∧
      (∀ k : Fin 183,
        0 < u k ∧ u k < v k ∧ v k < 22 ∧ H (u k) * H (v k) < 0) ∧
      (∀ k l : Fin 183, k < l → v k < u l) ∧
      (∀ k : Fin 183,
        (∀ x ∈ Set.Icc (u k) (v k), 0 < deriv H x) ∨
          (∀ x ∈ Set.Icc (u k) (v k), deriv H x < 0)) ∧
      deriv H 0 < 0 ∧
      (∀ k : Fin 183, ∀ x ∈ Set.Icc (u k) (v k), deriv H x ≠ 0) ∧
      deriv H 0 ≠ 0 := by
  open TemplateProgram IntervalProgram in
  · let H := Hilbert16.template 49 a gamma alpha b
    change 0 < a ∧ 0 < gamma ∧ gamma = (2 : ℝ) ^ (-360 : ℤ) ∧ _
    have hs : 0 < (scale : ℝ) := by
      exact_mod_cast (show 0 < scale from pow_pos (by decide : (0 : ℤ) < 2) bits)
    have accepted := finite_acceptance
    simp only [certificateAccepted, Bool.and_eq_true] at accepted
    obtain ⟨⟨hp, ho⟩, hbr⟩ := accepted
    have hp' : (0 < aInterval.1 ∧ 0 < gammaInterval.1) ∧
        ∀ i : Fin 49, 0 < (coefficientInterval i).1 ∧ 0 < (exponentInterval i).1 := by
      simp only [parameterOK, Bool.and_eq_true] at hp
      refine ⟨of_decide_eq_true hp.1, fun i ↦ ?_⟩
      have hall := hp.2
      simp only [List.all_eq_true] at hall
      exact of_decide_eq_true (hall _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have ha := correct.dyadic_sound aRaw
    have hg := correct.dyadic_sound gammaRaw
    have hc (i : Fin 49) := correct.dyadic_sound (pairRaw i).1
    have hb (i : Fin 49) := correct.dyadic_sound (pairRaw i).2
    have hl (k : Fin 183) := correct.dyadic_sound (bracketRaw k).1
    have hu (k : Fin 183) := correct.dyadic_sound (bracketRaw k).2
    have enc (Z : ScaledInterval) (hZ : Z.Ordered) :
        (witnessH Z false).Ordered ∧ (witnessH Z true).Ordered ∧
          ∀ z : ℝ, Z.Encloses z →
            (witnessH Z false).Encloses (H z) ∧
            (witnessH Z true).Encloses (deriv H z) := by
      have h := template_enclosure 49 a gamma alpha b
        aInterval gammaInterval coefficientInterval exponentInterval
        ha.1 hg.1 (fun i ↦ (hc i).1) (fun i ↦ (hb i).1)
        ha.2 hg.2 (fun i ↦ (hc i).2) (fun i ↦ (hb i).2) Z hZ
      exact ⟨h.2.2.1, h.2.2.2.1, fun z hz ↦ (h.2.2.2.2 z hz).2.2⟩
    -- Decode the successful stateful fold without evaluating any certificate entries.
    have fold_sound (ks : List (Fin 183)) : ∀ (p : ℤ) (ok : Bool),
        (ks.foldl (fun state k ↦
          ((rightInterval k).2, state.2 && bracketOK state.1 k)) (p, ok)).2 = true →
        ok = true ∧ (∀ k ∈ ks, bracketOK p k = true) ∧
          ks.Pairwise (fun i j ↦ (rightInterval i).2 < (leftInterval j).1) := by
      induction ks with
      | nil => simp
      | cons k ks ih =>
        intro p ok h
        obtain ⟨hflag, htail, hpair⟩ := ih (rightInterval k).2
          (ok && bracketOK p k) h
        simp only [Bool.and_eq_true] at hflag
        obtain ⟨hok, hk⟩ := hflag
        have hk' := hk
        simp only [bracketOK, Bool.and_eq_true, decide_eq_true_eq] at hk'
        have hpk : p < (rightInterval k).2 :=
          lt_of_lt_of_le (lt_of_lt_of_le hk'.1.1 hk'.1.2.1 |>.trans hk'.1.2.2.1)
            hk'.1.2.2.2.1
        refine ⟨hok, ?_, List.pairwise_cons.mpr ⟨?_, hpair⟩⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hk
          · have hj' := htail j hj
            simp only [bracketOK, Bool.and_eq_true, decide_eq_true_eq] at hj' ⊢
            exact ⟨⟨hpk.trans hj'.1.1, hj'.1.2⟩, hj'.2⟩
        · intro j hj
          have hj' := htail j hj
          simp only [bracketOK, Bool.and_eq_true, decide_eq_true_eq] at hj'
          exact hj'.1.1
    have hf := fold_sound (List.ofFn (fun k : Fin 183 ↦ k)) 0 true hbr
    have hcheck (k : Fin 183) : bracketOK 0 k = true :=
      hf.2.1 k (List.mem_ofFn.mpr ⟨k, rfl⟩)
    have horder (k l : Fin 183) (hkl : k < l) :
        (rightInterval k).2 < (leftInterval l).1 := List.pairwise_ofFn.mp hf.2.2 hkl
    have checked (k : Fin 183) := hcheck k
    simp only [bracketOK, Bool.and_eq_true, decide_eq_true_eq] at checked
    have positive (X : ScaledInterval) (x : ℝ) (hx : X.Encloses x)
        (hlo : 0 < X.1) : 0 < x :=
      (div_pos (by exact_mod_cast hlo) hs).trans_le hx.1
    have separated (X Y : ScaledInterval) (x y : ℝ)
        (hx : X.Encloses x) (hy : Y.Encloses y) (hxy : X.2 < Y.1) : x < y := by
      exact hx.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast hxy) hs).trans_le hy.1)
    have bounds (k : Fin 183) : 0 < u k ∧ u k < v k ∧ v k < 22 := by
      refine ⟨positive (leftInterval k) (u k) (hl k).2 (checked k).1.1,
        separated (leftInterval k) (rightInterval k) (u k) (v k)
          (hl k).2 (hu k).2 (checked k).1.2.2.1, ?_⟩
      apply (hu k).2.2.trans_lt
      apply (div_lt_iff₀ hs).mpr
      exact_mod_cast (checked k).1.2.2.2.2
    have decode_signs (l r d : Option ℤ) (h : signsOK l r d = true) :
        ∃ s : ℤ, l = some (-s) ∧ r = some s ∧ d = some s := by
      cases l with
      | none => simp [signsOK] at h
      | some sl =>
        cases r with
        | none => simp [signsOK] at h
        | some sr =>
          cases d with
          | none => simp [signsOK] at h
          | some sd =>
            simp only [signsOK, decide_eq_true_eq] at h
            exact ⟨sr, congrArg some h.1, rfl, congrArg some h.2⟩
    have bracket_signs (k : Fin 183) :
        H (u k) * H (v k) < 0 ∧
          ((∀ x ∈ Set.Icc (u k) (v k), 0 < deriv H x) ∨
            (∀ x ∈ Set.Icc (u k) (v k), deriv H x < 0)) := by
      obtain ⟨s, hL, hR, hD⟩ := decode_signs _ _ _ (checked k).2
      have eL := enc (leftInterval k) (hl k).1
      have eR := enc (rightInterval k) (hu k).1
      have sL := correct.strictSign_sound _ _ _ eL.1 (eL.2.2 _ (hl k).2).1 hL
      have sR := correct.strictSign_sound _ _ _ eR.1 (eR.2.2 _ (hu k).2).1 hR
      let W : ScaledInterval := ((leftInterval k).1, (rightInterval k).2)
      have hw : W.Ordered := le_trans (checked k).1.2.1
        (le_trans (le_of_lt (checked k).1.2.2.1) (checked k).1.2.2.2.1)
      have eW := enc W hw
      have wx (x : ℝ) (hx : x ∈ Set.Icc (u k) (v k)) : W.Encloses x :=
        ⟨(hl k).2.1.trans hx.1, hx.2.trans (hu k).2.2⟩
      have sx (x : ℝ) (hx : x ∈ Set.Icc (u k) (v k)) :=
        correct.strictSign_sound _ _ s eW.2.1 (eW.2.2 x (wx x hx)).2 hD
      rcases sR with ⟨hsign, hpos⟩ | ⟨hsign, hneg⟩
      · have hneg : H (u k) < 0 := by
          rcases sL with h | h
          · omega
          · exact h.2
        refine ⟨mul_neg_of_neg_of_pos hneg hpos, Or.inl ?_⟩
        intro x hx
        rcases sx x hx with h | h
        · exact h.2
        · omega
      · have hpos : 0 < H (u k) := by
          rcases sL with h | h
          · exact h.2
          · omega
        refine ⟨mul_neg_of_pos_of_neg hpos hneg, Or.inr ?_⟩
        intro x hx
        rcases sx x hx with h | h
        · omega
        · exact h.2
    have origin : deriv H 0 < 0 := by
      have ez := enc (0, 0) (le_refl 0)
      have hz : ScaledInterval.Encloses (0, 0) 0 := by
        simp [ScaledInterval.Encloses, ScaledInterval.toSet]
      have hsign : strictSign (witnessH (0, 0) true) = some (-1) := by
        simpa only [originOK, decide_eq_true_eq] using ho
      rcases correct.strictSign_sound _ _ _ ez.2.1 (ez.2.2 0 hz).2 hsign with h | h
      · norm_num at h
      · exact h.2
    refine ⟨positive aInterval a ha.2 hp'.1.1, positive gammaInterval gamma hg.2 hp'.1.2,
      ?_, ?_, ?_, ?_, ?_, origin, ?_, ne_of_lt origin⟩
    · simp [gamma, gammaRaw, dyadicValue]
    · intro i
      exact ⟨positive (coefficientInterval i) (alpha i) (hc i).2 (hp'.2 i).1,
        positive (exponentInterval i) (b i) (hb i).2 (hp'.2 i).2⟩
    · intro k
      exact ⟨(bounds k).1, (bounds k).2.1, (bounds k).2.2, (bracket_signs k).1⟩
    · intro k l hkl
      exact separated (rightInterval k) (leftInterval l) (v k) (u l)
        (hu k).2 (hl l).2 (horder k l hkl)
    · exact fun k ↦ (bracket_signs k).2
    · intro k x hx
      rcases (bracket_signs k).2 with h | h
      · exact ne_of_gt (h x hx)
      · exact ne_of_lt (h x hx)

end Hilbert16.Certificate
