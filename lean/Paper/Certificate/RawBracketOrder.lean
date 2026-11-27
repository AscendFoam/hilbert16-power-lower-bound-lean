import Paper.Certificate.WitnessData

/-!
# Integer order of the fixed raw root brackets

Source: the complete `roots` field of `literature/source/hilbert16_367_roots.json`,
starting at line 502; literal transcription in `Paper.Certificate.WitnessData`,
`bracketRaw`; the order test in `literature/source/verify_template.py`, lines 117–121
and 127. DAG node: `R02_RawBracketOrder`.

The statement concerns the existing 183 raw integer pairs. It includes both exponent
checks, all local strict bounds and all 182 adjacent comparisons, without hypotheses.
The corresponding positive dyadic scaling is handled by `R02_BracketOrderAcceptance`.
This is a stage-2 statement; its one named proof placeholder is to be closed in stage 3.
-/

namespace Hilbert16.Certificate

/-- The fixed raw brackets have common exponent `-82` and strictly ordered positive mantissas.

Source: `literature/source/hilbert16_367_roots.json`, all 183 entries of `roots`;
`lean/Paper/Certificate/WitnessData.lean`, lines 93–275;
`literature/source/verify_template.py`, lines 117–121 and 127.
The independent witness and its role are specified in `coord/PROOF_ROUTE.md`.
DAG node: `R02_RawBracketOrder`.

Write P = WitnessData.bracketRaw, l_k = (P k).1.1, eL_k = (P k).1.2,
r_k = (P k).2.1 and eR_k = (P k).2.2. These are local abbreviations in this
explanation; the theorem directly uses the existing data projections.

Proof, by elementary finite arithmetic:

1. Exhaust the original bounded index sets without changing their order.

Unfold only the existing definition P=WitnessData.bracketRaw and use its bounded lookup into the
complete 183-entry literal array. For k : Fin 183, k.val is exactly one of 0,...,182. This finite
exhaustion follows by repeatedly separating index zero from a successor; Fin 0 has no element
because its value would be a natural number less than zero. For j : Fin 182, j.val is one of
0,...,181, and j.castSucc and j.succ have values j.val and j.val+1 in Fin 183. Thus the adjacent
comparisons run from entries (0,1) through (181,182), with no last-to-first or out-of-range
lookup. The array entry for k has source line 93+k.val in the present WitnessData.lean.

2. At every entry both exponent components are -82 and the right mantissa is the left mantissa
plus one.

Inspect every literal at lines 93–275 in the index exhaustion of step 1. Both second components
are the signed integer literal -82. For the mantissas, decimal addition of 1 to the left numeral
gives the right numeral in the same row: the last non-9 digit increases by 1 and each trailing 9
becomes 0. This includes rows with carries, for example left 14421160138790560535821599 and right
14421160138790560535821600, and left 62929913072061079282226799 and right
62929913072061079282226800. The first row is (437006100361935730564502,437006100361935730564503),
and the last is (97600904878812683018771462,97600904878812683018771463). No row is omitted. The
decimal carry rule follows from 10*n+9+1=10*(n+1), iterated through trailing 9 digits, and
10*n+d+1=10*n+(d+1) for d<9. Consequently eL_k=eR_k=-82 and r_k=l_k+1 for every k. These are
literal consequences to be proved against P itself in Lean, not properties supplied by a caller.

3. Locate both mantissas of each row between consecutive multiples of 10^23.

Let T=10^23, solely as a local abbreviation. Strip the final 23 decimal digits from each mantissa
in each original row. The two remaining prefixes are equal in every row; call their common natural
value q_k. The complete ordered prefixes are recorded in the complete prefix list below. Every q_k
lies between 4 and 976, and each consecutive prefix is strictly larger, as direct comparison of
those one-, two-, or three-digit numerals shows. No sorting is performed. For completeness, a
23-digit suffix, allowing initial zero digits, represents an integer s with 0≤s<T: start from zero
and append each digit d∈{0,...,9}; the induction step 0≤s<10^n implies 0≤10*s+d<10^(n+1). Decimal
place value therefore gives l_k=q_k*T+sL and r_k=q_k*T+sR for suffixes sL,sR in [0,T). In
particular q_k*T≤l_k and r_k<(q_k+1)*T. The prefix list is an explanation of the finite source
inspection, not a replacement for the array or a new definition required by the theorem.

The common prefixes in original source order, from index 0 through index 182, are:

  4, 8, 13, 17, 21, 26, 30, 34, 39, 43, 48, 52, 56, 61, 65, 69, 74, 78, 83, 87, 91, 96, 100,
  104, 109, 113, 117, 122, 126, 131, 135, 139, 144, 148, 152, 157, 161, 166, 170, 174, 179, 183,
  187, 192, 196, 201, 205, 209, 214, 218, 222, 227, 231, 235, 240, 244, 249, 253, 257, 262, 266,
  270, 275, 279, 284, 288, 292, 297, 301, 305, 310, 314, 319, 323, 327, 332, 336, 340, 345, 349,
  353, 358, 362, 367, 371, 375, 380, 384, 388, 393, 397, 402, 406, 410, 415, 419, 423, 428, 432,
  437, 441, 445, 450, 454, 458, 463, 467, 471, 476, 480, 485, 489, 493, 498, 502, 506, 511, 515,
  520, 524, 528, 533, 537, 541, 546, 550, 554, 559, 563, 568, 572, 576, 581, 585, 589, 594, 598,
  603, 607, 611, 616, 620, 624, 629, 633, 638, 642, 646, 651, 655, 659, 664, 668, 672, 677, 681,
  686, 690, 694, 699, 703, 707, 712, 716, 721, 725, 729, 734, 738, 742, 747, 751, 755, 760, 764,
  768, 772, 776, 780, 784, 788, 907, 976.

4. Obtain positivity and strict width for every bracket.

The integer T=10^23 is positive, by induction from 10^0=1 and multiplication by 10>0. For each k,
step 3 gives q_k≥4, whence l_k≥q_k*T≥4*T>0. Step 2 gives r_k=l_k+1. Since 0<1, adding l_k to both
sides gives l_k<l_k+1=r_k. This proves both required strict lower comparisons for every original
index, including index zero.

5. Obtain the exact strict upper bound r_k<22*(2:ℤ)^82.

Step 3 gives r_k<(q_k+1)*T≤977*T<1000*T=10^26. All comparisons use T>0, q_k≤976 and 977<1000. The
natural-power recurrence and integer multiplication give 2^82=4835703278458516698824704 and
22*2^82=106385472126087367374143488. One exact evaluation route is repeated squaring through 2^1,
2^2, 2^4, 2^8, 2^16, 2^32, 2^64, followed by 2^82=2^64*2^16*2^2. The integer 10^26 is
100000000000000000000000000, strictly less than 106385472126087367374143488 by decimal comparison.
Transitivity proves the specified upper bound for all k. The power exponent 82 here is a natural
number; no signed-exponent coercion or dyadic decoder occurs.

6. Prove strict separation of every adjacent pair.

Fix j : Fin 182, write i=j.val and use the original rows i and i+1. The exhaustive prefix sequence
in step 3 gives q_i<q_(i+1); since these are integers, q_i+1≤q_(i+1). Multiplication by T>0 and
the two suffix bounds give r_i<(q_i+1)*T≤q_(i+1)*T≤l_(i+1). This proves r_(j.castSucc)<l_(j.succ).
The beginning of the prefix sequence is 4,8,13 and its end is 784,788,907,976, so both boundary
comparisons are included, as are all intermediate ones. In particular the large final gaps need no
approximation or assumption of a regular spacing pattern.

7. Assemble the two finite universal conjunctions with no hypotheses.

For arbitrary k : Fin 183, combine the two exponent equalities from step 2, the strict positivity
and width from step 4, and the upper bound from step 5. Universally quantify this conjunction.
Universally quantify step 6 over j : Fin 182 and conjoin it with the first result. Every
ingredient concerns only the existing complete bracketRaw table and elementary integer arithmetic.
Thus the result has exactly the original statement and no certificate-acceptance, root, sign,
interval-soundness or external-run premise.

Edge cases: the exponent equalities are conclusions, not assumptions. The first left
mantissa is strictly positive; every width and the upper bound are strict. The natural
power exponent is 82, distinct from the signed dyadic exponent -82. The adjacency domain
is Fin 182 and includes the final pair (181,182), without wrapping or default lookup.
Decimal carries are included in the finite inspection. The prefix list is explanatory
metadata only; a Lean proof must check the original bracketRaw literals. No root or
sign statement, numerical checker result, or successful-certificate hypothesis is used.
-/
theorem raw_bracket_order :
    (∀ k : Fin 183,
      (WitnessData.bracketRaw k).1.2 = -82 ∧
        (WitnessData.bracketRaw k).2.2 = -82 ∧
        0 < (WitnessData.bracketRaw k).1.1 ∧
        (WitnessData.bracketRaw k).1.1 < (WitnessData.bracketRaw k).2.1 ∧
        (WitnessData.bracketRaw k).2.1 < 22 * (2 : ℤ) ^ (82 : ℕ)) ∧
    (∀ j : Fin 182,
      (WitnessData.bracketRaw j.castSucc).2.1 < (WitnessData.bracketRaw j.succ).1.1) := by
  set_option maxRecDepth 4096 in
    decide

end Hilbert16.Certificate
