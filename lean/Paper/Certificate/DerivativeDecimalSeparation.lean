import Paper.Certificate.DerivativeEndpointCandidates
import Paper.Certificate.DerivativeCornerCandidates
import Paper.Certificate.DirectedDivision

/-!
# Decimal separation of the literal derivative candidates

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, sections
"本地数据计算及计数口径" and "证书的数学分解", steps 6–8. The exact operands are the two
existing literal tables `D_R02_DerivativeEndpointCandidates` and
`D_R02_DerivativeCornerCandidates`. DAG node: `R02_DerivativeDecimalSeparation`.

The auxiliary denominators `10^240` and `10^550` belong to this agent-written arithmetic
reduction. They do not replace the fixed scale or any operation in the original evaluator.
This module states an unconditional disjunction over all 183 original indices. Its proof
is postponed to stage 3; the complete place-value proof and source-text audit below document
that obligation without adding a new candidate table or a successful-check hypothesis.
-/

namespace Hilbert16.Certificate

/-- The literal selector quotients and directed corner quotients are strictly separated.

Source: `coord/changes/r02-derivative-margin-certificate-plan.md`, sections
"本地数据计算及计数口径" and "证书的数学分解", steps 6–8; the exact literal rows are in
`D_R02_DerivativeEndpointCandidates` and `D_R02_DerivativeCornerCandidates`.
DAG node: `R02_DerivativeDecimalSeparation`. The proof is an agent-written decimal argument;
reported bit lengths only motivated the denominators and are not a premise.

Here A=10^240, B=10^550, P=p/A, Q=q/A, LW=ellW/B, LN=ellN/B,
UW=-((-uW)/B), and UN=-((-uN)/B), all in the integers. Signed division means `Int.ediv`.
The lower expressions are floors; the upper expressions are ceilings by negating a floor.
All objects are from the original candidate functions, with no sign or order assumptions.

Proof in eight steps. The generic division facts in step 3 are the threshold fields of
`IntervalProgram.directedDivision_correct`, the already-proved node `R01_DirectedDivision`.

1. Identify the six original signed tokens and their exact decimal block decompositions.

Fix k : Fin 183. Its source fields are p_low,q_high,hull[0],hull[1],reflected[0],reflected[1],
respectively p,q,ellW,uW,ellN,uN. For p,q split each unsigned token before its last 240 digits; for
the other four before the last 550. Each heads record in decimal_separation_audit gives the original
sign, the exact leading substring H, and the original unsigned length. The remaining suffix is taken
directly from the original token, with its full fixed length including leading zeros. Every recorded
H begins with a digit in 1..9. The original 1830 endpoint-table tokens and 732 corner-table tokens
match their existing Lean arrays verbatim. Thus this proof concerns the existing functions, with no
alternative data definition.

2. Prove the block identity and all suffix bounds from decimal place values.

For a string of t decimal digits, allowing leading zeros, define its ordinary positional value by
repeated operations x↦10*x+e with 0≤e≤9. Induction gives 0≤value≤10^t−1: the empty value is 0;
appending e changes an upper bound 10^t−1 into at most 10*(10^t−1)+9=10^(t+1)−1. Appending t digits
to a head of value h gives h*10^t+r by the same induction, with 0≤r<10^t. A nonzero initial head
digit gives h≥1, preserved by appending digits. Therefore each positive source token is h*d+r and
each negative source token is -(h*d+r), for d=A or B as appropriate, h≥1 and 0≤r<d. These are exact
identities about their displayed numeral spellings, not decimal approximations.

3. Convert each block decomposition into sufficient bounds for the signed quotients.

For d>0 and n=h*d+r with 0≤r<d, the lower threshold at h gives h≤n/d. If h+1≤n/d, the same threshold
would give (h+1)*d≤n=h*d+r<(h+1)*d, a contradiction; integer discreteness therefore gives n/d=h. The
upper threshold at h+1 gives ceilDiv n d≤h+1. For n=-(h*d+r), we have -(h+1)*d≤n, so the lower
threshold gives -(h+1)≤n/d. Also ceilDiv n d=-((-n)/d)=-h by the positive quotient identity. These
claims cover r=0 as well as r>0, without assuming truncation toward zero. In particular the positive
p,q records give P=h_p and Q=h_q. At corners, a positive lower quotient equals its head, a negative
lower quotient is at least -(head+1), a positive upper quotient is at most head+1, and a negative
upper quotient equals -head. The upper quotients are exactly the stated negated floor expressions.

4. Establish the first-difference and separated-magnitude rules for the recorded head strings.

For equal-length unsigned head strings with common prefix of value C, first different digits a,b and
t trailing digits of values u,v, the values are X=C*10^(t+1)+a*10^t+u and Y=C*10^(t+1)+b*10^t+v.
Step 2 gives 0≤u,v≤10^t−1. If a>b, then X−Y=(a−b)*10^t+u−v≥1, so X>Y; reverse the roles when a<b.
Moreover X−Y≥2 if either u≥1 or v≤10^t−2. A nonzero digit anywhere in the X suffix proves u≥1. A
digit other than 9 anywhere in the Y suffix proves v≤10^t−2: the all-9 suffix has value 10^t−1, and
lowering any digit lowers the value by at least its positive place value. Thus either suffix witness
recorded in a mixed margin proves X≥Y+2. This stronger rule is not used when no witness exists.

5. Read every selector and selected sign case from the complete finite audit.

All 183 audit rows contain positive p,q signs, equal-length distinct p/q heads, and their exact
common prefix, first differing digits and remaining length. The alternative label lower records
q_head<p_head, while upper records p_head<q_head; the single-digit comparison is shown at each row
rather than inferred from parity. There are 92 lower alternatives and 91 upper alternatives. Among
lower alternatives, one has two positive lower tokens and 91 have opposite lower-token signs. Among
upper alternatives, 22 have two negative upper tokens and 69 have opposite upper-token signs. Each
mixed row compares the head of the positive lower token against the negative lower token (lower
alternative), or the head of the negative upper token against the positive upper token (upper
alternative). The recorded larger head has a strictly larger first differing digit, and at least one
recorded nonzero/non-9 suffix witness. Hence step 4 proves the required head gap ≥2 in every mixed
row. All six head strings, their signs, both tail lengths and every witness character are checked
against the original source text. The complete records below are the finite proof detail, not a
trusted Boolean premise.

6. Prove the positive disjunct at every lower-alternative row.

Steps 3–5 give Q=h_q<h_p=P. If the two lower tokens are positive, step 3 gives LW=h_W≥1 and
LN=h_N≥1, so 1≤LW+LN. If they have opposite signs, let h_pos be the positive token head and h_neg
the negative token head. Step 5 gives h_pos≥h_neg+2. The positive lower quotient equals h_pos and
the negative lower quotient is at least -(h_neg+1), by step 3. Adding gives LW+LN≥h_pos−h_neg−1≥1,
regardless of which side is positive. Thus (Q<P ∧ 1≤LW+LN) holds at that original index.

7. Prove the negative disjunct at every upper-alternative row.

Steps 3–5 give P=h_p<h_q=Q. If the two upper tokens are negative, their upper quotients equal -h_W
and -h_N with h_W,h_N≥1, so UW+UN≤-2≤-1. If the signs are opposite, let h_neg be the negative token
head and h_pos the positive token head. Step 5 gives h_neg≥h_pos+2. Step 3 gives the negative upper
quotient -h_neg and the positive upper quotient at most h_pos+1. Hence UW+UN≤-h_neg+h_pos+1≤-1. The
sum is unchanged if the field order is reversed. Thus (P<Q ∧ UW+UN≤-1) holds at that index.

8. Assemble the unchanged unconditional finite disjunction.

For arbitrary k, its index lies in 0..182. The complete audit contains that index exactly once, and
step 5 puts it in exactly one of the two strict selector alternatives. Use Or.inl with step 6 or
Or.inr with step 7. This proves the displayed disjunction over the original six quotient expressions
and then its universal quantification. The unselected corner quotients need not be evaluated to
introduce a disjunct; their local definitions remain unchanged in the statement. No branch bit,
equality-to-program premise, extra candidate function, parent theorem or machine-success hypothesis
is used. The natural-language proof is complete; later Lean tasks must certify the source-literal
arithmetic and finite coverage in the kernel.

Edge cases and proof boundaries.

All divisions are signed Euclidean floor divisions with positive denominator. For n=-1 and d=10,
n/d=-1 and -((-n)/d)=0. Removing trailing digits and keeping the sign would give the wrong lower
bound.

For n=-d both floor and ceiling are -1; for n=0 both are 0. The remainder-zero branch in any
quotient certificate must be retained.

The disjunction proves P≠Q for these particular literals; no such fact holds for arbitrary p,q. If
p=q, or distinct p,q fall in the same A-block, this sufficient child can fail even though the parent
could hold. This must be proved from the fixed data, never added as an assumption.

A coarse lower sum equal to 1 and a coarse upper sum equal to -1 suffice. Both signed summands must
be included; neither need separately have the selected sign.

Use floor on both lower extrema, but ceiling on both upper extrema. A negative floor sum is not an
upper bound on the original sum.

All 183 indices, including 0 and 182, are required. There is no claimed alternating branch pattern.

A strict head order is insufficient for mixed signs: h_pos=h_neg+1 together with a nonzero negative
tail can make the lower quotient sum 0. The recorded suffix witnesses guarantee the stronger head
gap ≥2.

A larger head suffix consisting entirely of zeros and a smaller suffix entirely of nines can give
adjacent magnitudes despite an early first differing digit. Every actual mixed record explicitly
excludes that obstruction by at least one nonzero/non-9 suffix witness.

When h_pos=h_neg+2, the worst allowed lower sum is exactly 1; when h_neg=h_pos+2, the worst allowed
upper sum is exactly -1. The weak thresholds retain these cases.

All recorded head comparisons have equal text lengths. No lexical order of unequal-length strings is
used. Omitted tails retain leading zeros and their full 240/550-digit lengths.

All original prefix heads in this fixed data are positive; this is proved from their nonzero first
characters rather than assumed for arbitrary integers.

Complete source-text audit. These records are proof documentation, not Lean data definitions.

purpose: Complete source-text evidence for the natural-language decimal proof. Not a replacement
data definition, arithmetic oracle, external success hypothesis or Lean proof.

source: The unchanged literal_rows of D_R02_DerivativeEndpointCandidates and
D_R02_DerivativeCornerCandidates, checked token-for-token against their existing Lean arrays.

head_encoding: Each heads entry is [original sign, unsigned prefix token, full unsigned token
length]. For p,q remove exactly the last 240 decimal characters; for ellW,uW,ellN,uN remove exactly
the last 550. Each omitted tail has that exact length, including leading zeros. All prefix tokens
begin in 1..9.

selector_encoding: selector_difference is [common prefix of p_head and q_head, first p_head digit,
first q_head digit, remaining digit count in each head]. Equal head lengths and distinct digits are
checked for every row. Both original selector tokens are positive. alternative=lower means the q
digit is smaller; alternative=upper means the p digit is smaller. The labels only summarize the
individual digit records.

margin_encoding: two_positive uses the lower head pair; two_negative uses the upper head pair. In a
mixed record, first_difference compares unsigned larger_magnitude to smaller_magnitude, with equal
lengths. Its larger digit is strictly larger. Each suffix witness [offset,digit] is relative to the
suffix after that digit: larger_suffix_nonzero witnesses a digit not 0, smaller_suffix_non9 a digit
not 9. At least one witness exists, proving a head-magnitude gap of at least 2 by place values. The
sign and selected field names are stored for every row.

selector_digit_pairs: ["01", "02", "03", "04", "05", "10", "12", "13", "14", "15", "16", "20", "21",
"23", "24", "25", "27", "28", "30", "32", "34", "36", "37", "40", "41", "42", "43", "45", "46",
"48", "49", "50", "51", "52", "53", "54", "56", "57", "58", "61", "62", "63", "64", "65", "67",
"68", "69", "72", "73", "74", "75", "76", "78", "79", "82", "83", "84", "86", "87", "89", "93",
"95", "96", "97", "98"]

mixed_gap_digit_pairs: ["10", "20", "30", "31", "32", "41", "42", "43", "52", "53", "54", "63",
"64", "73", "74", "75", "83", "85", "86", "87", "95", "96", "97", "98"]

coverage: Exactly one record for each index 0..182; all six head fields in every record. Both
omitted-suffix lengths and all recorded character positions are verified from original tokens,
without parsing the operands as integers.

case_counts: [{"alternative": "lower", "case": "mixed", "rows": 91}, {"alternative": "lower",
"case": "two_positive", "rows": 1}, {"alternative": "upper", "case": "mixed", "rows": 69},
{"alternative": "upper", "case": "two_negative", "rows": 22}]

```json
[
  {
    "index": 0,
    "heads": {
      "p": [
        "+",
        "9621673749752504912525605355414715662950162490064",
        289
      ],
      "q": [
        "+",
        "9621673749752504912525605355414715661035002800420",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547133504565",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547133617695",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430155159339",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430155033513",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491252560535541471566",
      "2",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 1,
    "heads": {
      "p": [
        "+",
        "10193375881949408230219728515685803364583902075396",
        290
      ],
      "q": [
        "+",
        "10193375881949408230219728515685803365154887516221",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087235734443",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087235831018",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477603839593",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603722696",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823021972851568580336",
      "4",
      "5",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 2,
    "heads": {
      "p": [
        "+",
        "10764266982794525054602663846651646040963433799138",
        290
      ],
      "q": [
        "+",
        "10764266982794525054602663846651646040317642180446",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279756325420",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279756391601",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615997027098",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615996938177",
        578
      ]
    },
    "selector_difference": [
      "10764266982794525054602663846651646040",
      "9",
      "3",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 3,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309165918726284036641",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309165921224978760078",
        290
      ],
      "ellW": [
        "-",
        "11822888430525195",
        567
      ],
      "uW": [
        "-",
        "11822888430472265",
        567
      ],
      "ellN": [
        "-",
        "11822888571860053",
        567
      ],
      "uN": [
        "-",
        "11822888571807123",
        567
      ]
    },
    "selector_difference": [
      "110005002244733596532784686923091659",
      "1",
      "2",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 4,
    "heads": {
      "p": [
        "+",
        "10764266982794525054591507009328218065388645293355",
        290
      ],
      "q": [
        "+",
        "10764266982794525054591507009328218060876591361943",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616091645905",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616091556984",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279850944227",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279851010407",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505459150700932821806",
      "5",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 5,
    "heads": {
      "p": [
        "+",
        "10193375881949408230232935488056138777820481436231",
        290
      ],
      "q": [
        "+",
        "10193375881949408230232935488056138782050330836323",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603615363",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603498467",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235510213",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235606788",
        578
      ]
    },
    "selector_difference": [
      "101933758819494082302329354880561387",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 6,
    "heads": {
      "p": [
        "+",
        "9621673749752504912518920392167773659603522730767",
        289
      ],
      "q": [
        "+",
        "9621673749752504912518920392167773658105742727355",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750430098629803",
        578
      ],
      "uW": [
        "-",
        "4845469213433750430098503977",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395547076975029",
        578
      ],
      "uN": [
        "+",
        "4845469213457395547077088159",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491251892039216777365",
      "9",
      "8",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 7,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133908452735741577140",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133908453672219185757",
        289
      ],
      "ellW": [
        "-",
        "11822501912798478",
        567
      ],
      "uW": [
        "-",
        "11822501912683931",
        567
      ],
      "ellN": [
        "-",
        "11822501824668075",
        567
      ],
      "uN": [
        "-",
        "11822501824553528",
        567
      ]
    },
    "selector_difference": [
      "938462947672659731664087469113390845",
      "2",
      "3",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 8,
    "heads": {
      "p": [
        "+",
        "9621673749752504912526454218410885654386325145975",
        289
      ],
      "q": [
        "+",
        "9621673749752504912526454218410885650806968025636",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547140683844",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547140796974",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430162338618",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430162212792",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491252645421841088565",
      "4",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 9,
    "heads": {
      "p": [
        "+",
        "10193375881949408230221692518598745780858558594160",
        290
      ],
      "q": [
        "+",
        "10193375881949408230221692518598745781342820635232",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087235701101",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087235797677",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477603806251",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603689355",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823022169251859874578",
      "0",
      "1",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 10,
    "heads": {
      "p": [
        "+",
        "10764266982794525054599844873429889678968888064595",
        290
      ],
      "q": [
        "+",
        "10764266982794525054599844873429889678381305123992",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279780234741",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279780300921",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748616020936418",
        578
      ],
      "uN": [
        "-",
        "4831753487877748616020847497",
        578
      ]
    },
    "selector_difference": [
      "10764266982794525054599844873429889678",
      "9",
      "3",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 11,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309158069491266575319",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309158070422448203178",
        290
      ],
      "ellW": [
        "-",
        "11822888471562668",
        567
      ],
      "uW": [
        "-",
        "11822888471509738",
        567
      ],
      "ellN": [
        "-",
        "11822888530822580",
        567
      ],
      "uN": [
        "-",
        "11822888530769650",
        567
      ]
    },
    "selector_difference": [
      "110005002244733596532784686923091580",
      "6",
      "7",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 12,
    "heads": {
      "p": [
        "+",
        "10764266982794525054594825301729440424658690291434",
        290
      ],
      "q": [
        "+",
        "10764266982794525054594825301729440424104437778960",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616063501574",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616063412652",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279822799896",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279822866076",
        578
      ]
    },
    "selector_difference": [
      "10764266982794525054594825301729440424",
      "6",
      "1",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 13,
    "heads": {
      "p": [
        "+",
        "10193375881949408230229199989177869806010045481355",
        290
      ],
      "q": [
        "+",
        "10193375881949408230229199989177869809093171194938",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603678778",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603561881",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235573628",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235670203",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823022919998917786980",
      "6",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 14,
    "heads": {
      "p": [
        "+",
        "9621673749752504912520482673478861678480840771040",
        289
      ],
      "q": [
        "+",
        "9621673749752504912520482673478861673654169127381",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750430111842833",
        578
      ],
      "uW": [
        "-",
        "4845469213433750430111717008",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395547090188059",
        578
      ],
      "uN": [
        "+",
        "4845469213457395547090301190",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491252048267347886167",
      "8",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 15,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133911931251465274437",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133911931835944044091",
        289
      ],
      "ellW": [
        "-",
        "11822501909525848",
        567
      ],
      "uW": [
        "-",
        "11822501909411301",
        567
      ],
      "ellN": [
        "-",
        "11822501827940705",
        567
      ],
      "uN": [
        "-",
        "11822501827826158",
        567
      ]
    },
    "selector_difference": [
      "9384629476726597316640874691133911931",
      "2",
      "8",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 16,
    "heads": {
      "p": [
        "+",
        "9621673749752504912527456284179684839818462806330",
        289
      ],
      "q": [
        "+",
        "9621673749752504912527456284179684835210209069371",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547149158838",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547149271968",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430170813612",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430170687786",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491252745628417968483",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 17,
    "heads": {
      "p": [
        "+",
        "10193375881949408230218800880111695979652941482313",
        290
      ],
      "q": [
        "+",
        "10193375881949408230218800880111695980599856169127",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087235750191",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087235846766",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477603855341",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603738444",
        578
      ]
    },
    "selector_difference": [
      "101933758819494082302188008801116959",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 18,
    "heads": {
      "p": [
        "+",
        "10764266982794525054602567625393150427158559791403",
        290
      ],
      "q": [
        "+",
        "10764266982794525054602567625393150426953641471264",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279757141528",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279757207708",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615997843205",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615997754284",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505460256762539315042",
      "7",
      "6",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 19,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309172651325078787316",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309172651685217130639",
        290
      ],
      "ellW": [
        "-",
        "11822888435056001",
        567
      ],
      "uW": [
        "-",
        "11822888435003071",
        567
      ],
      "ellN": [
        "-",
        "11822888567329247",
        567
      ],
      "uN": [
        "-",
        "11822888567276318",
        567
      ]
    },
    "selector_difference": [
      "11000500224473359653278468692309172651",
      "3",
      "6",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 20,
    "heads": {
      "p": [
        "+",
        "10764266982794525054591652444797434982941197831923",
        290
      ],
      "q": [
        "+",
        "10764266982794525054591652444797434978030381198392",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616090412384",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616090323462",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279849710706",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279849776886",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250545916524447974349",
      "8",
      "7",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 21,
    "heads": {
      "p": [
        "+",
        "10193375881949408230233893616593594299055265043004",
        290
      ],
      "q": [
        "+",
        "10193375881949408230233893616593594302070787006182",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603599098",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603482201",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235493948",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235590523",
        578
      ]
    },
    "selector_difference": [
      "10193375881949408230233893616593594",
      "2",
      "3",
      14
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 22,
    "heads": {
      "p": [
        "+",
        "9621673749752504912516801101499104002825686096377",
        289
      ],
      "q": [
        "+",
        "9621673749752504912516801101499104002437949651701",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750430080705853",
        578
      ],
      "uW": [
        "-",
        "4845469213433750430080580027",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395547059051079",
        578
      ],
      "uN": [
        "+",
        "4845469213457395547059164209",
        578
      ]
    },
    "selector_difference": [
      "9621673749752504912516801101499104002",
      "8",
      "4",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 23,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133914909490282673025",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133914909629913071930",
        289
      ],
      "ellW": [
        "-",
        "11822501961545383",
        567
      ],
      "uW": [
        "-",
        "11822501961430835",
        567
      ],
      "ellN": [
        "-",
        "11822501775921171",
        567
      ],
      "uN": [
        "-",
        "11822501775806623",
        567
      ]
    },
    "selector_difference": [
      "9384629476726597316640874691133914909",
      "4",
      "6",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 24,
    "heads": {
      "p": [
        "+",
        "9621673749752504912532689419809624563834448817859",
        289
      ],
      "q": [
        "+",
        "9621673749752504912532689419809624560586158304721",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547193418204",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547193531335",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430215072979",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430214947153",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491253268941980962456",
      "3",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 25,
    "heads": {
      "p": [
        "+",
        "10193375881949408230210082181535441999328465522741",
        290
      ],
      "q": [
        "+",
        "10193375881949408230210082181535441999492083273049",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087235898201",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087235994777",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604003352",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603886455",
        578
      ]
    },
    "selector_difference": [
      "10193375881949408230210082181535441999",
      "3",
      "4",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 26,
    "heads": {
      "p": [
        "+",
        "10764266982794525054609458205825770786450781472585",
        290
      ],
      "q": [
        "+",
        "10764266982794525054609458205825770783666780740029",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279698698584",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279698764764",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615939400261",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615939311340",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505460945820582577078",
      "6",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 27,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309163140770340803830",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309163141487997677276",
        290
      ],
      "ellW": [
        "-",
        "11822888349050200",
        567
      ],
      "uW": [
        "-",
        "11822888348997271",
        567
      ],
      "ellN": [
        "-",
        "11822888653335048",
        567
      ],
      "uN": [
        "-",
        "11822888653282118",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230916314",
      "0",
      "1",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 28,
    "heads": {
      "p": [
        "+",
        "10764266982794525054584751611404232732234455176932",
        290
      ],
      "q": [
        "+",
        "10764266982794525054584751611404232730442465026362",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616148942289",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616148853368",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279908240611",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279908306792",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505458475161140423273",
      "2",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 29,
    "heads": {
      "p": [
        "+",
        "10193375881949408230242474370811879844480505958975",
        290
      ],
      "q": [
        "+",
        "10193375881949408230242474370811879848958363016811",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603453429",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603336532",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235348278",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235444854",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823024247437081187984",
      "4",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 30,
    "heads": {
      "p": [
        "+",
        "9621673749752504912511946345871320305238890722220",
        289
      ],
      "q": [
        "+",
        "9621673749752504912511946345871320302301927616089",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750430039646644",
        578
      ],
      "uW": [
        "-",
        "4845469213433750430039520818",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395547017991870",
        578
      ],
      "uN": [
        "+",
        "4845469213457395547018105000",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491251194634587132030",
      "5",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 31,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133911579414432235893",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133911583913126365904",
        289
      ],
      "ellW": [
        "-",
        "11822502003866915",
        567
      ],
      "uW": [
        "-",
        "11822502003752368",
        567
      ],
      "ellN": [
        "-",
        "11822501733599638",
        567
      ],
      "uN": [
        "-",
        "11822501733485091",
        567
      ]
    },
    "selector_difference": [
      "93846294767265973166408746911339115",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 32,
    "heads": {
      "p": [
        "+",
        "9621673749752504912535055915640565257589682250109",
        289
      ],
      "q": [
        "+",
        "9621673749752504912535055915640565254105191064914",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547213432898",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547213546028",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430235087672",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430234961846",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491253505591564056525",
      "7",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 33,
    "heads": {
      "p": [
        "+",
        "10193375881949408230207965935544676648138094824583",
        290
      ],
      "q": [
        "+",
        "10193375881949408230207965935544676649175857035980",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087235934127",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087236030703",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604039277",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603922381",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823020796593554467664",
      "8",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 34,
    "heads": {
      "p": [
        "+",
        "10764266982794525054610400018539005621804405507860",
        290
      ],
      "q": [
        "+",
        "10764266982794525054610400018539005617434562192083",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279690710533",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279690776713",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615931412210",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615931323289",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250546104000185390056",
      "2",
      "1",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 35,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309168074679733653970",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309168079012940203299",
        290
      ],
      "ellW": [
        "-",
        "11822888341239038",
        567
      ],
      "uW": [
        "-",
        "11822888341186108",
        567
      ],
      "ellN": [
        "-",
        "11822888661146210",
        567
      ],
      "uN": [
        "-",
        "11822888661093280",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230916807",
      "4",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 36,
    "heads": {
      "p": [
        "+",
        "10764266982794525054584155323462023537632440479535",
        290
      ],
      "q": [
        "+",
        "10764266982794525054584155323462023534497048386142",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616153999747",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616153910826",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279913298070",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279913364250",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505458415532346202353",
      "7",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 37,
    "heads": {
      "p": [
        "+",
        "10193375881949408230243574184691406492570162666164",
        290
      ],
      "q": [
        "+",
        "10193375881949408230243574184691406493778230301532",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603434758",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603317861",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235329608",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235426183",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823024357418469140649",
      "2",
      "3",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 38,
    "heads": {
      "p": [
        "+",
        "9621673749752504912510740695210065879369970124013",
        289
      ],
      "q": [
        "+",
        "9621673749752504912510740695210065878648767763693",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750430029449826",
        578
      ],
      "uW": [
        "-",
        "4845469213433750430029324000",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395547007795051",
        578
      ],
      "uN": [
        "+",
        "4845469213457395547007908182",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491251074069521006587",
      "9",
      "8",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 39,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133917266952268292708",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133917268232922291752",
        289
      ],
      "ellW": [
        "-",
        "11822502025892884",
        567
      ],
      "uW": [
        "-",
        "11822502025778337",
        567
      ],
      "ellN": [
        "-",
        "11822501711573669",
        567
      ],
      "uN": [
        "-",
        "11822501711459122",
        567
      ]
    },
    "selector_difference": [
      "938462947672659731664087469113391726",
      "6",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 40,
    "heads": {
      "p": [
        "+",
        "9621673749752504912537604404026900737608176962179",
        289
      ],
      "q": [
        "+",
        "9621673749752504912537604404026900735004954223745",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547234986798",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547235099928",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430256641572",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430256515746",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491253760440402690073",
      "7",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 41,
    "heads": {
      "p": [
        "+",
        "10193375881949408230203484306826457896842651344054",
        290
      ],
      "q": [
        "+",
        "10193375881949408230203484306826457900565836611116",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087236010209",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087236106784",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604115359",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477603998462",
        578
      ]
    },
    "selector_difference": [
      "10193375881949408230203484306826457",
      "8",
      "9",
      14
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 42,
    "heads": {
      "p": [
        "+",
        "10764266982794525054613964538564586567019920143807",
        290
      ],
      "q": [
        "+",
        "10764266982794525054613964538564586562823231388406",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279660477804",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279660543985",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615901179482",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615901090561",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505461396453856458656",
      "7",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 43,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309173984134409319123",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309173985543092247176",
        290
      ],
      "ellW": [
        "-",
        "11822888297012322",
        567
      ],
      "uW": [
        "-",
        "11822888296959392",
        567
      ],
      "ellN": [
        "-",
        "11822888705372926",
        567
      ],
      "uN": [
        "-",
        "11822888705319996",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230917398",
      "4",
      "5",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 44,
    "heads": {
      "p": [
        "+",
        "10764266982794525054580534412153350372313981579401",
        290
      ],
      "q": [
        "+",
        "10764266982794525054580534412153350371596095247160",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616184710762",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616184621841",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279944009084",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279944075265",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505458053441215335037",
      "2",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 45,
    "heads": {
      "p": [
        "+",
        "10193375881949408230248530632410174660424315432610",
        290
      ],
      "q": [
        "+",
        "10193375881949408230248530632410174661241287311464",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603350616",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603233719",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235245466",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235342041",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823024853063241017466",
      "0",
      "1",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 46,
    "heads": {
      "p": [
        "+",
        "9621673749752504912507230833720415594407734980403",
        289
      ],
      "q": [
        "+",
        "9621673749752504912507230833720415594061383599672",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750429999765090",
        578
      ],
      "uW": [
        "-",
        "4845469213433750429999639264",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395546978110316",
        578
      ],
      "uN": [
        "+",
        "4845469213457395546978223447",
        578
      ]
    },
    "selector_difference": [
      "9621673749752504912507230833720415594",
      "4",
      "0",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 47,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133918136240884565769",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133918137614615574359",
        289
      ],
      "ellW": [
        "-",
        "11822502070789871",
        567
      ],
      "uW": [
        "-",
        "11822502070675324",
        567
      ],
      "ellN": [
        "-",
        "11822501666676682",
        567
      ],
      "uN": [
        "-",
        "11822501666562135",
        567
      ]
    },
    "selector_difference": [
      "938462947672659731664087469113391813",
      "6",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 48,
    "heads": {
      "p": [
        "+",
        "9621673749752504912541823728020609445892820584988",
        289
      ],
      "q": [
        "+",
        "9621673749752504912541823728020609444777586128090",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547270671829",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547270784959",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430292326603",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430292200777",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491254182372802060944",
      "5",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 49,
    "heads": {
      "p": [
        "+",
        "10193375881949408230196688116986335732514896401864",
        290
      ],
      "q": [
        "+",
        "10193375881949408230196688116986335732796924134248",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087236125583",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087236222158",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604230733",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477604113836",
        578
      ]
    },
    "selector_difference": [
      "10193375881949408230196688116986335732",
      "5",
      "7",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 50,
    "heads": {
      "p": [
        "+",
        "10764266982794525054619279238958481327052178717813",
        290
      ],
      "q": [
        "+",
        "10764266982794525054619279238958481325690034822367",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279615400798",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279615466978",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615856102475",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615856013554",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505461927923895848132",
      "7",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 51,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309170225873541409748",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309170227976204948192",
        290
      ],
      "ellW": [
        "-",
        "11822888230263685",
        567
      ],
      "uW": [
        "-",
        "11822888230210755",
        567
      ],
      "ellN": [
        "-",
        "11822888772121563",
        567
      ],
      "uN": [
        "-",
        "11822888772068633",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230917022",
      "5",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 52,
    "heads": {
      "p": [
        "+",
        "10764266982794525054575043360837743142496963425618",
        290
      ],
      "q": [
        "+",
        "10764266982794525054575043360837743138090987229065",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616231283501",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616231194580",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394279990581824",
        578
      ],
      "uN": [
        "+",
        "4831753487901394279990648004",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250545750433608377431",
      "4",
      "3",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 53,
    "heads": {
      "p": [
        "+",
        "10193375881949408230255759531920508422532504085456",
        290
      ],
      "q": [
        "+",
        "10193375881949408230255759531920508425707854089782",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603227896",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603111000",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235122746",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235219321",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823025575953192050842",
      "2",
      "5",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 54,
    "heads": {
      "p": [
        "+",
        "9621673749752504912502637242550652365716324116756",
        289
      ],
      "q": [
        "+",
        "9621673749752504912502637242550652362371843587395",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750429960914686",
        578
      ],
      "uW": [
        "-",
        "4845469213433750429960788860",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395546939259912",
        578
      ],
      "uN": [
        "+",
        "4845469213457395546939373042",
        578
      ]
    },
    "selector_difference": [
      "962167374975250491250263724255065236",
      "5",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 55,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133919809165080368745",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133919809405025268739",
        289
      ],
      "ellW": [
        "-",
        "11822502120086079",
        567
      ],
      "uW": [
        "-",
        "11822502119971531",
        567
      ],
      "ellN": [
        "-",
        "11822501617380475",
        567
      ],
      "uN": [
        "-",
        "11822501617265927",
        567
      ]
    },
    "selector_difference": [
      "9384629476726597316640874691133919809",
      "1",
      "4",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 56,
    "heads": {
      "p": [
        "+",
        "9621673749752504912545615318098833840357969944739",
        289
      ],
      "q": [
        "+",
        "9621673749752504912545615318098833835502216521291",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547302739290",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547302852420",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430324394064",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430324268238",
        578
      ]
    },
    "selector_difference": [
      "96216737497525049125456153180988338",
      "4",
      "3",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 57,
    "heads": {
      "p": [
        "+",
        "10193375881949408230191580656496764146177866378599",
        290
      ],
      "q": [
        "+",
        "10193375881949408230191580656496764149682533400763",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087236212288",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087236308863",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604317438",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477604200542",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823019158065649676414",
      "6",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 58,
    "heads": {
      "p": [
        "+",
        "10764266982794525054622773013556170263228445321870",
        290
      ],
      "q": [
        "+",
        "10764266982794525054622773013556170259409237664395",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279585768102",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279585834282",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615826469780",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615826380859",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250546227730135561702",
      "6",
      "5",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 59,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309178348740333781481",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309178352959792522757",
        290
      ],
      "ellW": [
        "-",
        "11822888190025865",
        567
      ],
      "uW": [
        "-",
        "11822888189972936",
        567
      ],
      "ellN": [
        "-",
        "11822888812359383",
        567
      ],
      "uN": [
        "-",
        "11822888812306453",
        567
      ]
    },
    "selector_difference": [
      "110005002244733596532784686923091783",
      "4",
      "5",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 60,
    "heads": {
      "p": [
        "+",
        "10764266982794525054571822314991079443287529547635",
        290
      ],
      "q": [
        "+",
        "10764266982794525054571822314991079439965924535559",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616258603029",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616258514108",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394280017901351",
        578
      ],
      "uN": [
        "+",
        "4831753487901394280017967532",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250545718223149910794",
      "4",
      "3",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 61,
    "heads": {
      "p": [
        "+",
        "10193375881949408230260249872913978788531123192534",
        290
      ],
      "q": [
        "+",
        "10193375881949408230260249872913978788620517779537",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477603151667",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477603034770",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087235046517",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087235143092",
        578
      ]
    },
    "selector_difference": [
      "10193375881949408230260249872913978788",
      "5",
      "6",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 62,
    "heads": {
      "p": [
        "+",
        "9621673749752504912499294978725005920170772591906",
        289
      ],
      "q": [
        "+",
        "9621673749752504912499294978725005917752692116863",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750429932647412",
        578
      ],
      "uW": [
        "-",
        "4845469213433750429932521586",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395546910992638",
        578
      ],
      "uN": [
        "+",
        "4845469213457395546911105768",
        578
      ]
    },
    "selector_difference": [
      "96216737497525049124992949787250059",
      "2",
      "1",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 63,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133922478884938160981",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133922482799234996268",
        289
      ],
      "ellW": [
        "-",
        "11822502165475975",
        567
      ],
      "uW": [
        "-",
        "11822502165361428",
        567
      ],
      "ellN": [
        "-",
        "11822501571990578",
        567
      ],
      "uN": [
        "-",
        "11822501571876031",
        567
      ]
    },
    "selector_difference": [
      "93846294767265973166408746911339224",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 64,
    "heads": {
      "p": [
        "+",
        "9621673749752504912550087580898338280140964592223",
        289
      ],
      "q": [
        "+",
        "9621673749752504912550087580898338276361406144000",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547340563557",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547340676687",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430362218331",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430362092505",
        578
      ]
    },
    "selector_difference": [
      "96216737497525049125500875808983382",
      "8",
      "7",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 65,
    "heads": {
      "p": [
        "+",
        "10193375881949408230184164443068783181099629081280",
        290
      ],
      "q": [
        "+",
        "10193375881949408230184164443068783183987143557623",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087236338188",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087236434763",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477604443338",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477604326441",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823018416444306878318",
      "1",
      "3",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 66,
    "heads": {
      "p": [
        "+",
        "10764266982794525054628709043360261715008116228580",
        290
      ],
      "q": [
        "+",
        "10764266982794525054628709043360261710757760993370",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394279535421247",
        578
      ],
      "uW": [
        "+",
        "4831753487901394279535487427",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748615776122924",
        578
      ],
      "uN": [
        "-",
        "4831753487877748615776034003",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505462870904336026171",
      "5",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 67,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692309174688020750319471",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692309174689834913377859",
        290
      ],
      "ellW": [
        "-",
        "11822888112390610",
        567
      ],
      "uW": [
        "-",
        "11822888112337680",
        567
      ],
      "ellN": [
        "-",
        "11822888889994638",
        567
      ],
      "uN": [
        "-",
        "11822888889941708",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230917468",
      "8",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 68,
    "heads": {
      "p": [
        "+",
        "10764266982794525054564720523570820694946063925454",
        290
      ],
      "q": [
        "+",
        "10764266982794525054564720523570820692204117301962",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748616318837374",
        578
      ],
      "uW": [
        "-",
        "4831753487877748616318748453",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394280078135696",
        578
      ],
      "uN": [
        "+",
        "4831753487901394280078201877",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505456472052357082069",
      "4",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 69,
    "heads": {
      "p": [
        "+",
        "10193375881949408230272517371604338744799354331321",
        290
      ],
      "q": [
        "+",
        "10193375881949408230272517371604338746644240836588",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477602943411",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477602826514",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087234838261",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087234934836",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940823027251737160433874",
      "4",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 70,
    "heads": {
      "p": [
        "+",
        "9621673749752504912485681959894949360460606913594",
        289
      ],
      "q": [
        "+",
        "9621673749752504912485681959894949357849240682140",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750429817514988",
        578
      ],
      "uW": [
        "-",
        "4845469213433750429817389163",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395546795860214",
        578
      ],
      "uN": [
        "+",
        "4845469213457395546795973345",
        578
      ]
    },
    "selector_difference": [
      "96216737497525049124856819598949493",
      "6",
      "5",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 71,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874691133858486576694759141",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874691133858488690949891345",
        289
      ],
      "ellW": [
        "-",
        "11822502503383234",
        567
      ],
      "uW": [
        "-",
        "11822502503268687",
        567
      ],
      "ellN": [
        "-",
        "11822501234083319",
        567
      ],
      "uN": [
        "-",
        "11822501233968772",
        567
      ]
    },
    "selector_difference": [
      "938462947672659731664087469113385848",
      "6",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 72,
    "heads": {
      "p": [
        "+",
        "9621673749752504912619104480262389319302900667368",
        289
      ],
      "q": [
        "+",
        "9621673749752504912619104480262389319070256448758",
        289
      ],
      "ellW": [
        "+",
        "4845469213457395547924275589",
        578
      ],
      "uW": [
        "+",
        "4845469213457395547924388720",
        578
      ],
      "ellN": [
        "-",
        "4845469213433750430945930363",
        578
      ],
      "uN": [
        "-",
        "4845469213433750430945804537",
        578
      ]
    },
    "selector_difference": [
      "9621673749752504912619104480262389319",
      "3",
      "0",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 73,
    "heads": {
      "p": [
        "+",
        "10193375881949408229929377694680470881586944287271",
        290
      ],
      "q": [
        "+",
        "10193375881949408229929377694680470886473353535268",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386087240663515",
        578
      ],
      "uW": [
        "+",
        "6842831071526386087240760090",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031477608768665",
        578
      ],
      "uN": [
        "-",
        "6842831071550031477608651768",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940822992937769468047088",
      "1",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 74,
    "heads": {
      "p": [
        "+",
        "10764266982794525055108991116597359254296211095605",
        290
      ],
      "q": [
        "+",
        "10764266982794525055108991116597359250039344070740",
        290
      ],
      "ellW": [
        "+",
        "4831753487901394275461874951",
        578
      ],
      "uW": [
        "+",
        "4831753487901394275461941131",
        578
      ],
      "ellN": [
        "-",
        "4831753487877748611702576628",
        578
      ],
      "uN": [
        "-",
        "4831753487877748611702487707",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452505510899111659735925",
      "4",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 75,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468692306018717633437716032",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468692306018719987822841396",
        290
      ],
      "ellW": [
        "-",
        "11822872670092043",
        567
      ],
      "uW": [
        "-",
        "11822872670039113",
        567
      ],
      "ellN": [
        "-",
        "11822904332293205",
        567
      ],
      "uN": [
        "-",
        "11822904332240275",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846869230601871",
      "7",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 76,
    "heads": {
      "p": [
        "+",
        "10764266982794525051095537423762464592116081290832",
        290
      ],
      "q": [
        "+",
        "10764266982794525051095537423762464589366073876360",
        290
      ],
      "ellW": [
        "-",
        "4831753487877748645742958642",
        578
      ],
      "uW": [
        "-",
        "4831753487877748645742869721",
        578
      ],
      "ellN": [
        "+",
        "4831753487901394309502256964",
        578
      ],
      "uN": [
        "+",
        "4831753487901394309502323144",
        578
      ]
    },
    "selector_difference": [
      "107642669827945250510955374237624645",
      "9",
      "8",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 77,
    "heads": {
      "p": [
        "+",
        "10193375881949408243477922661478477578582967596519",
        290
      ],
      "q": [
        "+",
        "10193375881949408243477922661478477583549967008407",
        290
      ],
      "ellW": [
        "-",
        "6842831071550031477378764969",
        578
      ],
      "uW": [
        "-",
        "6842831071550031477378648072",
        578
      ],
      "ellN": [
        "+",
        "6842831071526386087010659818",
        578
      ],
      "uN": [
        "+",
        "6842831071526386087010756393",
        578
      ]
    },
    "selector_difference": [
      "101933758819494082434779226614784775",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 78,
    "heads": {
      "p": [
        "+",
        "9621673749752504887386948217514661750429545175568",
        289
      ],
      "q": [
        "+",
        "9621673749752504887386948217514661746562702937964",
        289
      ],
      "ellW": [
        "-",
        "4845469213433750217544390262",
        578
      ],
      "uW": [
        "-",
        "4845469213433750217544264436",
        578
      ],
      "ellN": [
        "+",
        "4845469213457395334522735487",
        578
      ],
      "uN": [
        "+",
        "4845469213457395334522848617",
        578
      ]
    },
    "selector_difference": [
      "96216737497525048873869482175146617",
      "5",
      "4",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 79,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874690969792552677646465237",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874690969792557427639777845",
        289
      ],
      "ellW": [
        "-",
        "11823308430236805",
        567
      ],
      "uW": [
        "-",
        "11823308430122258",
        567
      ],
      "ellN": [
        "-",
        "11821695307229752",
        567
      ],
      "uN": [
        "-",
        "11821695307115204",
        567
      ]
    },
    "selector_difference": [
      "938462947672659731664087469096979255",
      "2",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 80,
    "heads": {
      "p": [
        "+",
        "9621673749752505092413624294941540068557836567506",
        289
      ],
      "q": [
        "+",
        "9621673749752505092413624294941540067345432683617",
        289
      ],
      "ellW": [
        "+",
        "4845469213457397068540611125",
        578
      ],
      "uW": [
        "+",
        "4845469213457397068540724255",
        578
      ],
      "ellN": [
        "-",
        "4845469213433751951562265908",
        578
      ],
      "uN": [
        "-",
        "4845469213433751951562140082",
        578
      ]
    },
    "selector_difference": [
      "962167374975250509241362429494154006",
      "8",
      "7",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 81,
    "heads": {
      "p": [
        "+",
        "10193375881949407552641498225679172590423185599124",
        290
      ],
      "q": [
        "+",
        "10193375881949407552641498225679172594736472603172",
        290
      ],
      "ellW": [
        "+",
        "6842831071526386098738481130",
        578
      ],
      "uW": [
        "+",
        "6842831071526386098738577705",
        578
      ],
      "ellN": [
        "-",
        "6842831071550031489106586305",
        578
      ],
      "uN": [
        "-",
        "6842831071550031489106469408",
        578
      ]
    },
    "selector_difference": [
      "1019337588194940755264149822567917259",
      "0",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 82,
    "heads": {
      "p": [
        "+",
        "10764266982794526327525588567146722168625349946294",
        290
      ],
      "q": [
        "+",
        "10764266982794526327525588567146722164143496614038",
        290
      ],
      "ellW": [
        "+",
        "4831753487901383483370714102",
        578
      ],
      "uW": [
        "+",
        "4831753487901383483370780282",
        578
      ],
      "ellN": [
        "-",
        "4831753487877737819611415845",
        578
      ],
      "uN": [
        "-",
        "4831753487877737819611326924",
        578
      ]
    },
    "selector_difference": [
      "1076426698279452632752558856714672216",
      "8",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 83,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278468684031114095710881003478",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278468684031114096794653893152",
        290
      ],
      "ellW": [
        "-",
        "11782459552562375",
        567
      ],
      "uW": [
        "-",
        "11782459552509446",
        567
      ],
      "ellN": [
        "-",
        "11863317449823046",
        567
      ],
      "uN": [
        "-",
        "11863317449770116",
        567
      ]
    },
    "selector_difference": [
      "1100050022447335965327846868403111409",
      "5",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 84,
    "heads": {
      "p": [
        "+",
        "10764266982794516121208890449954553079691561292704",
        290
      ],
      "q": [
        "+",
        "10764266982794516121208890449954553078570719556339",
        290
      ],
      "ellW": [
        "-",
        "4831753487877824385206702516",
        578
      ],
      "uW": [
        "-",
        "4831753487877824385206613595",
        578
      ],
      "ellN": [
        "+",
        "4831753487901470048966000380",
        578
      ],
      "uN": [
        "+",
        "4831753487901470048966066560",
        578
      ]
    },
    "selector_difference": [
      "1076426698279451612120889044995455307",
      "9",
      "8",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831753487",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 85,
    "heads": {
      "p": [
        "+",
        "10193375881949441583242288799786091102985571236108",
        290
      ],
      "q": [
        "+",
        "10193375881949441583242288799786091104433032156756",
        290
      ],
      "ellW": [
        "-",
        "6842831071550030911394134717",
        578
      ],
      "uW": [
        "-",
        "6842831071550030911394017821",
        578
      ],
      "ellN": [
        "+",
        "6842831071526385521026028365",
        578
      ],
      "uN": [
        "+",
        "6842831071526385521026124940",
        578
      ]
    },
    "selector_difference": [
      "1019337588194944158324228879978609110",
      "2",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 86,
    "heads": {
      "p": [
        "+",
        "9621673749752442879588941391384613981469837376048",
        289
      ],
      "q": [
        "+",
        "9621673749752442879588941391384613980110244461914",
        289
      ],
      "ellW": [
        "-",
        "4845469213433225785149695924",
        578
      ],
      "uW": [
        "-",
        "4845469213433225785149570098",
        578
      ],
      "ellN": [
        "+",
        "4845469213456870902128038004",
        578
      ],
      "uN": [
        "+",
        "4845469213456870902128151134",
        578
      ]
    },
    "selector_difference": [
      "962167374975244287958894139138461398",
      "1",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692134",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 87,
    "heads": {
      "p": [
        "+",
        "9384629476726597316640874327764848363436182117494",
        289
      ],
      "q": [
        "+",
        "9384629476726597316640874327764848366453267856902",
        289
      ],
      "ellW": [
        "-",
        "13767313125694764",
        567
      ],
      "uW": [
        "-",
        "13767313125580216",
        567
      ],
      "ellN": [
        "-",
        "9877690611779983",
        566
      ],
      "uN": [
        "-",
        "9877690611665436",
        566
      ]
    },
    "selector_difference": [
      "938462947672659731664087432776484836",
      "3",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "two_negative",
      "fields": [
        "uW",
        "uN"
      ]
    }
  },
  {
    "index": 88,
    "heads": {
      "p": [
        "+",
        "9621673749752927529273201444324108465924993803703",
        289
      ],
      "q": [
        "+",
        "9621673749752927529273201444324108464006708830385",
        289
      ],
      "ellW": [
        "+",
        "4845469213460969838111491829",
        578
      ],
      "uW": [
        "+",
        "4845469213460969838111604960",
        578
      ],
      "ellN": [
        "-",
        "4845469213437324721133167838",
        578
      ],
      "uN": [
        "-",
        "4845469213437324721133042012",
        578
      ]
    },
    "selector_difference": [
      "962167374975292752927320144432410846",
      "5",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454692134",
        "6",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 89,
    "heads": {
      "p": [
        "+",
        "10193375881947861463680615061144233880123940237347",
        290
      ],
      "q": [
        "+",
        "10193375881947861463680615061144233884653766187187",
        290
      ],
      "ellW": [
        "+",
        "6842831071526412345552311465",
        578
      ],
      "uW": [
        "+",
        "6842831071526412345552408040",
        578
      ],
      "ellN": [
        "-",
        "6842831071550057735920471353",
        578
      ],
      "uN": [
        "-",
        "6842831071550057735920354457",
        578
      ]
    },
    "selector_difference": [
      "1019337588194786146368061506114423388",
      "0",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 90,
    "heads": {
      "p": [
        "+",
        "10764266982797340519344870214826490620438911984872",
        290
      ],
      "q": [
        "+",
        "10764266982797340519344870214826490619876588955282",
        290
      ],
      "ellW": [
        "+",
        "4831753487877514716868612869",
        578
      ],
      "uW": [
        "+",
        "4831753487877514716868679049",
        578
      ],
      "ellN": [
        "-",
        "4831753487853869053109454824",
        578
      ],
      "uN": [
        "-",
        "4831753487853869053109365903",
        578
      ]
    },
    "selector_difference": [
      "107642669827973405193448702148264906",
      "2",
      "1",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48317534878",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 91,
    "heads": {
      "p": [
        "+",
        "11000500224473359653278386544549696711414076052400",
        290
      ],
      "q": [
        "+",
        "11000500224473359653278386544549696711968587493261",
        290
      ],
      "ellW": [
        "+",
        "74550752158509704",
        567
      ],
      "uW": [
        "+",
        "74550752158562634",
        567
      ],
      "ellN": [
        "-",
        "98196529161252121",
        567
      ],
      "uN": [
        "-",
        "98196529161199191",
        567
      ]
    },
    "selector_difference": [
      "11000500224473359653278386544549696711",
      "4",
      "9",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "",
        "9",
        "7",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 92,
    "heads": {
      "p": [
        "+",
        "10764266982776152107411849964887546381786952986366",
        290
      ],
      "q": [
        "+",
        "10764266982776152107411849964887546380825589068267",
        290
      ],
      "ellW": [
        "-",
        "4831753488033580064098690380",
        578
      ],
      "uW": [
        "-",
        "4831753488033580064098601459",
        578
      ],
      "ellN": [
        "+",
        "4831753488057225727857085760",
        578
      ],
      "uN": [
        "+",
        "4831753488057225727857151940",
        578
      ]
    },
    "selector_difference": [
      "1076426698277615210741184996488754638",
      "1",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48317534880",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 93,
    "heads": {
      "p": [
        "+",
        "10193375882015197939561778648497533742681588641072",
        290
      ],
      "q": [
        "+",
        "10193375882015197939561778648497533744546280543274",
        290
      ],
      "ellW": [
        "-",
        "6842831071548914614129133125",
        578
      ],
      "uW": [
        "-",
        "6842831071548914614129016228",
        578
      ],
      "ellN": [
        "+",
        "6842831071525269223758763153",
        578
      ],
      "uN": [
        "+",
        "6842831071525269223758859728",
        578
      ]
    },
    "selector_difference": [
      "1019337588201519793956177864849753374",
      "2",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310715",
        "4",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 94,
    "heads": {
      "p": [
        "+",
        "9621673749635627802111619658200463054017361249881",
        289
      ],
      "q": [
        "+",
        "9621673749635627802111619658200463053583292522971",
        289
      ],
      "ellW": [
        "-",
        "4845469212445259548650655863",
        578
      ],
      "uW": [
        "-",
        "4845469212445259548650530037",
        578
      ],
      "ellN": [
        "+",
        "4845469212468904665623369274",
        578
      ],
      "uN": [
        "+",
        "4845469212468904665623482404",
        578
      ]
    },
    "selector_difference": [
      "962167374963562780211161965820046305",
      "4",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454692124",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 95,
    "heads": {
      "p": [
        "+",
        "9384629476726597316744692892056116410003316101364",
        289
      ],
      "q": [
        "+",
        "9384629476726597316744692892056116410370274734378",
        289
      ],
      "ellW": [
        "-",
        "3496093130590343928",
        569
      ],
      "uW": [
        "-",
        "3496093130590229380",
        569
      ],
      "ellN": [
        "+",
        "3472448126839005970",
        569
      ],
      "uN": [
        "+",
        "3472448126839120518",
        569
      ]
    },
    "selector_difference": [
      "9384629476726597316744692892056116410",
      "0",
      "3",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "34",
        "9",
        "7",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 96,
    "heads": {
      "p": [
        "+",
        "9621673750468895011829372166782528237368343928385",
        289
      ],
      "q": [
        "+",
        "9621673750468895011829372166782528234966767504185",
        289
      ],
      "ellW": [
        "+",
        "4845469219516281476324736155",
        578
      ],
      "uW": [
        "+",
        "4845469219516281476324849286",
        578
      ],
      "ellN": [
        "-",
        "4845469219492636359380199528",
        578
      ],
      "uN": [
        "-",
        "4845469219492636359380073702",
        578
      ]
    },
    "selector_difference": [
      "962167375046889501182937216678252823",
      "7",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4845469219",
        "5",
        "4",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        1,
        "2"
      ]
    }
  },
  {
    "index": 97,
    "heads": {
      "p": [
        "+",
        "10193375879482164842783263773533089339176086285492",
        290
      ],
      "q": [
        "+",
        "10193375879482164842783263773533089339558524565489",
        290
      ],
      "ellW": [
        "+",
        "6842831071568270629595421121",
        578
      ],
      "uW": [
        "+",
        "6842831071568270629595517696",
        578
      ],
      "ellN": [
        "-",
        "6842831071591916020044977251",
        578
      ],
      "uN": [
        "-",
        "6842831071591916020044860354",
        578
      ]
    },
    "selector_difference": [
      "10193375879482164842783263773533089339",
      "1",
      "5",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428310715",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 98,
    "heads": {
      "p": [
        "+",
        "10764266986994875598761143960573949004664122690506",
        290
      ],
      "q": [
        "+",
        "10764266986994875598761143960573949001926924787717",
        290
      ],
      "ellW": [
        "+",
        "4831753452275824475083710103",
        578
      ],
      "uW": [
        "+",
        "4831753452275824475083776284",
        578
      ],
      "ellN": [
        "-",
        "4831753452252178811518141756",
        578
      ],
      "uN": [
        "-",
        "4831753452252178811518052835",
        578
      ]
    },
    "selector_difference": [
      "1076426698699487559876114396057394900",
      "4",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48317534522",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 99,
    "heads": {
      "p": [
        "+",
        "11000500224473359529363851409217325641725664550423",
        290
      ],
      "q": [
        "+",
        "11000500224473359529363851409217325644860688999288",
        290
      ],
      "ellW": [
        "+",
        "119702415144286439451",
        571
      ],
      "uW": [
        "+",
        "119702415144286492381",
        571
      ],
      "ellN": [
        "-",
        "119726060921743110024",
        571
      ],
      "uN": [
        "-",
        "119726060921743057094",
        571
      ]
    },
    "selector_difference": [
      "1100050022447335952936385140921732564",
      "1",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "1197",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 100,
    "heads": {
      "p": [
        "+",
        "10764266959312543700874702574193733747591523934376",
        290
      ],
      "q": [
        "+",
        "10764266959312543700874702574193733743833490504971",
        290
      ],
      "ellW": [
        "-",
        "4831753687041822319641778389",
        578
      ],
      "uW": [
        "-",
        "4831753687041822319641689468",
        578
      ],
      "ellN": [
        "+",
        "4831753687065467982352467378",
        578
      ],
      "uN": [
        "+",
        "4831753687065467982352533558",
        578
      ]
    },
    "selector_difference": [
      "1076426695931254370087470257419373374",
      "7",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48317536870",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "1"
      ]
    }
  },
  {
    "index": 101,
    "heads": {
      "p": [
        "+",
        "10193375958845889957693502615284145497724907258513",
        290
      ],
      "q": [
        "+",
        "10193375958845889957693502615284145501381208958041",
        290
      ],
      "ellW": [
        "-",
        "6842831070244585535593536418",
        578
      ],
      "uW": [
        "-",
        "6842831070244585535593419522",
        578
      ],
      "ellN": [
        "+",
        "6842831070220940142847047255",
        578
      ],
      "uN": [
        "+",
        "6842831070220940142847143830",
        578
      ]
    },
    "selector_difference": [
      "10193375958845889957693502615284145",
      "4",
      "5",
      14
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428310702",
        "4",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 102,
    "heads": {
      "p": [
        "+",
        "9621673625969329974203260599883583656052259547353",
        289
      ],
      "q": [
        "+",
        "9621673625969329974203260599883583653196368377891",
        289
      ],
      "ellW": [
        "-",
        "4845468166534440701939407964",
        578
      ],
      "uW": [
        "-",
        "4845468166534440701939282138",
        578
      ],
      "ellN": [
        "+",
        "4845468166558085813627674897",
        578
      ],
      "uN": [
        "+",
        "4845468166558085813627788027",
        578
      ]
    },
    "selector_difference": [
      "962167362596932997420326059988358365",
      "6",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48454681665",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 103,
    "heads": {
      "p": [
        "+",
        "9384629476726691614176316416013200629358514675502",
        289
      ],
      "q": [
        "+",
        "9384629476726691614176316416013200634127385539401",
        289
      ],
      "ellW": [
        "-",
        "3309403899841240320502",
        572
      ],
      "uW": [
        "-",
        "3309403899841240205954",
        572
      ],
      "ellN": [
        "+",
        "3309380254825990910005",
        572
      ],
      "uN": [
        "+",
        "3309380254825991024553",
        572
      ]
    },
    "selector_difference": [
      "93846294767266916141763164160132006",
      "2",
      "3",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "3309",
        "4",
        "3",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 104,
    "heads": {
      "p": [
        "+",
        "9621674352964270561092092828778174180848679158645",
        289
      ],
      "q": [
        "+",
        "9621674352964270561092092828778174180252344569377",
        289
      ],
      "ellW": [
        "+",
        "4845474315129551082849251954",
        578
      ],
      "uW": [
        "+",
        "4845474315129551082849365084",
        578
      ],
      "ellN": [
        "-",
        "4845474315105905990316332607",
        578
      ],
      "uN": [
        "-",
        "4845474315105905990316206782",
        578
      ]
    },
    "selector_difference": [
      "9621674352964270561092092828778174180",
      "8",
      "2",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48454743151",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 105,
    "heads": {
      "p": [
        "+",
        "10193374064089596545124255524918682258241203950118",
        290
      ],
      "q": [
        "+",
        "10193374064089596545124255524918682258264884545750",
        290
      ],
      "ellW": [
        "+",
        "6842831102369532468432491800",
        578
      ],
      "uW": [
        "+",
        "6842831102369532468432588375",
        578
      ],
      "ellN": [
        "-",
        "6842831102393177909292731329",
        578
      ],
      "uN": [
        "-",
        "6842831102393177909292614432",
        578
      ]
    },
    "selector_difference": [
      "101933740640895965451242555249186822582",
      "4",
      "6",
      10
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428311023",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "5"
      ]
    }
  },
  {
    "index": 106,
    "heads": {
      "p": [
        "+",
        "10764269651298308643279113939015717689024816908029",
        290
      ],
      "q": [
        "+",
        "10764269651298308643279113939015717686300375037704",
        290
      ],
      "ellW": [
        "+",
        "4831730854692603463146367941",
        578
      ],
      "uW": [
        "+",
        "4831730854692603463146434121",
        578
      ],
      "ellN": [
        "-",
        "4831730854668957900467946319",
        578
      ],
      "uN": [
        "-",
        "4831730854668957900467857398",
        578
      ]
    },
    "selector_difference": [
      "1076426965129830864327911393901571768",
      "9",
      "6",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48317308546",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "2"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 107,
    "heads": {
      "p": [
        "+",
        "11000500224437410975233340660166552213892676021652",
        290
      ],
      "q": [
        "+",
        "11000500224437410975233340660166552217545754906280",
        290
      ],
      "ellW": [
        "+",
        "64486487943090698601877",
        573
      ],
      "uW": [
        "+",
        "64486487943090698654807",
        573
      ],
      "ellN": [
        "-",
        "64486511589062879609702",
        573
      ],
      "uN": [
        "-",
        "64486511589062879556771",
        573
      ]
    },
    "selector_difference": [
      "1100050022443741097523334066016655221",
      "3",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "64486",
        "5",
        "4",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 108,
    "heads": {
      "p": [
        "+",
        "10764256461978468232348347041414423498003257065713",
        290
      ],
      "q": [
        "+",
        "10764256461978468232348347041414423496802011228816",
        290
      ],
      "ellW": [
        "-",
        "4831842719279449979668031502",
        578
      ],
      "uW": [
        "-",
        "4831842719279449979667942580",
        578
      ],
      "ellN": [
        "+",
        "4831842719303095281741346883",
        578
      ],
      "uN": [
        "+",
        "4831842719303095281741413064",
        578
      ]
    },
    "selector_difference": [
      "1076425646197846823234834704141442349",
      "8",
      "6",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4831842719",
        "3",
        "2",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 109,
    "heads": {
      "p": [
        "+",
        "10193403901951549009590343583297881202604547890292",
        290
      ],
      "q": [
        "+",
        "10193403901951549009590343583297881204215322541022",
        290
      ],
      "ellW": [
        "-",
        "6842830591759887730265066586",
        578
      ],
      "uW": [
        "-",
        "6842830591759887730264949691",
        578
      ],
      "ellN": [
        "+",
        "6842830591736241702146197482",
        578
      ],
      "uN": [
        "+",
        "6842830591736241702146294056",
        578
      ]
    },
    "selector_difference": [
      "1019340390195154900959034358329788120",
      "2",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428305917",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 110,
    "heads": {
      "p": [
        "+",
        "9621638014583404060518197775151611396245849408827",
        289
      ],
      "q": [
        "+",
        "9621638014583404060518197775151611394810768200074",
        289
      ],
      "ellW": [
        "-",
        "4845166963490089243674331051",
        578
      ],
      "uW": [
        "-",
        "4845166963490089243674205225",
        578
      ],
      "ellN": [
        "+",
        "4845166963513733298350311735",
        578
      ],
      "uN": [
        "+",
        "4845166963513733298350424867",
        578
      ]
    },
    "selector_difference": [
      "962163801458340406051819777515161139",
      "6",
      "4",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4845166963",
        "5",
        "4",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        1,
        "0"
      ]
    }
  },
  {
    "index": 111,
    "heads": {
      "p": [
        "+",
        "9384629481357822220697895905236569712040446206043",
        289
      ],
      "q": [
        "+",
        "9384629481357822220697895905236569714814230923131",
        289
      ],
      "ellW": [
        "-",
        "733405984874639436760774",
        574
      ],
      "uW": [
        "-",
        "733405984874639436646224",
        574
      ],
      "ellN": [
        "+",
        "733405961227995427193408",
        574
      ],
      "uN": [
        "+",
        "733405961227995427307956",
        574
      ]
    },
    "selector_difference": [
      "938462948135782222069789590523656971",
      "2",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "7334059",
        "8",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "1"
      ]
    }
  },
  {
    "index": 112,
    "heads": {
      "p": [
        "+",
        "9621772524242428400055487917866724096099439825022",
        289
      ],
      "q": [
        "+",
        "9621772524242428400055487917866724092363291488403",
        289
      ],
      "ellW": [
        "+",
        "4846304456493165900293779081",
        578
      ],
      "uW": [
        "+",
        "4846304456493165900293892209",
        578
      ],
      "ellN": [
        "-",
        "4846304456469523101357490220",
        578
      ],
      "uN": [
        "-",
        "4846304456469523101357364394",
        578
      ]
    },
    "selector_difference": [
      "962177252424242840005548791786672409",
      "6",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48463044564",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "5"
      ]
    }
  },
  {
    "index": 113,
    "heads": {
      "p": [
        "+",
        "10193166514047936526295830847394307337498042945409",
        290
      ],
      "q": [
        "+",
        "10193166514047936526295830847394307341361742479872",
        290
      ],
      "ellW": [
        "+",
        "6842834396050915360644915718",
        578
      ],
      "uW": [
        "+",
        "6842834396050915360645012301",
        578
      ],
      "ellN": [
        "-",
        "6842834396074563584829539673",
        578
      ],
      "uN": [
        "-",
        "6842834396074563584829422770",
        578
      ]
    },
    "selector_difference": [
      "101931665140479365262958308473943073",
      "3",
      "4",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428343960",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 114,
    "heads": {
      "p": [
        "+",
        "10764469702613471247324555095424138706773103512410",
        290
      ],
      "q": [
        "+",
        "10764469702613471247324555095424138703643240788643",
        290
      ],
      "ellW": [
        "+",
        "4830033495556864777397841696",
        578
      ],
      "uW": [
        "+",
        "4830033495556864777397907860",
        578
      ],
      "ellN": [
        "-",
        "4830033495533221936319627880",
        578
      ],
      "uN": [
        "-",
        "4830033495533221936319538974",
        578
      ]
    },
    "selector_difference": [
      "1076446970261347124732455509542413870",
      "6",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48300334955",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 115,
    "heads": {
      "p": [
        "+",
        "11000500149374017536772973745154427574927583228990",
        290
      ],
      "q": [
        "+",
        "11000500149374017536772973745154427576648172499177",
        290
      ],
      "ellW": [
        "+",
        "2947443404995746852171352",
        575
      ],
      "uW": [
        "+",
        "2947443404995746852224276",
        575
      ],
      "ellN": [
        "-",
        "2947443428643024526711690",
        575
      ],
      "uN": [
        "-",
        "2947443428643024526658741",
        575
      ]
    },
    "selector_difference": [
      "1100050014937401753677297374515442757",
      "4",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "29474434",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 116,
    "heads": {
      "p": [
        "+",
        "10764017246767440007698030717620888265169450089560",
        290
      ],
      "q": [
        "+",
        "10764017246767440007698030717620888263290487947365",
        290
      ],
      "ellW": [
        "-",
        "4833870716745025879039376989",
        578
      ],
      "uW": [
        "-",
        "4833870716745025879039288048",
        578
      ],
      "ellN": [
        "+",
        "4833870716768672986565585353",
        578
      ],
      "uN": [
        "+",
        "4833870716768672986565651553",
        578
      ]
    },
    "selector_difference": [
      "1076401724676744000769803071762088826",
      "5",
      "3",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48338707167",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 117,
    "heads": {
      "p": [
        "+",
        "10193631413597405307722045890877572975064767301957",
        290
      ],
      "q": [
        "+",
        "10193631413597405307722045890877572978533530083934",
        290
      ],
      "ellW": [
        "-",
        "6842826391327001556595420166",
        578
      ],
      "uW": [
        "-",
        "6842826391327001556595303277",
        578
      ],
      "ellN": [
        "+",
        "6842826391303362173971223566",
        578
      ],
      "uN": [
        "+",
        "6842826391303362173971320132",
        578
      ]
    },
    "selector_difference": [
      "1019363141359740530772204589087757297",
      "5",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428263913",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 118,
    "heads": {
      "p": [
        "+",
        "9621648869613501198104780433307686219001629038381",
        289
      ],
      "q": [
        "+",
        "9621648869613501198104780433307686215313960222157",
        289
      ],
      "ellW": [
        "-",
        "4845258779908199776606174972",
        578
      ],
      "uW": [
        "-",
        "4845258779908199776606049146",
        578
      ],
      "ellN": [
        "+",
        "4845258779931854982670528445",
        578
      ],
      "uN": [
        "+",
        "4845258779931854982670641576",
        578
      ]
    },
    "selector_difference": [
      "962164886961350119810478043330768621",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48452587799",
        "3",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 119,
    "heads": {
      "p": [
        "+",
        "9384629515124062942122329115494202035148958638999",
        289
      ],
      "q": [
        "+",
        "9384629515124062942122329115494202037326162900195",
        289
      ],
      "ellW": [
        "+",
        "2111775613906455438328238",
        575
      ],
      "uW": [
        "+",
        "2111775613906455438442788",
        575
      ],
      "ellN": [
        "-",
        "2111775637541429882501263",
        575
      ],
      "uN": [
        "-",
        "2111775637541429882386708",
        575
      ]
    },
    "selector_difference": [
      "938462951512406294212232911549420203",
      "5",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "21117756",
        "3",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 120,
    "heads": {
      "p": [
        "+",
        "9621367340207714446337054805980125945563920616116",
        289
      ],
      "q": [
        "+",
        "9621367340207714446337054805980125941135145850339",
        289
      ],
      "ellW": [
        "+",
        "4842876355968468162629984461",
        578
      ],
      "uW": [
        "+",
        "4842876355968468162630097598",
        578
      ],
      "ellN": [
        "-",
        "4842876355944820727630978825",
        578
      ],
      "uN": [
        "-",
        "4842876355944820727630853000",
        578
      ]
    },
    "selector_difference": [
      "962136734020771444633705480598012594",
      "5",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48428763559",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 121,
    "heads": {
      "p": [
        "+",
        "10193699395105132423966399719700397277363460357707",
        290
      ],
      "q": [
        "+",
        "10193699395105132423966399719700397278562544817593",
        290
      ],
      "ellW": [
        "+",
        "6842825030903653540873091929",
        578
      ],
      "uW": [
        "+",
        "6842825030903653540873188492",
        578
      ],
      "ellN": [
        "-",
        "6842825030927309656785192594",
        578
      ],
      "uN": [
        "-",
        "6842825030927309656785075708",
        578
      ]
    },
    "selector_difference": [
      "1019369939510513242396639971970039727",
      "7",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428250309",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 122,
    "heads": {
      "p": [
        "+",
        "10764334244454884057743133770976691045336865519610",
        290
      ],
      "q": [
        "+",
        "10764334244454884057743133770976691042272451936387",
        290
      ],
      "ellW": [
        "+",
        "4831182936256088299246400483",
        578
      ],
      "uW": [
        "+",
        "4831182936256088299246466658",
        578
      ],
      "ellN": [
        "-",
        "4831182936232460932276577248",
        578
      ],
      "uN": [
        "-",
        "4831182936232460932276488332",
        578
      ]
    },
    "selector_difference": [
      "1076433424445488405774313377097669104",
      "5",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48311829362",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 123,
    "heads": {
      "p": [
        "+",
        "11000500074737064018938885785969610387896973239726",
        290
      ],
      "q": [
        "+",
        "11000500074737064018938885785969610388283326743860",
        290
      ],
      "ellW": [
        "+",
        "4161893387966621683205826",
        575
      ],
      "uW": [
        "+",
        "4161893387966621683258748",
        575
      ],
      "ellN": [
        "-",
        "4161893411620281438631015",
        575
      ],
      "uN": [
        "-",
        "4161893411620281438578059",
        575
      ]
    },
    "selector_difference": [
      "1100050007473706401893888578596961038",
      "7",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "4161893",
        "4",
        "3",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 124,
    "heads": {
      "p": [
        "+",
        "10763987511819265297408442731057700278917439488317",
        290
      ],
      "q": [
        "+",
        "10763987511819265297408442731057700277386090928240",
        290
      ],
      "ellW": [
        "-",
        "4834122682514847014695573357",
        578
      ],
      "uW": [
        "-",
        "4834122682514847014695484414",
        578
      ],
      "ellN": [
        "+",
        "4834122682538508132913126409",
        578
      ],
      "uN": [
        "+",
        "4834122682538508132913192611",
        578
      ]
    },
    "selector_difference": [
      "1076398751181926529740844273105770027",
      "8",
      "7",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48341226825",
        "3",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 125,
    "heads": {
      "p": [
        "+",
        "10193166642193246336457174187618196050345486039286",
        290
      ],
      "q": [
        "+",
        "10193166642193246336457174187618196052431815264568",
        290
      ],
      "ellW": [
        "-",
        "6842834394179270301834370577",
        578
      ],
      "uW": [
        "-",
        "6842834394179270301834253674",
        578
      ],
      "ellN": [
        "+",
        "6842834394155649560818103303",
        578
      ],
      "uN": [
        "+",
        "6842834394155649560818199886",
        578
      ]
    },
    "selector_difference": [
      "1019316664219324633645717418761819605",
      "0",
      "2",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428343941",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 126,
    "heads": {
      "p": [
        "+",
        "9622108447704273132906654861366890453462504209901",
        289
      ],
      "q": [
        "+",
        "9622108447704273132906654861366890452261754741545",
        289
      ],
      "ellW": [
        "-",
        "4849142884210365983155539242",
        578
      ],
      "uW": [
        "-",
        "4849142884210365983155413415",
        578
      ],
      "ellN": [
        "+",
        "4849142884234011664822435381",
        578
      ],
      "uN": [
        "+",
        "4849142884234011664822548502",
        578
      ]
    },
    "selector_difference": [
      "962210844770427313290665486136689045",
      "3",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48491428842",
        "3",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 127,
    "heads": {
      "p": [
        "+",
        "9384629495918787555045176094340923460470580535298",
        289
      ],
      "q": [
        "+",
        "9384629495918787555045176094340923465335278736374",
        289
      ],
      "ellW": [
        "+",
        "1492977995312677782180672",
        575
      ],
      "uW": [
        "+",
        "1492977995312677782295221",
        575
      ],
      "ellN": [
        "-",
        "1492978018987528271030555",
        575
      ],
      "uN": [
        "-",
        "1492978018987528270916002",
        575
      ]
    },
    "selector_difference": [
      "938462949591878755504517609434092346",
      "0",
      "5",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "149297",
        "8",
        "7",
        18
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        2,
        "5"
      ]
    }
  },
  {
    "index": 128,
    "heads": {
      "p": [
        "+",
        "9622098123306774586940356167838951416266944312231",
        289
      ],
      "q": [
        "+",
        "9622098123306774586940356167838951411440312308543",
        289
      ],
      "ellW": [
        "+",
        "4849055696651331217022878007",
        578
      ],
      "uW": [
        "+",
        "4849055696651331217022991129",
        578
      ],
      "ellN": [
        "-",
        "4849055696627705076737840613",
        578
      ],
      "uN": [
        "-",
        "4849055696627705076737714786",
        578
      ]
    },
    "selector_difference": [
      "962209812330677458694035616783895141",
      "6",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48490556966",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 129,
    "heads": {
      "p": [
        "+",
        "10192866339827861046013441070805714477471996289522",
        290
      ],
      "q": [
        "+",
        "10192866339827861046013441070805714482158482413275",
        290
      ],
      "ellW": [
        "+",
        "6842838360788201150886101991",
        578
      ],
      "uW": [
        "+",
        "6842838360788201150886198586",
        578
      ],
      "ellN": [
        "-",
        "6842838360811820369320712905",
        578
      ],
      "uN": [
        "-",
        "6842838360811820369320595993",
        578
      ]
    },
    "selector_difference": [
      "101928663398278610460134410708057144",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "6842838360",
        "8",
        "7",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 130,
    "heads": {
      "p": [
        "+",
        "10763941250090303829091003094927183802070392056078",
        290
      ],
      "q": [
        "+",
        "10763941250090303829091003094927183799622941120520",
        290
      ],
      "ellW": [
        "+",
        "4834514639638801377879028102",
        578
      ],
      "uW": [
        "+",
        "4834514639638801377879094308",
        578
      ],
      "ellN": [
        "-",
        "4834514639615121076306148381",
        578
      ],
      "uN": [
        "-",
        "4834514639615121076306059435",
        578
      ]
    },
    "selector_difference": [
      "10763941250090303829091003094927183",
      "8",
      "7",
      14
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48345146396",
        "3",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 131,
    "heads": {
      "p": [
        "+",
        "11000499860344342627605327379030191021105335387171",
        290
      ],
      "q": [
        "+",
        "11000499860344342627605327379030191022218475920834",
        290
      ],
      "ellW": [
        "-",
        "6490170396277342369848061",
        575
      ],
      "uW": [
        "-",
        "6490170396277342369795089",
        575
      ],
      "ellN": [
        "+",
        "6490170372614233579055835",
        575
      ],
      "uN": [
        "+",
        "6490170372614233579108753",
        575
      ]
    },
    "selector_difference": [
      "1100049986034434262760532737903019102",
      "1",
      "2",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "64901703",
        "9",
        "7",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 132,
    "heads": {
      "p": [
        "+",
        "10764077148679590611412554860890596871861074367370",
        290
      ],
      "q": [
        "+",
        "10764077148679590611412554860890596869098449453022",
        290
      ],
      "ellW": [
        "-",
        "4833363044880280517413430038",
        578
      ],
      "uW": [
        "-",
        "4833363044880280517413341102",
        578
      ],
      "ellN": [
        "+",
        "4833363044903878936055638054",
        578
      ],
      "uN": [
        "+",
        "4833363044903878936055704250",
        578
      ]
    },
    "selector_difference": [
      "107640771486795906114125548608905968",
      "7",
      "6",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4833363044",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 133,
    "heads": {
      "p": [
        "+",
        "10194339326710112572875798809972444768917500307348",
        290
      ],
      "q": [
        "+",
        "10194339326710112572875798809972444772313286314303",
        290
      ],
      "ellW": [
        "-",
        "6842809850575967518097367451",
        578
      ],
      "uW": [
        "-",
        "6842809850575967518097250584",
        578
      ],
      "ellN": [
        "+",
        "6842809850552328712970049985",
        578
      ],
      "uN": [
        "+",
        "6842809850552328712970146524",
        578
      ]
    },
    "selector_difference": [
      "101943393267101125728757988099724447",
      "6",
      "7",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428098505",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 134,
    "heads": {
      "p": [
        "+",
        "9621715776658124174489327083426622930756465737791",
        289
      ],
      "q": [
        "+",
        "9621715776658124174489327083426622930700326222651",
        289
      ],
      "ellW": [
        "-",
        "4845824630793362819402988733",
        578
      ],
      "uW": [
        "-",
        "4845824630793362819402862907",
        578
      ],
      "ellN": [
        "+",
        "4845824630817065157597374979",
        578
      ],
      "uN": [
        "+",
        "4845824630817065157597488108",
        578
      ]
    },
    "selector_difference": [
      "96217157766581241744893270834266229307",
      "5",
      "0",
      10
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4845824630",
        "8",
        "7",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        1,
        "3"
      ]
    }
  },
  {
    "index": 135,
    "heads": {
      "p": [
        "+",
        "9384630252244850531858846177496175865376108374468",
        289
      ],
      "q": [
        "+",
        "9384630252244850531858846177496175868584916686391",
        289
      ],
      "ellW": [
        "+",
        "9490564366749519525663711",
        575
      ],
      "uW": [
        "+",
        "9490564366749519525778268",
        575
      ],
      "ellN": [
        "-",
        "9490564390389088242421607",
        575
      ],
      "uN": [
        "-",
        "9490564390389088242307025",
        575
      ]
    },
    "selector_difference": [
      "938463025224485053185884617749617586",
      "5",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "94905643",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 136,
    "heads": {
      "p": [
        "+",
        "9621571853287848767717852352555481429231073245372",
        289
      ],
      "q": [
        "+",
        "9621571853287848767717852352555481427734401084050",
        289
      ],
      "ellW": [
        "+",
        "4844607267887537321430200924",
        578
      ],
      "uW": [
        "+",
        "4844607267887537321430314056",
        578
      ],
      "ellN": [
        "-",
        "4844607267863958163275200440",
        578
      ],
      "uN": [
        "-",
        "4844607267863958163275074615",
        578
      ]
    },
    "selector_difference": [
      "962157185328784876771785235255548142",
      "9",
      "7",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48446072678",
        "8",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 137,
    "heads": {
      "p": [
        "+",
        "10192114052676049483751203388446675177345007259322",
        290
      ],
      "q": [
        "+",
        "10192114052676049483751203388446675182068209203675",
        290
      ],
      "ellW": [
        "+",
        "6842844147126861256965403651",
        578
      ],
      "uW": [
        "+",
        "6842844147126861256965500274",
        578
      ],
      "ellN": [
        "-",
        "6842844147150523313874533756",
        578
      ],
      "uN": [
        "-",
        "6842844147150523313874416821",
        578
      ]
    },
    "selector_difference": [
      "101921140526760494837512033884466751",
      "7",
      "8",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428441471",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 138,
    "heads": {
      "p": [
        "+",
        "10764506991469585092832574347929597442815999516614",
        290
      ],
      "q": [
        "+",
        "10764506991469585092832574347929597438801325786732",
        290
      ],
      "ellW": [
        "+",
        "4829716982508977709831428566",
        578
      ],
      "uW": [
        "+",
        "4829716982508977709831494727",
        578
      ],
      "ellN": [
        "-",
        "4829716982485257490827408709",
        578
      ],
      "uN": [
        "-",
        "4829716982485257490827319806",
        578
      ]
    },
    "selector_difference": [
      "107645069914695850928325743479295974",
      "4",
      "3",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4829716982",
        "5",
        "4",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 139,
    "heads": {
      "p": [
        "+",
        "11000498991634812063782689152560395237565292980487",
        290
      ],
      "q": [
        "+",
        "11000498991634812063782689152560395238578788793646",
        290
      ],
      "ellW": [
        "-",
        "11942131277701887153066078",
        576
      ],
      "uW": [
        "-",
        "11942131277701887153013071",
        576
      ],
      "ellN": [
        "+",
        "11942131254084885656834669",
        576
      ],
      "uN": [
        "+",
        "11942131254084885656887577",
        576
      ]
    },
    "selector_difference": [
      "1100049899163481206378268915256039523",
      "7",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "119421312",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 140,
    "heads": {
      "p": [
        "+",
        "10764643307722891350886566638788668206865339713804",
        290
      ],
      "q": [
        "+",
        "10764643307722891350886566638788668202821604286757",
        290
      ],
      "ellW": [
        "-",
        "4828559559094452697003217621",
        578
      ],
      "uW": [
        "-",
        "4828559559094452697003128729",
        578
      ],
      "ellN": [
        "+",
        "4828559559118014565518728022",
        578
      ],
      "uN": [
        "+",
        "4828559559118014565518794172",
        578
      ]
    },
    "selector_difference": [
      "1076464330772289135088656663878866820",
      "6",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "4828559559",
        "1",
        "0",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        1,
        "4"
      ]
    }
  },
  {
    "index": 141,
    "heads": {
      "p": [
        "+",
        "10194946540266804972859171627829049332552334806902",
        290
      ],
      "q": [
        "+",
        "10194946540266804972859171627829049335155080649843",
        290
      ],
      "ellW": [
        "-",
        "6842791477070502038564948156",
        578
      ],
      "uW": [
        "-",
        "6842791477070502038564831308",
        578
      ],
      "ellN": [
        "+",
        "6842791477046817424315712373",
        578
      ],
      "uN": [
        "+",
        "6842791477046817424315808889",
        578
      ]
    },
    "selector_difference": [
      "1019494654026680497285917162782904933",
      "2",
      "5",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68427914770",
        "7",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 142,
    "heads": {
      "p": [
        "+",
        "9621175814138664808040682715725423632208747803999",
        289
      ],
      "q": [
        "+",
        "9621175814138664808040682715725423629827135349227",
        289
      ],
      "ellW": [
        "-",
        "4841254235063138020831373807",
        578
      ],
      "uW": [
        "-",
        "4841254235063138020831247983",
        578
      ],
      "ellN": [
        "+",
        "4841254235086877453647188983",
        578
      ],
      "uN": [
        "+",
        "4841254235086877453647302123",
        578
      ]
    },
    "selector_difference": [
      "96211758141386648080406827157254236",
      "3",
      "2",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48412542350",
        "8",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "3"
      ]
    }
  },
  {
    "index": 143,
    "heads": {
      "p": [
        "+",
        "9384631422402532333030598276202441598650777525262",
        289
      ],
      "q": [
        "+",
        "9384631422402532333030598276202441602739446083030",
        289
      ],
      "ellW": [
        "+",
        "15032495926410378323123675",
        576
      ],
      "uW": [
        "+",
        "15032495926410378323238238",
        576
      ],
      "ellN": [
        "-",
        "15032495950004808545857127",
        576
      ],
      "uN": [
        "-",
        "15032495950004808545742525",
        576
      ]
    },
    "selector_difference": [
      "9384631422402532333030598276202441",
      "5",
      "6",
      14
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "150324959",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        3,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 144,
    "heads": {
      "p": [
        "+",
        "9621061099803967739194121685537557201703389503062",
        289
      ],
      "q": [
        "+",
        "9621061099803967739194121685537557197479734528392",
        289
      ],
      "ellW": [
        "+",
        "4840282145808462552104155863",
        578
      ],
      "uW": [
        "+",
        "4840282145808462552104269005",
        578
      ],
      "ellN": [
        "-",
        "4840282145784925052581391676",
        578
      ],
      "uN": [
        "-",
        "4840282145784925052581265853",
        578
      ]
    },
    "selector_difference": [
      "9621061099803967739194121685537557",
      "2",
      "1",
      14
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "4840282145",
        "8",
        "7",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 145,
    "heads": {
      "p": [
        "+",
        "10191367277724140005303652664812509455652393811963",
        290
      ],
      "q": [
        "+",
        "10191367277724140005303652664812509458874686986452",
        290
      ],
      "ellW": [
        "+",
        "6842844023417897677803806232",
        578
      ],
      "uW": [
        "+",
        "6842844023417897677803902884",
        578
      ],
      "ellN": [
        "-",
        "6842844023441602122922528050",
        578
      ],
      "uN": [
        "-",
        "6842844023441602122922411092",
        578
      ]
    },
    "selector_difference": [
      "1019136727772414000530365266481250945",
      "5",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428440234",
        "4",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 146,
    "heads": {
      "p": [
        "+",
        "10764965496585380651666610187881955886126388977936",
        290
      ],
      "q": [
        "+",
        "10764965496585380651666610187881955881832168763734",
        290
      ],
      "ellW": [
        "+",
        "4825821746555429380947665690",
        578
      ],
      "uW": [
        "+",
        "4825821746555429380947731815",
        578
      ],
      "ellN": [
        "-",
        "4825821746531659675242041296",
        578
      ],
      "uN": [
        "-",
        "4825821746531659675241952428",
        578
      ]
    },
    "selector_difference": [
      "1076496549658538065166661018788195588",
      "6",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48258217465",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "1"
      ]
    }
  },
  {
    "index": 147,
    "heads": {
      "p": [
        "+",
        "11000496885412178862467993810122164757878392168096",
        290
      ],
      "q": [
        "+",
        "11000496885412178862467993810122164761274841763630",
        290
      ],
      "ellW": [
        "-",
        "19653530688507718558427894",
        576
      ],
      "uW": [
        "-",
        "19653530688507718558374836",
        576
      ],
      "ellN": [
        "+",
        "19653530664930352324885787",
        576
      ],
      "uN": [
        "+",
        "19653530664930352324938680",
        576
      ]
    },
    "selector_difference": [
      "110004968854121788624679938101221647",
      "5",
      "6",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "196535306",
        "8",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 148,
    "heads": {
      "p": [
        "+",
        "10765038233116049835910454517859322799816640672087",
        290
      ],
      "q": [
        "+",
        "10765038233116049835910454517859322795929946435861",
        290
      ],
      "ellW": [
        "-",
        "4825203237416624278017853620",
        578
      ],
      "uW": [
        "-",
        "4825203237416624278017764759",
        578
      ],
      "ellN": [
        "+",
        "4825203237440124853278343151",
        578
      ],
      "uN": [
        "+",
        "4825203237440124853278409270",
        578
      ]
    },
    "selector_difference": [
      "1076503823311604983591045451785932279",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48252032374",
        "4",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 149,
    "heads": {
      "p": [
        "+",
        "10196057941411445306966970305481541221047553715429",
        290
      ],
      "q": [
        "+",
        "10196057941411445306966970305481541222208958451439",
        290
      ],
      "ellW": [
        "-",
        "6842747835808812382065908398",
        578
      ],
      "uW": [
        "-",
        "6842747835808812382065791585",
        578
      ],
      "ellN": [
        "+",
        "6842747835785095727093446673",
        578
      ],
      "uN": [
        "+",
        "6842747835785095727093543146",
        578
      ]
    },
    "selector_difference": [
      "1019605794141144530696697030548154122",
      "1",
      "2",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "6842747835",
        "8",
        "7",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 150,
    "heads": {
      "p": [
        "+",
        "9620903157477126854777543672332265899631733078960",
        289
      ],
      "q": [
        "+",
        "9620903157477126854777543672332265895153472441279",
        289
      ],
      "ellW": [
        "-",
        "4838943102354515116649336857",
        578
      ],
      "uW": [
        "-",
        "4838943102354515116649211034",
        578
      ],
      "ellN": [
        "+",
        "4838943102378331111432240920",
        578
      ],
      "uN": [
        "+",
        "4838943102378331111432354065",
        578
      ]
    },
    "selector_difference": [
      "962090315747712685477754367233226589",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48389431023",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 151,
    "heads": {
      "p": [
        "+",
        "9384635656482114392517776864015188074188149695454",
        289
      ],
      "q": [
        "+",
        "9384635656482114392517776864015188078968346228456",
        289
      ],
      "ellW": [
        "+",
        "26790506868564853811455307",
        576
      ],
      "uW": [
        "+",
        "26790506868564853811569882",
        576
      ],
      "ellN": [
        "-",
        "26790506892137198614226332",
        576
      ],
      "uN": [
        "-",
        "26790506892137198614111688",
        576
      ]
    },
    "selector_difference": [
      "938463565648211439251777686401518807",
      "4",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "267905068",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "2"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 152,
    "heads": {
      "p": [
        "+",
        "9620977996147219824203743466551176881424950183078",
        289
      ],
      "q": [
        "+",
        "9620977996147219824203743466551176878979616222280",
        289
      ],
      "ellW": [
        "+",
        "4839577681067818310927867626",
        578
      ],
      "uW": [
        "+",
        "4839577681067818310927980770",
        578
      ],
      "ellN": [
        "-",
        "4839577681044376936026939545",
        578
      ],
      "uN": [
        "-",
        "4839577681044376936026813722",
        578
      ]
    },
    "selector_difference": [
      "96209779961472198242037434665511768",
      "8",
      "7",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48395776810",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 153,
    "heads": {
      "p": [
        "+",
        "10189684879374146470162480689112760524194395821512",
        290
      ],
      "q": [
        "+",
        "10189684879374146470162480689112760528295946371609",
        290
      ],
      "ellW": [
        "+",
        "6842822323349608287393986159",
        578
      ],
      "uW": [
        "+",
        "6842822323349608287394082874",
        578
      ],
      "ellN": [
        "-",
        "6842822323373312208298048981",
        578
      ],
      "uN": [
        "-",
        "6842822323373312208297931971",
        578
      ]
    },
    "selector_difference": [
      "1018968487937414647016248068911276052",
      "4",
      "8",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68428223233",
        "7",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "6"
      ]
    }
  },
  {
    "index": 154,
    "heads": {
      "p": [
        "+",
        "10764718534604407361191309114666350505373204652492",
        290
      ],
      "q": [
        "+",
        "10764718534604407361191309114666350501322778314412",
        290
      ],
      "ellW": [
        "+",
        "4827920592543026587825093378",
        578
      ],
      "uW": [
        "+",
        "4827920592543026587825159522",
        578
      ],
      "ellN": [
        "-",
        "4827920592519137814821112100",
        578
      ],
      "uN": [
        "-",
        "4827920592519137814821023214",
        578
      ]
    },
    "selector_difference": [
      "1076471853460440736119130911466635050",
      "5",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48279205925",
        "4",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "1"
      ]
    }
  },
  {
    "index": 155,
    "heads": {
      "p": [
        "+",
        "11000488679940584069875161443907056357165325155515",
        290
      ],
      "q": [
        "+",
        "11000488679940584069875161443907056361072483885226",
        290
      ],
      "ellW": [
        "-",
        "36543924557709657300701497",
        576
      ],
      "uW": [
        "-",
        "36543924557709657300648330",
        576
      ],
      "ellN": [
        "+",
        "36543924534099585357763058",
        576
      ],
      "uN": [
        "+",
        "36543924534099585357815920",
        576
      ]
    },
    "selector_difference": [
      "110004886799405840698751614439070563",
      "5",
      "6",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "365439245",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 156,
    "heads": {
      "p": [
        "+",
        "10764261860089708937832180146400874090240507869231",
        290
      ],
      "q": [
        "+",
        "10764261860089708937832180146400874088857925349357",
        290
      ],
      "ellW": [
        "-",
        "4831796936617757125134188745",
        578
      ],
      "uW": [
        "-",
        "4831796936617757125134099824",
        578
      ],
      "ellN": [
        "+",
        "4831796936641116001823619441",
        578
      ],
      "uN": [
        "+",
        "4831796936641116001823685622",
        578
      ]
    },
    "selector_difference": [
      "107642618600897089378321801464008740",
      "9",
      "8",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48317969366",
        "4",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 157,
    "heads": {
      "p": [
        "+",
        "10198283354948808592258423663336002016501032389813",
        290
      ],
      "q": [
        "+",
        "10198283354948808592258423663336002016860421934431",
        290
      ],
      "ellW": [
        "-",
        "6842621527624656256241796776",
        578
      ],
      "uW": [
        "-",
        "6842621527624656256241680032",
        578
      ],
      "ellN": [
        "+",
        "6842621527601033775617295030",
        578
      ],
      "uN": [
        "+",
        "6842621527601033775617391419",
        578
      ]
    },
    "selector_difference": [
      "10198283354948808592258423663336002016",
      "5",
      "8",
      11
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68426215276",
        "2",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "1"
      ]
    }
  },
  {
    "index": 158,
    "heads": {
      "p": [
        "+",
        "9622473579031111325084479841969221829509993544259",
        289
      ],
      "q": [
        "+",
        "9622473579031111325084479841969221825326870565196",
        289
      ],
      "ellW": [
        "-",
        "4852224323659589007796062844",
        578
      ],
      "uW": [
        "-",
        "4852224323659589007795937015",
        578
      ],
      "ellN": [
        "+",
        "4852224323683560684108340937",
        578
      ],
      "uN": [
        "+",
        "4852224323683560684108454052",
        578
      ]
    },
    "selector_difference": [
      "962247357903111132508447984196922182",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48522243236",
        "8",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "5"
      ]
    }
  },
  {
    "index": 159,
    "heads": {
      "p": [
        "+",
        "9384646404873249612862157396985609612795132544704",
        289
      ],
      "q": [
        "+",
        "9384646404873249612862157396985609617409138779580",
        289
      ],
      "ellW": [
        "+",
        "44340244816257687765107947",
        576
      ],
      "uW": [
        "+",
        "44340244816257687765222540",
        576
      ],
      "ellN": [
        "-",
        "44340244840011411119030621",
        576
      ],
      "uN": [
        "-",
        "44340244840011411118915915",
        576
      ]
    },
    "selector_difference": [
      "938464640487324961286215739698560961",
      "2",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "443402448",
        "4",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        2,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 160,
    "heads": {
      "p": [
        "+",
        "9623768504648877650846157770712183443865859228286",
        289
      ],
      "q": [
        "+",
        "9623768504648877650846157770712183440647058933426",
        289
      ],
      "ellW": [
        "+",
        "4863120881890770845225832006",
        578
      ],
      "uW": [
        "+",
        "4863120881890770845225945095",
        578
      ],
      "ellN": [
        "-",
        "4863120881867470895748249765",
        578
      ],
      "uN": [
        "-",
        "4863120881867470895748123931",
        578
      ]
    },
    "selector_difference": [
      "962376850464887765084615777071218344",
      "3",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48631208818",
        "9",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        1,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 161,
    "heads": {
      "p": [
        "+",
        "10188404171803402898179069314573968669465307860121",
        290
      ],
      "q": [
        "+",
        "10188404171803402898179069314573968670341008064584",
        290
      ],
      "ellW": [
        "+",
        "6842785913556105054598899196",
        578
      ],
      "uW": [
        "+",
        "6842785913556105054598995959",
        578
      ],
      "ellN": [
        "-",
        "6842785913579495266152031274",
        578
      ],
      "uN": [
        "-",
        "6842785913579495266151914225",
        578
      ]
    },
    "selector_difference": [
      "101884041718034028981790693145739686",
      "6",
      "7",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "68427859135",
        "7",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 162,
    "heads": {
      "p": [
        "+",
        "10760582973141172583703226477878300984410768526656",
        290
      ],
      "q": [
        "+",
        "10760582973141172583703226477878300982396352514045",
        290
      ],
      "ellW": [
        "+",
        "4862799618182380062296783148",
        578
      ],
      "uW": [
        "+",
        "4862799618182380062296849621",
        578
      ],
      "ellN": [
        "-",
        "4862799618158440500597793023",
        578
      ],
      "uN": [
        "-",
        "4862799618158440500597703820",
        578
      ]
    },
    "selector_difference": [
      "1076058297314117258370322647787830098",
      "4",
      "2",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48627996181",
        "8",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "2"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 163,
    "heads": {
      "p": [
        "+",
        "11000494349019813279757321966594995393000404564362",
        290
      ],
      "q": [
        "+",
        "11000494349019813279757321966594995397139143706894",
        290
      ],
      "ellW": [
        "-",
        "26071078198474282726409605",
        576
      ],
      "uW": [
        "-",
        "26071078198474282726356506",
        576
      ],
      "ellN": [
        "+",
        "26071078174395400361293501",
        576
      ],
      "uN": [
        "+",
        "26071078174395400361346383",
        576
      ]
    },
    "selector_difference": [
      "1100049434901981327975732196659499539",
      "3",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "260710781",
        "9",
        "7",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "8"
      ],
      "smaller_suffix_non9": [
        0,
        "4"
      ]
    }
  },
  {
    "index": 164,
    "heads": {
      "p": [
        "+",
        "10758860939212535530581211518359228441217782101312",
        290
      ],
      "q": [
        "+",
        "10758860939212535530581211518359228440944843638912",
        290
      ],
      "ellW": [
        "-",
        "4877175706365936261729917729",
        578
      ],
      "uW": [
        "-",
        "4877175706365936261729828394",
        578
      ],
      "ellN": [
        "+",
        "4877175706389460481352735136",
        578
      ],
      "uN": [
        "+",
        "4877175706389460481352801745",
        578
      ]
    },
    "selector_difference": [
      "1075886093921253553058121151835922844",
      "1",
      "0",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48771757063",
        "8",
        "6",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 165,
    "heads": {
      "p": [
        "+",
        "10192364465282230682177071355307825782716129087373",
        290
      ],
      "q": [
        "+",
        "10192364465282230682177071355307825784805411544319",
        290
      ],
      "ellW": [
        "-",
        "6842842878065818071003464512",
        578
      ],
      "uW": [
        "-",
        "6842842878065818071003347585",
        578
      ],
      "ellN": [
        "+",
        "6842842878042753854251108603",
        578
      ],
      "uN": [
        "+",
        "6842842878042753854251205217",
        578
      ]
    },
    "selector_difference": [
      "1019236446528223068217707135530782578",
      "2",
      "4",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68428428780",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "5"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 166,
    "heads": {
      "p": [
        "+",
        "9627355100103709002150400094966691760231335143959",
        289
      ],
      "q": [
        "+",
        "9627355100103709002150400094966691758508105037379",
        289
      ],
      "ellW": [
        "-",
        "4893045853209654163830338735",
        578
      ],
      "uW": [
        "-",
        "4893045853209654163830212887",
        578
      ],
      "ellN": [
        "+",
        "4893045853233027469605423012",
        578
      ],
      "uN": [
        "+",
        "4893045853233027469605536030",
        578
      ]
    },
    "selector_difference": [
      "96273551001037090021504000949666917",
      "6",
      "5",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "48930458532",
        "3",
        "0",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        1,
        "6"
      ]
    }
  },
  {
    "index": 167,
    "heads": {
      "p": [
        "+",
        "9384661097312724653963739252591743428491590057431",
        289
      ],
      "q": [
        "+",
        "9384661097312724653963739252591743431138465888999",
        289
      ],
      "ellW": [
        "-",
        "60599517913712985523753856",
        576
      ],
      "uW": [
        "-",
        "60599517913712985523639092",
        576
      ],
      "ellN": [
        "+",
        "60599517889590962177838599",
        576
      ],
      "uN": [
        "+",
        "60599517889590962177953208",
        576
      ]
    },
    "selector_difference": [
      "93846610973127246539637392525917434",
      "2",
      "3",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "60599517",
        "9",
        "8",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "1"
      ],
      "smaller_suffix_non9": [
        0,
        "8"
      ]
    }
  },
  {
    "index": 168,
    "heads": {
      "p": [
        "+",
        "9623373554791354017003352537924524779323504131855",
        289
      ],
      "q": [
        "+",
        "9623373554791354017003352537924524775481986677628",
        289
      ],
      "ellW": [
        "+",
        "4859802669594499411578437756",
        578
      ],
      "uW": [
        "+",
        "4859802669594499411578550853",
        578
      ],
      "ellN": [
        "-",
        "4859802669570086240885544142",
        578
      ],
      "uN": [
        "-",
        "4859802669570086240885418309",
        578
      ]
    },
    "selector_difference": [
      "962337355479135401700335253792452477",
      "9",
      "5",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "48598026695",
        "9",
        "7",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 169,
    "heads": {
      "p": [
        "+",
        "10204199370697731746948345832661500331741421065786",
        290
      ],
      "q": [
        "+",
        "10204199370697731746948345832661500336453926205039",
        290
      ],
      "ellW": [
        "+",
        "6842033283779161218662348561",
        578
      ],
      "uW": [
        "+",
        "6842033283779161218662444724",
        578
      ],
      "ellN": [
        "-",
        "6842033283803027644587535831",
        578
      ],
      "uN": [
        "-",
        "6842033283803027644587419271",
        578
      ]
    },
    "selector_difference": [
      "1020419937069773174694834583266150033",
      "1",
      "6",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "6842033283",
        "8",
        "7",
        17
      ],
      "larger_suffix_nonzero": [
        1,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 170,
    "heads": {
      "p": [
        "+",
        "10771606036220850392766345314289091049525368447963",
        290
      ],
      "q": [
        "+",
        "10771606036220850392766345314289091049238209314981",
        290
      ],
      "ellW": [
        "+",
        "4768697271763285573031392425",
        578
      ],
      "uW": [
        "+",
        "4768697271763285573031458015",
        578
      ],
      "ellN": [
        "-",
        "4768697271740341694933300318",
        578
      ],
      "uN": [
        "-",
        "4768697271740341694933211966",
        578
      ]
    },
    "selector_difference": [
      "10771606036220850392766345314289091049",
      "5",
      "2",
      11
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "47686972717",
        "6",
        "4",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 171,
    "heads": {
      "p": [
        "+",
        "11000499228327340872471345760064527518276075992877",
        290
      ],
      "q": [
        "+",
        "11000499228327340872471345760064527519244997154678",
        290
      ],
      "ellW": [
        "-",
        "10765628282043268272327006",
        576
      ],
      "uW": [
        "-",
        "10765628282043268272274007",
        576
      ],
      "ellN": [
        "+",
        "10765628259705300948125445",
        576
      ],
      "uN": [
        "+",
        "10765628259705300948178355",
        576
      ]
    },
    "selector_difference": [
      "1100049922832734087247134576006452751",
      "8",
      "9",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "107656282",
        "8",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "2"
      ],
      "smaller_suffix_non9": [
        1,
        "7"
      ]
    }
  },
  {
    "index": 172,
    "heads": {
      "p": [
        "+",
        "10771886282694620089438145822523352905835416166975",
        290
      ],
      "q": [
        "+",
        "10771886282694620089438145822523352901616770435357",
        290
      ],
      "ellW": [
        "-",
        "4766256871937554959477489075",
        578
      ],
      "uW": [
        "-",
        "4766256871937554959477400745",
        578
      ],
      "ellN": [
        "+",
        "4766256871959926481237677672",
        578
      ],
      "uN": [
        "+",
        "4766256871959926481237743239",
        578
      ]
    },
    "selector_difference": [
      "1077188628269462008943814582252335290",
      "5",
      "1",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "47662568719",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "9"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 173,
    "heads": {
      "p": [
        "+",
        "10215501648906298472570805065234170443632128342950",
        290
      ],
      "q": [
        "+",
        "10215501648906298472570805065234170447678858416254",
        290
      ],
      "ellW": [
        "-",
        "6839888918433929231131713348",
        578
      ],
      "uW": [
        "-",
        "6839888918433929231131597145",
        578
      ],
      "ellN": [
        "+",
        "6839888918410960080575792575",
        578
      ],
      "uN": [
        "+",
        "6839888918410960080575888302",
        578
      ]
    },
    "selector_difference": [
      "1021550164890629847257080506523417044",
      "3",
      "7",
      12
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "68398889184",
        "3",
        "1",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "0"
      ]
    }
  },
  {
    "index": 174,
    "heads": {
      "p": [
        "+",
        "9648289210112621493275757182357019087079763280298",
        289
      ],
      "q": [
        "+",
        "9648289210112621493275757182357019086139485656065",
        289
      ],
      "ellW": [
        "-",
        "5060531648632688559955862538",
        578
      ],
      "uW": [
        "-",
        "5060531648632688559955736640",
        578
      ],
      "ellN": [
        "+",
        "5060531648656824828385266133",
        578
      ],
      "uN": [
        "+",
        "5060531648656824828385378725",
        578
      ]
    },
    "selector_difference": [
      "964828921011262149327575718235701908",
      "7",
      "6",
      12
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "50605316486",
        "5",
        "3",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 175,
    "heads": {
      "p": [
        "+",
        "9387729849261651471701499968243086887358307194065",
        289
      ],
      "q": [
        "+",
        "9387729849261651471701499968243086891975466781532",
        289
      ],
      "ellW": [
        "-",
        "599489413854609784842302649",
        577
      ],
      "uW": [
        "-",
        "599489413854609784842186032",
        577
      ],
      "ellN": [
        "+",
        "599489413827488584640001382",
        577
      ],
      "uN": [
        "+",
        "599489413827488584640116468",
        577
      ]
    },
    "selector_difference": [
      "93877298492616514717014999682430868",
      "8",
      "9",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "5994894138",
        "5",
        "2",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "7"
      ]
    }
  },
  {
    "index": 176,
    "heads": {
      "p": [
        "+",
        "9525683053629748388226656521300693851896143012862",
        289
      ],
      "q": [
        "+",
        "9525683053629748388226656521300693844626180063250",
        289
      ],
      "ellW": [
        "+",
        "3866150861093381474280874614",
        578
      ],
      "uW": [
        "+",
        "3866150861093381474280989408",
        578
      ],
      "ellN": [
        "-",
        "3866150861055134111047682952",
        578
      ],
      "uN": [
        "-",
        "3866150861055134111047558146",
        578
      ]
    },
    "selector_difference": [
      "95256830536297483882266565213006938",
      "5",
      "4",
      13
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "38661508610",
        "9",
        "5",
        16
      ],
      "larger_suffix_nonzero": [
        0,
        "3"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 177,
    "heads": {
      "p": [
        "+",
        "9945292929392374095136525949852914549305266715835",
        289
      ],
      "q": [
        "+",
        "9945292929392374095136525949852914566084241775299",
        289
      ],
      "ellW": [
        "+",
        "6516475411293994056978240522",
        578
      ],
      "uW": [
        "+",
        "6516475411293994056978345502",
        578
      ],
      "ellN": [
        "-",
        "6516475411379646114039930999",
        578
      ],
      "uN": [
        "-",
        "6516475411379646114039807970",
        578
      ]
    },
    "selector_difference": [
      "99452929293923740951365259498529145",
      "4",
      "6",
      13
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "6516475411",
        "3",
        "2",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        1,
        "3"
      ]
    }
  },
  {
    "index": 178,
    "heads": {
      "p": [
        "+",
        "10514539916462298307977928152159972856988004608698",
        290
      ],
      "q": [
        "+",
        "10514539916462298307977928152159972793522500093193",
        290
      ],
      "ellW": [
        "+",
        "6273487059741421014492742724",
        578
      ],
      "uW": [
        "+",
        "6273487059741421014492824934",
        578
      ],
      "ellN": [
        "-",
        "6273487059363174330739329027",
        578
      ],
      "uN": [
        "-",
        "6273487059363174330739224822",
        578
      ]
    },
    "selector_difference": [
      "10514539916462298307977928152159972",
      "8",
      "7",
      14
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellW",
      "smaller_magnitude": "ellN",
      "first_difference": [
        "6273487059",
        "7",
        "3",
        17
      ],
      "larger_suffix_nonzero": [
        0,
        "4"
      ],
      "smaller_suffix_non9": [
        0,
        "6"
      ]
    }
  },
  {
    "index": 179,
    "heads": {
      "p": [
        "+",
        "10939652850774838277962783711054260429152318328140",
        290
      ],
      "q": [
        "+",
        "10939652850774838277962783711054260849235704662861",
        290
      ],
      "ellW": [
        "+",
        "2602841584294393289148206811",
        578
      ],
      "uW": [
        "+",
        "2602841584294393289148255793",
        578
      ],
      "ellN": [
        "-",
        "2602841587720786631577130993",
        578
      ],
      "uN": [
        "-",
        "2602841587720786631577060116",
        578
      ]
    },
    "selector_difference": [
      "10939652850774838277962783711054260",
      "4",
      "8",
      14
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uN",
      "smaller_magnitude": "uW",
      "first_difference": [
        "260284158",
        "7",
        "4",
        18
      ],
      "larger_suffix_nonzero": [
        0,
        "7"
      ],
      "smaller_suffix_non9": [
        0,
        "2"
      ]
    }
  },
  {
    "index": 180,
    "heads": {
      "p": [
        "+",
        "10939093965846511759100131781104322460071228807098",
        290
      ],
      "q": [
        "+",
        "10939093965846511759100131781104320097224179751996",
        290
      ],
      "ellW": [
        "-",
        "2614299391423320299640804271",
        578
      ],
      "uW": [
        "-",
        "2614299391423320299640733308",
        578
      ],
      "ellN": [
        "+",
        "2614299465005475756423270732",
        578
      ],
      "uN": [
        "+",
        "2614299465005475756423319700",
        578
      ]
    },
    "selector_difference": [
      "1093909396584651175910013178110432",
      "2",
      "0",
      15
    ],
    "alternative": "lower",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "ellN",
      "smaller_magnitude": "ellW",
      "first_difference": [
        "2614299",
        "4",
        "3",
        20
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        1,
        "1"
      ]
    }
  },
  {
    "index": 181,
    "heads": {
      "p": [
        "+",
        "395186288104533408594804857344858790800393591",
        285
      ],
      "q": [
        "+",
        "395186288104533408594805430495563837372489231",
        285
      ],
      "ellW": [
        "-",
        "8631077501676831657596711",
        575
      ],
      "uW": [
        "-",
        "8631077501676831657596628",
        575
      ],
      "ellN": [
        "+",
        "3533897459337559759987345",
        575
      ],
      "uN": [
        "+",
        "3533897459337559759987354",
        575
      ]
    },
    "selector_difference": [
      "39518628810453340859480",
      "4",
      "5",
      21
    ],
    "alternative": "upper",
    "margin": {
      "case": "mixed",
      "larger_magnitude": "uW",
      "smaller_magnitude": "uN",
      "first_difference": [
        "",
        "8",
        "3",
        24
      ],
      "larger_suffix_nonzero": [
        0,
        "6"
      ],
      "smaller_suffix_non9": [
        0,
        "5"
      ]
    }
  },
  {
    "index": 182,
    "heads": {
      "p": [
        "+",
        "244040763578317254934253816471586620429",
        279
      ],
      "q": [
        "+",
        "244040763578317254934253749424554870827",
        279
      ],
      "ellW": [
        "+",
        "2652668255627139062",
        569
      ],
      "uW": [
        "+",
        "2652668255627139062",
        569
      ],
      "ellN": [
        "+",
        "2538508624113224050",
        569
      ],
      "uN": [
        "+",
        "2538508624113224050",
        569
      ]
    },
    "selector_difference": [
      "244040763578317254934253",
      "8",
      "7",
      14
    ],
    "alternative": "lower",
    "margin": {
      "case": "two_positive",
      "fields": [
        "ellW",
        "ellN"
      ]
    }
  }
]
```

The named theorem below is the sole proof placeholder in this module.
-/
theorem derivative_decimal_separation :
    ∀ k : Fin 183,
      let A : ℤ := 10 ^ 240
      let B : ℤ := 10 ^ 550
      let endpoints := derivativeEndpointCandidates k
      let p := endpoints.1
      let q := endpoints.2.1
      let corners := derivativeCornerCandidates k
      let ellW := corners.1.1
      let uW := corners.1.2
      let ellN := corners.2.1
      let uN := corners.2.2
      let P := p / A
      let Q := q / A
      let LW := ellW / B
      let LN := ellN / B
      let UW := -((-uW) / B)
      let UN := -((-uN) / B)
      (Q < P ∧ 1 ≤ LW + LN) ∨ (P < Q ∧ UW + UN ≤ -1) := by
  set_option exponentiation.threshold 1024 in
  set_option maxRecDepth 4096 in
    decide

end Hilbert16.Certificate
