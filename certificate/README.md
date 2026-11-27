# Exact Integer Certificates for the 367-Root Exponential Template

This directory provides standalone, zero-dependency Python verifiers and exact dyadic rational data for the 49-term exponential template $H_{49}(z)$ used in Theorem 2.7 and Section 3 of the paper:

$$H_{49}(z) = \Phi(z) - \Phi(-z), \qquad \Phi(z) = e^{az}\Bigl(\gamma + \sum_{i=1}^{49} \alpha_i e^{-\beta_i e^z}\Bigr).$$

Each witness certifies 183 pairwise disjoint intervals $[u_k, v_k] \subset (0, 22)$ on which $H_{49}(u_k)\,H_{49}(v_k) < 0$ and $H'_{49}$ has constant nonzero sign throughout $[u_k, v_k]$, together with $H'_{49}(0) < 0$. By odd symmetry of $H_{49}$, this yields at least $2 \cdot 183 + 1 = 367$ pairwise distinct simple real zeros in $(-22, 22)$.

## Quick Verification (Python 3.9+ standard library only)

Verify the exact 960-bit witness used in both the paper (Appendix A) and the Lean 4 formalization (`lean/Paper/Certificate/WitnessData.lean`):

```bash
python3 -I -B candidate/verify_template.py candidate/hilbert16_367_roots.json
```

Expected output:

```text
Verified 183 distinct simple positive roots in (0,22).
Sign of H'(0): -1. Odd symmetry gives at least 367 distinct simple roots.
```

Run the full reproduction script, which checks exact consistency between `candidate/hilbert16_367_roots.json` and `lean/Paper/Certificate/WitnessData.lean`, verifies historical `v1`/`v2` witnesses, and replays the 960-bit checker on both the project witness and the converted `v2` witness:

```bash
python3 -I -B reproduce.py
```

Expected final line:

```text
All integer replays, exact comparisons and Lean data comparisons passed.
```

## Directory Contents

| Path | Description |
| :--- | :--- |
| `candidate/hilbert16_367_roots.json` | Exact dyadic rational data ($a$, $\gamma = 2^{-360}$, 49 pairs $(\alpha_i, \beta_i)$, and 183 brackets $[u_k, u_k + 2^{-82}]$) matching Appendix A of the paper and `lean/Paper/Certificate/WitnessData.lean`. |
| `candidate/verify_template.py` | Standalone exact-integer interval-arithmetic checker (precision $2^{-960}$, outward rounding, range reduction, and repeated squaring). |
| `lean/Paper/Certificate/WitnessData.lean` | Copy of the Lean witness literal file kept here for `reproduce.py` consistency checks (byte-identical to `../lean/Paper/Certificate/WitnessData.lean`). |
| `lean/AuditRoots.lean` | Standalone axiom audit script for `Hilbert16.root_certification` and its certificate prerequisites. |
| `v1/`, `v2/` | Earlier independent 320-bit / 128-bit certificate witnesses and their exact Python verifiers. |
| `evidence/comparison.json` | Exact rational cross-comparison between the `v1`, `v2`, and Lean candidate witnesses checked by `reproduce.py`. |
| `reproduce.py` | End-to-end offline reproduction and cross-check script. |
