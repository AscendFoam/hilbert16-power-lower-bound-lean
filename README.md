# A Power Lower Bound for the Hilbert Numbers of Planar Polynomial Vector Fields — Lean 4 Formalization

Lean 4 / Mathlib formalization and exact integer certificates accompanying the paper:

> **A power lower bound for the Hilbert numbers of planar polynomial vector fields**  
> Jihao Liu, Chaoyang Qin, and Xiaoming Sun  
> Preprint: [arXiv:2611.37789](https://arxiv.org/abs/2611.37789) (`math.DS`, `math.CA`)

---

## Main Result

We formally prove (`hilbert16_power_lower_bound : Hilbert16Target.MainClaim`) that for every integer degree $D \ge 343$, there exists a real planar autonomous polynomial vector field $X = (X_1, X_2)$ with $\max(\deg X_1, \deg X_2) \le D$ possessing $k = 367^j$ ($j \ge 1$) pairwise distinct, isolated hyperbolic limit cycles satisfying

$$k > \left(\frac{D}{343}\right)^{\beta^*} \ge \left(\frac{D}{343}\right)^{555251/250000}, \qquad \beta^* = \frac{2 \log 367}{\log\bigl(101 + \sqrt{10593}\bigr)} = 2.22100475\ldots > 2.221004.$$

In particular, the Hilbert number $H(D)$ satisfies $H(D) = \Omega\bigl(D^{2.221004}\bigr)$.

---

## Verification Status

A complete clean local rebuild and axiom audit of the exact sources in `lean/` (recorded in [`docs/verification-status.json`](docs/verification-status.json)) passed with:

- **Toolchain**: `leanprover/lean4:v4.34.1` with Mathlib pinned in `lean/lake-manifest.json` (`d13f23b723b8a846827a245b89c10fc7d3f11612`).
- **Build**: All **2,022 / 2,022** project Lean modules compiled with **0 errors** (including all 732 derivative arithmetic chunks and 183 row assemblies).
- **Public & Per-Declaration Axiom Audit**: `hilbert16_power_lower_bound : Hilbert16Target.MainClaim` and all **54,237** project declarations depend exclusively on Lean 4's three standard axioms:
  - `propext`
  - `Classical.choice`
  - `Quot.sound`
- **No Unchecked Shortcuts**: Zero `sorry`, `admit`, `sorryAx`, `native_decide`, `Lean.ofReduceBool`, or custom axioms anywhere in the 2,023 `.lean` source files. The arithmetic replay tactic in `lean/Paper/Certificate/ArithmeticReplay/Construct.lean` only proposes integer quotient/remainder witnesses inside `meta` code and constructs ordinary proof terms checked in full by the Lean kernel.
- **Exact Integer Certificate**: The 49-pair, 367-root dyadic exponential template in `certificate/candidate/hilbert16_367_roots.json` is independently verified in pure Python integer arithmetic (`certificate/candidate/verify_template.py`) as well as replayed inside Lean.

---

## Repository Structure

| Path | Description |
| :--- | :--- |
| `lean/` | Complete Lean 4 project (`2,022` modules): frozen target definitions (`Hilbert16/Target.lean`), quantitative finite witness (`Hilbert16/Paper/FiniteWitnesses.lean`), exponent lower bound (`Hilbert16/Paper/Exponent.lean`), asymptotic main theorem (`Hilbert16/Main.lean`), and top-level entry point (`Solution.lean`). |
| `verification/` | Independent verification scripts (`verify.py`, `scan_lean.py`, `AuditMain.lean`), frozen target configuration (`final-gate.json`), and per-file SHA-256 manifests (`source-manifest.json`, `snapshot-manifest.json`). |
| `certificate/` | Standalone exact-integer verification suite for the 367-root exponential template (`candidate/hilbert16_367_roots.json`, `candidate/verify_template.py`, `reproduce.py`, and historical v1/v2 witness cross-checks). *(A duplicate copy of `certificate/lean/` is omitted to avoid redundancy; all 1,183 Lean certificate modules live directly in `lean/`, while `certificate/lean/Paper/Certificate/WitnessData.lean` is kept so `reproduce.py` runs unmodified.)* |
| `docs/paper/` | Accompanying manuscript ([`main.pdf`](docs/paper/main.pdf) and [`main.tex`](docs/paper/main.tex)). |
| `docs/proof-map.md` | Detailed statement-by-statement map from the paper to exact Lean declarations and file/line locations. |
| `docs/verification-status.json` | Machine-readable record of the full Lean 4 build and 54,237-declaration axiom audit. |
| `reference/Challenge.lean.txt` | Frozen target specification (`Hilbert16Target.MainClaim`). |

---

## Reproduction Instructions

### 1. Fast Offline Checks (Python 3.9+ standard library only, no Lean required)

```bash
# Verify SHA-256 of all 2,022 Lean modules and the frozen target definition
python3 verification/verify.py --sources-only

# Lexical scan for sorry / admit / native_decide / ofReduceBool / axiom
python3 -B verification/scan_lean.py

# Independently verify the 367-root 960-bit exact integer certificate
python3 -I -B certificate/candidate/verify_template.py certificate/candidate/hilbert16_367_roots.json

# Run full cross-witness certificate reproduction and Lean data consistency checks
python3 -I -B certificate/reproduce.py
```

### 2. Full Lean 4 Kernel Build & Axiom Audit

Requires [`elan`](https://github.com/leanprover/elan) (the project pins `leanprover/lean4:v4.34.1`) and internet access on the first run to download prebuilt Mathlib `.olean` cache files. Note that replaying all 183 high-precision derivative arithmetic rows requires substantial RAM (recommended: 32 GB+ for parallel builds, or pass `-j` limits via `lake`).

```bash
# Fetch pinned Mathlib dependencies and prebuilt cache
(cd lean && lake exe cache get)

# Build the main theorem (+Solution) and audit its axioms
python3 verification/verify.py --main-only

# Or build all 2,022 modules and run the per-declaration axiom audit across all 54,237 declarations
python3 verification/verify.py
```

To inspect the axioms of the main theorem directly after building:

```bash
(cd lean && lake env lean ../verification/AuditMain.lean)
```

---

## Author Contributions

Chaoyang Qin and Xiaoming Sun developed the mathematical construction and proofs. Jihao Liu carried out the Lean 4 formalization and wrote the manuscript. All authors reviewed and approved the final version.

## AI-Assistance Disclosure

GPT-6.1-sol assisted in exploring and developing the main mathematical results and arguments of the paper, and the SHEAF system assisted in producing the accompanying Lean 4 formalization. The authors take full responsibility for the mathematical correctness and the final text of the manuscript.

## Acknowledgements

The authors thank Ruochuan Liu for his constant support and encouragement. The work was partially supported by the National Key R&D Program of China #2024YFA1014400.

## Citation

```bibtex
@misc{LiuQinSun2026Hilbert16,
  author        = {Jihao Liu and Chaoyang Qin and Xiaoming Sun},
  title         = {A power lower bound for the Hilbert numbers of planar polynomial vector fields},
  year          = {2026},
  eprint        = {2611.37789},
  archivePrefix = {arXiv},
  primaryClass  = {math.DS},
  url           = {https://arxiv.org/abs/2611.37789}
}
```

## License

This project is licensed under the [Apache License 2.0](LICENSE).
