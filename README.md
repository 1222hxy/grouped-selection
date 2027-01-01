<div align="center">

# Sharp constants for data selection in grouped least squares

**Haokun Yang** · Beijing Normal-Hong Kong Baptist University · [`w630034106@mail.bnbu.edu.cn`](mailto:w630034106@mail.bnbu.edu.cn)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25867590.svg)](https://doi.org/10.5281/zenodo.25867590)
[![Concept DOI](https://img.shields.io/badge/All%20Versions-10.5281%2Fzenodo.25867589-222222)](https://doi.org/10.5281/zenodo.25867589)
[![Lean 4.33.0](https://img.shields.io/badge/Lean%204.33.0-0%20sorry%20%7C%2014%20files-111111)](grouped-selection-lean-v4.zip)
[![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-444444)](https://creativecommons.org/licenses/by/4.0/)
[![Code: MIT](https://img.shields.io/badge/Code%20%26%20Lean-MIT-111111)](LICENSE-CODE)

[📄 English Preprint (PDF)](grouped-selection-preprint.pdf) ·
[🇨🇳 中文导读](guide-zh.md) ·
[🏛️ Zenodo Record](https://zenodo.org/records/25867590) ·
[📦 Lean 4 Archive (v4)](grouped-selection-lean-v4.zip) ·
[🔗 Companion Preprint: Normality Cost](https://doi.org/10.5281/zenodo.25867690)

</div>

---

![Grouped Least-Squares Data Selection Highlights](assets/grouped-selection-highlights.png)

*Programmatically generated from exact rational formulas and DP witnesses: (A) eight-group minimax envelope and exact peak inside Borodow's prior interval; (B) the approach of $d(C_d - 27d/128)$ to a mod-16 pattern; (C) second-order convergence at $d = 8$.*

## Overview

A selector observes all real responses across $d$ groups and chooses **exactly $n$ rows** (with repetition allowed) to train an unweighted least-squares group-mean predictor. Let $A_d(n)$ denote the worst-case relative excess loss evaluated on the full dataset.

Building on [Hanneke et al. (COLT 2025)](https://proceedings.mlr.press/v291/hanneke25a.html) and [Borodow (arXiv:2611.28169v2)](https://arxiv.org/abs/2611.28169v2) — who established $27d/128 \le \liminf nA_d(n) \le \limsup nA_d(n) \le 27d/128 + 13/24$ — this preprint proves that the scaled limit exists for every fixed $d \ge 1$ and determines its **exact value for all $d \ge 8$**:

$$
j = \left\lfloor \frac{9d-1}{16} \right\rfloor, \qquad
a = \frac{3j^2 + 3j + 1}{4j + 2}, \qquad
C_d = \lim_{n \to \infty} n A_d(n) = a - \frac{2j^2}{d} + \frac{j^3}{da}.
$$

### Headline Results

- **Exact leading constant & uniqueness ($d \ge 8$):** Unequal group frequencies, unequal sizes, and arbitrary real labels cannot exceed the symmetric worst case; the continuous maximizing parameters are unique ($x_i = a$, $w_i = 1/d$). The leading coefficient of the correction depends on $d\bmod 16$. With $\beta_d=j+1/2-9d/16$, we have
  $d(C_d-27d/128)=\frac12-\frac23\beta_d^2+O(d^{-1}).$
  The term $\frac12-\frac23\beta_d^2$ has period 16. The exact left-hand side differs at $d=8$ and $d=24$, where it equals $545/1098$ and $4919/9846$, respectively.
- **Second-order expansion (fixed $d \ge 8$):** For eight groups,
  $$A_8(n) = \frac{1921}{1098\,n} + \frac{4649341}{401868\,n^2} + o(n^{-2}) \approx \frac{1.749545}{n} + \frac{11.569324}{n^2} + o(n^{-2}).$$
- **Uniform finite-budget remainder ($d \ge 8,\ n \ge 100d$):**
  $$\left(\frac{27}{128}\right)^2 \frac{d^2}{n^2} \;\le\; A_d(n) - \frac{C_d}{n} \;\le\; 6\,\frac{d^2}{n^2}.$$
- **Within-group leverage & sampling without replacement:** On independent directions whose squared row lengths are at most $\kappa_n = o(n)$ times their group mean (with or without replacement), $\lim_{n\to\infty}(n/\kappa_n) A_{d,\kappa_n}(n) = C_d$.
- **Exact finite 1D regression formula (all $n \ge 1,\ \kappa \ge 1$):**
  $$A_{1,\kappa}(n) = \frac{2\kappa}{2n - 1 + \sqrt{(2n-1)^2 + 4\kappa(\kappa-1)}},$$
  generalizing the scalar mean constant $1/(2n-1)$ at $\kappa = 1$.

---

## Verification & Evidence Scope

We strictly separate machine-verified theorems from supplementary calculations and paper proofs:

| Evidence Layer | Scope & Status |
| :--- | :--- |
| **Lean 4.33.0 (`v4` archive)** | **14 files, 124 axiom reports**, using only `[propext, Classical.choice, Quot.sound]`, **0 `sorry`**. Verifies `minimax_limit`, `main_theorem` ($d \ge 8$), `extreme_unique`, `second_lower`, `uniform_lower_mem`, `sample_limit`, `coeff_eight`, and `stable_choice`. |
| **Python (`check.py`)** | Exact rational constants, exact DP for shifted symmetric binary instances ($d = 8,\ n = 80, 160, 320$), and 2,088 finite scalar regression tests. |
| **Analytic proofs (awaiting independent review)** | Global second-order upper bound, uniform finite-budget upper bound, budget reservation, $\kappa$-bounded independent lines, selection without replacement, and the exact finite scalar formula. |

<details>
<summary><b>Click to view all 8 Lean 4 entry points (<code>GroupedSelection</code> namespace)</b></summary>

| Entry Point | File | Formalized Statement |
| :--- | :--- | :--- |
| `minimax_limit` | `Minimax.lean` | $N \cdot \mathrm{supInf}(\mathrm{dataFamily}\ d\ N) \to \mathrm{supInf}(\mathrm{continuousFamily}\ d)$ for every fixed $d \ge 1$ |
| `main_theorem` | `Minimax.lean` | Exact closed-form limit $C_d$ for every fixed $d \ge 8$ |
| `extreme_unique` | `Uniqueness.lean` | Unique continuous worst-case parameters ($x_i = a,\ w_i = 1/d$) for $d \ge 8$ |
| `second_lower` | `Witness.lean` | General finite-sample second-order lower bound $B_d^{\mathrm{fin}} - \varepsilon$ for $d \ge 4$ |
| `uniform_lower_mem` | `Witness.lean` | Explicit finite lower witness $C_d/N + (27/128)^2(d/N)^2$ for $d \ge 8,\ N \ge d$ |
| `sample_limit` | `SharpExample.lean` | Complete two-sided second-order expansion for the specified shifted binary count model |
| `coeff_eight` | `Second.lean` | Exact rational constants $\delta_8 = 1471/549$ and $B_8 = 4649341/401868$ |
| `stable_choice` | `Stable.lean` | Adjacent active-count subset selection under convergence to the symmetric point |

</details>

---

## Reproducibility

Requires **Python 3.10+** (standard library only; keep assertions enabled, do not use `-O`).

```sh
# Verify exact arithmetic, DP witnesses, and scalar checks
python -B check.py

# Audit Lean v4 LF-normalized SHA-256 hashes, axiom reports, and zero forbidden tokens
python -B verify_lean.py

# Verify integrity of every delivered file against SHA256SUMS
python -B verify_files.py
```

- **Rebuild Lean 4 proofs from scratch:** Extract [`grouped-selection-lean-v4.zip`](grouped-selection-lean-v4.zip) and run `python verify.py` (requires `elan`/Git/network, pins Lean `4.33.0` & Mathlib `db584cd6`), or run `GroupedSelection-v4.ipynb` on Google Colab CPU.
- **Rebuild the PDF:** Run three passes in [`tex/`](tex/):
  ```sh
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
  ```

---

## Citation

```bibtex
@misc{yang2027grouped,
  author       = {Yang, Haokun},
  title        = {Sharp constants for data selection in grouped least squares},
  year         = {2027},
  month        = jan,
  publisher    = {Zenodo},
  version      = {1.0.1},
  doi          = {10.5281/zenodo.25867590},
  url          = {https://doi.org/10.5281/zenodo.25867590}
}
```

---

## Disclosure & Licensing

- **AI-assisted research disclosure:** OpenAI tools assisted with mathematical derivations, literature searches, Lean formalization, programming, checks, and drafting. This preprint has not undergone independent peer review; no claim of journal acceptance or exhaustive priority is made.
- **Rights:** Copyright © 2027 Haokun Yang. The paper, figures, LaTeX text, and reading guides are licensed under **[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)**. Original code, verification scripts, and Lean 4 proofs are licensed under the **[MIT License](LICENSE-CODE)**. See [`RIGHTS.md`](RIGHTS.md) for file-level details.
- **Companion preprint:** *The price of normality in finite-support minimax decoding* — [Zenodo DOI `10.5281/zenodo.25867690`](https://doi.org/10.5281/zenodo.25867690) · [GitHub](https://github.com/1222hxy/normality-cost).
