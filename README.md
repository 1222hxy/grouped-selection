<div align="center">

# Sharp constants for data selection in grouped least squares

**Haokun Yang** · Beijing Normal-Hong Kong Baptist University · [`w630034106@mail.bnbu.edu.cn`](mailto:w630034106@mail.bnbu.edu.cn)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25867590.svg)](https://doi.org/10.5281/zenodo.25867590)
[![Concept DOI](https://img.shields.io/badge/All%20Versions-10.5281%2Fzenodo.25867589-222222)](https://doi.org/10.5281/zenodo.25867589)
[![Lean 4.33.0](https://img.shields.io/badge/Lean%204.33.0-0%20sorry%20%7C%2051%20files-111111)](grouped-selection-lean-v6.zip)
[![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-444444)](https://creativecommons.org/licenses/by/4.0/)
[![Code: MIT](https://img.shields.io/badge/Code%20%26%20Lean-MIT-111111)](LICENSE-CODE)

[📄 Revised preprint · 2 January 2027 (PDF)](grouped-selection-preprint.pdf) ·
[🇨🇳 中文导读](guide-zh.md) ·
[🏛️ Zenodo Record](https://zenodo.org/records/25867590) ·
[📦 Lean 4 Archive (v6)](grouped-selection-lean-v6.zip) ·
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
- **Within-group leverage & sampling without replacement:** On independent directions whose squared row lengths are at most $\kappa_n = o(n)$ times their group mean (with repetition, or with distinct indices under the size conditions below), $\lim_{n\to\infty}(n/\kappa_n) A_{d,\kappa_n}(n) = C_d$.
  For exactly $n$ distinct indices each group has size at least $n$. The same limit holds for prescribed sizes with $\min_i N_i/n\to\infty$, or for one to $n$ distinct rows with arbitrary positive sizes.
- **Exact finite 1D regression formula (all $n \ge 1,\ \kappa \ge 1$):**
  $$A_{1,\kappa}(n) = \frac{2\kappa}{2n - 1 + \sqrt{(2n-1)^2 + 4\kappa(\kappa-1)}},$$
  generalizing the scalar mean constant $1/(2n-1)$ at $\kappa = 1$.

---

## Verification and evidence

[Browse the Lean sources](lean-v6/) · [Read the Colab log](lean-v6/lean-check.txt) · [Run in Colab](https://colab.research.google.com/github/1222hxy/grouped-selection/blob/main/lean-v6/GroupedSelection-v6.ipynb)

The v6 archive contains **51 Lean files and 278 axiom reports**. All files passed Lean 4.33.0 on Colab CPU with warnings treated as errors. The reports list only `propext`, `Classical.choice` and `Quot.sound`. Page 16 of the [revised preprint](grouped-selection-preprint.pdf#page=16) links the results to 15 Lean declarations. The [original preprint](https://github.com/1222hxy/grouped-selection/blob/v1.0.1/grouped-selection-preprint.pdf) described the [v4 archive](grouped-selection-lean-v4.zip). References to the earlier PDF in the v6 proof package concern that original edition.

| Result | Lean entry points |
|---|---|
| Leading limit and exact formula for ordinary means | [`minimax_limit`, `main_theorem`](lean-v6/Minimax.lean), [`extreme_unique`](lean-v6/Uniqueness.lean) |
| Global second-order expansion for fixed d ≥ 8 | [`second_order`, `second_order_eight`](lean-v6/GlobalSecond.lean) |
| Budget reservation and uniform remainder | [`reserved_budget`](lean-v6/Reserved.lean), [`uniform_remainder`](lean-v6/Uniform.lean) |
| Joint limit and the failure of exact periodicity | [`joint_limit`, `correction_not_periodic`](lean-v6/Joint.lean) |
| Independent directions, training and full-data optima | [`independent_surjective`, `independent_fit`, `independent_optimum`](lean-v6/Directions.lean) |
| Omitted groups under deterministic tie-breaking | [`regression_reduction`](lean-v6/Omission.lean) |
| Bounded leverage with and without replacement | [`regression_limit`, `regression_prescribed`, `regression_closed_form`](lean-v6/RegressionLimit.lean) |
| Exact finite scalar regression with repetition | [`scalar_regression_exact`](lean-v6/ScalarRegression.lean) |

The [model definitions](lean-v6/RawLines.lean) use raw responses, nonzero row multipliers within each independent direction and positive total optimal loss. An omitted group's prediction can depend on the design, the selection counts and the observed responses. The scalar theorem also allows zero predictor entries if the column has positive squared norm.

The [Python checks](check.py) cover exact rational constants, dynamic programming for shifted symmetric binary examples and 2,088 finite scalar regression tests. The formal results concern the specified models. Exact distinct selection with arbitrary capacities and general dependent designs remain open.

---

## Reproducibility

Requires **Python 3.10+** (standard library only; keep assertions enabled, do not use `-O`).

```sh
# Verify exact arithmetic, DP witnesses, and scalar checks
python -B check.py

# Audit v6 sources, embedded notebook, axiom reports and recorded hashes
python -B verify_lean_v6.py

# Check the historical v4 archive
python -B verify_lean.py

# Verify integrity of every delivered file against SHA256SUMS
python -B verify_files.py
```

- **Rebuild Lean 4 proofs from scratch:** Extract [`grouped-selection-lean-v6.zip`](grouped-selection-lean-v6.zip) and run `python verify.py` (requires `elan`/Git/network, pins Lean `4.33.0` & Mathlib `db584cd6`), or run `GroupedSelection-v6.ipynb` on Google Colab CPU.
- **Rebuild the PDF:** Run three passes in [`tex/`](tex/):
  ```sh
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
  ```

---

## Citation

The DOI below identifies the archived v1.0.1 release. To cite the revised PDF, include the revision date (2 January 2027) and the Git commit for the copy used.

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
