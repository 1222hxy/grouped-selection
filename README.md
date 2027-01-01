# Sharp constants for data selection in grouped least squares

**Haokun Yang** · Beijing Normal-Hong Kong Baptist University · [Email](mailto:w630034106@mail.bnbu.edu.cn)

Research preprint · January 2027 · v1.0.1 · [English PDF](grouped-selection-preprint.pdf) · [中文导读](guide-zh.md) · [Lean 4 archive](grouped-selection-lean-v4.zip)

## Results

A selector observes all real responses and chooses exactly n rows, allowing repetitions. For any fixed positive number of groups, the scaled worst relative excess loss converges. For eight or more groups the paper gives its exact limit, characterizes the unique worst parameters in the continuous model and derives a second-order expansion. In eight groups the first two coefficients are 1921/1098 and 4649341/401868. See the paper for hypotheses on weighted rows and sampling without replacement.

## What the evidence covers

| Evidence | Scope |
|---|---|
| Lean 4.33.0, archive v4 | 14 source files and 124 recorded axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. No `sorry`. |
| Python | Rational constants, exact dynamic programming for specific binary instances at budgets 80, 160 and 320, and 2,088 scalar examples with numerical comparisons. |
| Analytic proofs awaiting independent review | Global second-order upper bound, uniform finite-budget upper bound, budget reservation, κ-bounded independent lines, selection without replacement and the scalar finite formula. |

The entry points in the GroupedSelection namespace have different scopes.

- `minimax_limit` and `main_theorem` prove the fixed-dimension limit and the explicit formula for at least eight groups.
- `extreme_unique` gives uniqueness of continuous worst-case parameters for at least eight groups.
- `second_lower` gives a general second-order lower bound. `uniform_lower_mem` gives the finite-budget lower bound.
- `sample_limit` proves a two-sided expansion for one specified binary count model. `coeff_eight` verifies the constants.
- `stable_choice` gives a choice between adjacent active counts conditional on convergence to the symmetric point. This leaves the localization and global rounding argument to the paper.

## Reproduce

From the extracted release directory, run the following with Python 3.10+ and assertions enabled.

~~~sh
python -B check.py
python -B verify_lean.py
~~~

Compare [the arithmetic output](check-output.txt) and [the archive audit](lean-audit.txt). The latter reads the supplied logs and LF-normalized SHA-256 hashes. To compile Lean again, extract the Lean ZIP and follow its README using verify.py or its Colab notebook. Network access is required for that rebuild.

Run the following three times in [tex](tex/) with a TeX distribution providing newtx, TikZ, microtype, fancyhdr, titlesec, mathtools, booktabs and hyperref.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

[Prior work by Borodow](https://arxiv.org/abs/2611.28169v2) gives the grouped model, a reduction and earlier bounds.

## Disclosure, citation and rights

OpenAI tools assisted with mathematical derivations, literature searches, programming, checks and drafting. This preprint has not undergone independent peer review. No priority or journal acceptance is claimed.

Please cite Haokun Yang, the title above, January 2027, version 1.0.1, and the [versioned release](https://github.com/1222hxy/grouped-selection/releases/tag/v1.0.1). The author's original code and formal proof code are [MIT licensed](LICENSE-CODE). The paper, figures and reading guides are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [rights by file type](RIGHTS.md).

The [SHA-256 manifest](SHA256SUMS) covers every delivered file except the manifest itself. From the extracted directory run `python -B verify_files.py` or `sha256sum -c SHA256SUMS`.

Version 1.0.1 updates licensing and release documentation only. The PDFs, proofs, code and results are unchanged from v1.0.0.
