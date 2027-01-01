# Grouped least squares · Lean proofs v6

This directory contains all 51 Lean files in dependency order as listed in [verify.py](verify.py). The [Colab log](lean-check.txt) records two passes in the same CPU runtime. The first compiled 21 files from v4 and v5. The second compiled the 30 new files against those dependencies. The 278 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. All declarations below are in `GroupedSelection`.

## Rebuild

- [Run in Colab](https://colab.research.google.com/github/1222hxy/grouped-selection/blob/main/lean-v6/GroupedSelection-v6.ipynb) on a fresh CPU runtime and choose **Run all**. The notebook embeds the full source and downloads the toolchain and Mathlib.
- For a local build use Python 3.10+, Git and elan. Run `python -B verify.py` here or in the extracted v6 ZIP. The script clones Mathlib at tag v4.33.0, checks commit `db584cd6d46c92f209a44c0f1c829460d327499d`, downloads the cache, compiles each module with warnings treated as errors and checks the axiom reports. Leave assertions enabled.
- For an offline audit of the archived results, run `python -B verify_lean_v6.py` from the repository root. This checks hashes and evidence without compiling Lean.

## Where to start

| File | Entry point | Statement |
|---|---|---|
| [RegressionLimit.lean](RegressionLimit.lean) | `regression_limit`, `regression_closed_form` | For any fixed positive d and any sequence 1 ≤ κ(n) with κ(n)/n → 0, the worst relative excess times n/κ(n) tends to C_d for each of the three rules. For d ≥ 8 the constant has the explicit formula `candidate d`. |
| [RegressionLimit.lean](RegressionLimit.lean) | `regression_prescribed` | Exact distinct sampling with prescribed sizes, eventually at least n in every group and n/size → 0 in each group. |
| [ScalarRegression.lean](ScalarRegression.lean) | `scalar_regression_exact` | For every n ≥ 1 and real κ ≥ 1 the one-predictor no-intercept value with repetition is 2κ / (2n − 1 + √((2n − 1)² + 4κ(κ − 1))). Zero predictor entries are allowed when the column has positive squared norm. |
| [Directions.lean](Directions.lean) | `independent_surjective`, `independent_fit`, `independent_optimum` | Linear independence makes every tuple of fitted coordinates attainable by one coefficient vector. The selected fit minimizes training loss and the full-data optimum equals the sum of the group residuals. |
| [Omission.lean](Omission.lean) | `regression_reduction` | The sets of attainable lower bounds agree for raw regression with deterministic tie-breaking and normalized covered selection. |
| [GlobalSecond.lean](GlobalSecond.lean), [Uniform.lean](Uniform.lean), [Joint.lean](Joint.lean) | `second_order`, `uniform_remainder`, `joint_limit`, `correction_not_periodic` | Global second-order expansion, uniform finite-budget bounds, joint limit and a counterexample to exact 16-periodicity. |
| [Minimax.lean](Minimax.lean), [Uniqueness.lean](Uniqueness.lean) | `minimax_limit`, `main_theorem`, `extreme_unique` | Leading term and uniqueness for ordinary grouped means, with the explicit formula and uniqueness for d ≥ 8. |

## Model and proof route

[Regression.lean](Regression.lean) uses raw scalars s and responses y. Each group has positive squared norm X, and every s² is at most κX divided by the group size. `Block.make_block` supplies the full normal equation. `Block.training` and `Block.excess` expand both losses. `Block.normalize` divides squared lengths by their average and centers the transformed responses in residual units. [Realize.lean](Realize.lean) constructs actual data in the reverse direction.

[RawLines.lean](RawLines.lean) defines the worst value as the supremum of bounds b for which some data set of positive optimal loss forces every legal tally to incur relative excess at least b. Each selected occurrence has unit weight. The response array passed to the tie rule masks every unselected entry. The design and counts are visible. For independent directions each scalar s is nonzero. The direction vectors enter through the coordinates θᵢ = vᵢᵀβ. The scalar theorem separately allows zeros.

| Rule | Budget | Group sizes |
|---|---|---|
| `repeatRows` | Exactly n selections, repeats permitted | Any positive sizes |
| `distinct` | Exactly n distinct indices | Every size ≥ n |
| `atMost` | Between 1 and n distinct indices | Any positive sizes |

The lower construction uses binary populations and rounded frequencies. For repetition, a single balanced pair works for all sufficiently large counts. For distinct indices, [Central.lean](Central.lean) rounds fractional selections, [CompleteSubset.lean](CompleteSubset.lean) combines the central and tail selections, and [Barrier.lean](Barrier.lean) passes to the limiting allocation. The proof of [Avoid.lean](Avoid.lean) uses finite counting to exclude incomplete selections. These proofs concern the stated values and limits. General dependent designs and exact distinct selection with arbitrary capacities remain open in the paper.

The PDF describes the earlier v4 archive. The repository's v6 proof files and log are a later supplement. The axiom checks concern the formal statements and do not constitute independent peer review.
