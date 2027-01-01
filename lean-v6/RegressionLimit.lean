import Directions
noncomputable section
namespace GroupedSelection
open Filter Topology
variable {d : ℕ} {κ : ℕ → ℝ}

/-- Tie-breaking may depend on the budget. Missing responses are masked.
The size restriction for exact distinct selection is part of Rule.admitSize. -/
theorem regression_limit (hd : 0 < d) (T : ℕ → Tie d) (r : Rule)
    (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * sSup (regressionBounds (T n) r n (κ n)))
      atTop (𝓝 (continuum d)) := by
  simp only [regression_reduction hd]
  cases r with
  | repeatRows => exact leverage_limit hd hk kl
  | distinct => exact distinct_limit hd hk kl
  | atMost => exact at_most_limit hd hk kl

theorem regression_prescribed (hd : 0 < d) (T : ℕ → Tie d)
    (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0))
    {m : ℕ → Fin d → ℕ} (dense : DenseSizes d m) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n *
      sSup (regressionBounds (T n) .distinct n (κ n) (fun s => s = m n)))
      atTop (𝓝 (continuum d)) := by
  simp only [regression_reduction hd]
  exact prescribed_limit hd hk kl dense

theorem regression_closed_form (hd : 8 ≤ d) (T : ℕ → Tie d) (r : Rule)
    (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * sSup (regressionBounds (T n) r n (κ n)))
      atTop (𝓝 (candidate d)) := by
  rw [← show continuum d = candidate d from (paper_max_eight hd).csSup_eq]
  exact regression_limit (by omega) T r hk kl

end GroupedSelection
end
