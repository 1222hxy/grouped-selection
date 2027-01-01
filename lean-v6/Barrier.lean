import CompactProfiles
noncomputable section
namespace GroupedSelection
open Filter Topology Finset
set_option maxHeartbeats 1500000
variable {d : ℕ}

structure Ready (d N : ℕ) (κ δ η : ℝ) where
  pop : Design d κ
  stats : ∀ i, Stats (pop.rows i) N δ
  prof : ∀ i, Profile (stats i) η

def Barrier (r : Rule) (N : ℕ) {κ : ℝ} (D : Design d κ) (a : ℝ) :=
  (∀ i, r.admitSize N (D.size i)) ∧ ∃ b, a < (N:ℝ)/κ*b ∧ Hard r N D b

lemma Barrier.test {N : ℕ} {κ a : ℝ} {D : Design d κ} {r : Rule} (ne : r ≠ .repeatRows)
    (hk : 1 ≤ κ) (h : Barrier r N D a) (m : Fin d → ℕ) (hm : ∑ i, m i = N)
    (hp : ∀ i, 0 < m i) (f : Fin d → ℝ)
    (good : ∀ i, ∃ v, cappedPick r (D.rows i) (m i) v ∧ (N:ℝ)/κ*v^2 ≤ f i) :
    a ≤ ∑ i, D.w i*f i := by
  obtain ⟨size,b,l,hard⟩ := h
  choose v pick bound using good
  let n := fun i => min (m i) (D.size i)
  have budget : r.budgetOK N (∑ i, n i) := by
    refine ⟨(sum_le_sum (s:=univ) (fun i _ => min_le_left (m i) (D.size i))).trans_eq hm,?_⟩
    intro e
    have eq : r = .distinct := by cases r <;> simp_all
    apply Eq.trans _ hm
    exact sum_congr rfl fun i _ => min_eq_left
      (((single_le_sum (f:=m) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq hm).trans
        (size i eq))
  have s := hard n v (fun i => lt_min (hp i) (D.rows i).size) budget pick
  have kp : 0 < κ := by linarith
  apply l.le.trans
  apply (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ (N:ℝ)/κ)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound i) (D.wp i)

lemma barrier_limit (hd : 0 < d) {r : Rule} (ne : r ≠ .repeatRows)
    {N : ℕ → ℕ} {κ δ : ℕ → ℝ} {η a C : ℝ}
    (R : ∀ j, Ready d (N j) (κ j) (δ j) η)
    (hk : ∀ j, 1 ≤ κ j) (hn : Tendsto (fun j => (N j:ℝ)) atTop atTop)
    (ep : 0 < η) (dl : Tendsto δ atTop (𝓝 0))
    (bar : ∀ j, Barrier r (N j) (R j).pop a)
    {x w : Fin d → ℝ} (xp : ∀ i, 0 ≤ x i) (wp : ∀ i, 0 ≤ w i)
    (ws : ∑ i, w i = 1) (wl : ∀ i, Tendsto (fun j => (R j).pop.w i) atTop (𝓝 (w i)))
    (xl : ∀ i, Tendsto (fun j => ((R j).prof i).x) atTop (𝓝 (x i)) ∨
      Tendsto (fun j => ((R j).prof i).x) atTop atTop)
    (hc : continuum d < C) : a < (1+η)*C := by
  obtain ⟨t,k,tp,ts,ok,z⟩ := positive_modes hd xp wp ws hc
  obtain ⟨m,hm,tl⟩ := round_proportions hn tp ts
  have tu (i) : ∀ᶠ j in atTop, (m j i:ℝ)/N j ≤ 1 := by
    filter_upwards [hm,hn.eventually (eventually_gt_atTop 0)] with j h p
    apply (div_le_one p).mpr
    exact_mod_cast (single_le_sum (f:=m j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h.1
  choose f fl good using fun i => scalar_profile_limit
    (N:=N) (n:=fun j => m j i) (m:=fun j => (R j).pop.size i)
    (R:=fun j => (R j).pop.rows i) (D:=fun j => (R j).stats i)
    (fun j => (R j).prof i) r ep dl (tp i) (tl i) (tu i) (xp i) (xl i) (k i) (ok i)
  have lim := tendsto_finsetSum univ fun i _ => (wl i).mul (fl i)
  have bound : a ≤ ∑ i, w i*((1+η)*charge (x i) (t i) (k i)) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [hm,eventually_all.mpr good] with j h g
    exact (bar j).test ne (hk j) (m j) h.1 h.2 (fun i => f i j) g
  apply bound.trans_lt
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left z (by positivity : 0 < 1+η))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end GroupedSelection
end
