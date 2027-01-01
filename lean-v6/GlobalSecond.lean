import RoundingLimit

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000
variable {d : ℕ}

lemma tied_price (hd : 4 ≤ d) {r : ℕ} (h : r = index d ∨ r = index d + 1) :
    (freq d + shift d) * candidate d +
      slope (freq d) r / (d*freq d) * ((d:ℝ)-r-shift d) = nextCoeff d := by
  unfold nextCoeff
  rw [div_mul_eq_mul_div,mul_comm (slope _ _)]
  rcases h with rfl|rfl
  · rfl
  rw [balance hd,Nat.cast_add,Nat.cast_one]

lemma fixed_branch (hd : 8 ≤ d) {N : ℕ → ℕ} {p w : ℕ → Fin d → ℝ}
    {q : ℝ} (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (grid : ∀ n, HardGrid (N n) (p n) (w n) (candidate d + q/N n))
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 0))
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (uniform d i)))
    (s : Finset (Fin d))
    (card : s.card = index d ∨ s.card = index d + 1)
    (y : ℕ → Fin d → ℝ)
    (ey : ∀ n i, ((N n:ℝ)-shift d)*p n i = y n i)
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (freq d)))
    (hs : ∀ n, subsetLoss (y n) (w n) s ≤ candidate d ∧ 1 < loadSum (y n) s) :
    q ≤ nextCoeff d := by
  have h4 : 4 ≤ d := by omega
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have rp : 0 < (s.card:ℝ) := by
    exact_mod_cast (show 0 < s.card by have := (index_range h4).1; omega)
  have ap := (freq_lt h4).1
  have hl : Tendsto (fun n => loadSum (y n) s) atTop (𝓝 ((s.card:ℝ)/freq d)) := by
    have l := tendsto_finsetSum s fun i _ =>
      (tendsto_const_nhds (x:=(1:ℝ))).div (hy i) ap.ne'
    simpa only [loadSum,Pi.div_def,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] using l
  obtain ⟨m,b,l⟩ := round_local (δ:=shift d) hn ap hy rp hl
  have z := residual_limit (δ:=shift d) dp hn ap hy hp hw rp hl l
    (D:=1 + |(d:ℝ)-s.card-shift d| *2/s.card) (b.mono fun _ h => h.2.2.2)
  have pos : ∀ᶠ n in atTop, ∀ i, 0 < y n i :=
    eventually_all.mpr fun i => (hy i).eventually (Ioi_mem_nhds ap)
  have lim := (tendsto_const_nhds (x:=nextCoeff d)).add z
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [b,pos,hn.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_gt_atTop (shift d)),
    hn.eventually (eventually_gt_atTop (-(freq d+shift d)))] with n hm yp np nh ng
  let μ := slope (freq d) s.card / (d*freq d)
  have est := aggregate_estimate (a:=freq d) (μ:=μ) np (sub_pos.mpr nh)
    (grid n).1 (grid n).2.1 yp (ey n) (hs n).2 hm.1 hm.2.1 hm.2.2.1
  have low := mul_le_mul_of_nonneg_left ((grid n).2.2.2 (m n) hm.2.1 hm.1) np.le
  rw [mul_add,mul_div_cancel₀ _ np.ne'] at low
  have up := mul_le_mul_of_nonneg_left (hs n).1
    (show 0 ≤ (N n:ℝ)+(freq d+shift d) by linarith)
  change q ≤ nextCoeff d + ∑ i, residual (N n) (shift d) (freq d) μ
    (p n) (y n) (w n) s (m n) i
  rw [← tied_price h4 card]
  unfold μ at *
  linarith only [low,est,up]

lemma frequent_choice {α : Type} [Finite α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, P n a) :
    ∃ a, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ n, P (σ n) a := by
  have ex : ∃ a, ∀ n : ℕ, ∃ k ≥ n, P k a := by
    by_contra! no
    have bad : ∀ᶠ k in atTop, ∀ a, ¬P k a :=
      eventually_all.mpr fun a => eventually_atTop.mpr (no a)
    obtain ⟨k,⟨a,ha⟩,b⟩ := (h.and bad).exists
    exact b a ha
  obtain ⟨a,ha⟩ := ex
  choose σ hσ b using ha
  exact ⟨a,σ,tendsto_atTop_mono hσ tendsto_id,b⟩

theorem grid_second_bound (hd : 8 ≤ d) {q : ℝ} (hq : nextCoeff d < q) :
    ∀ᶠ N : ℕ in atTop, ∀ p w : Fin d → ℝ, ¬ HardGrid N p w (candidate d + q/N) := by
  rw [eventually_atTop]
  by_contra! bad
  choose M big u v grid using bad
  have mt : Tendsto M atTop atTop := tendsto_atTop_mono big tendsto_id
  have mn : Tendsto (fun n => (M n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp mt
  have c := (tendsto_const_nhds (x:=candidate d)).add (mn.const_div_atTop q)
  rw [add_zero] at c
  obtain ⟨φ,hφ,xl,wl⟩ := localize_grid hd mn grid c
  let N := M ∘ φ
  let p := u ∘ φ
  let w := v ∘ φ
  let y := fun n i => ((N n:ℝ)-shift d)*p n i
  have hn : Tendsto (fun n => (N n:ℝ)) atTop atTop := mn.comp hφ.tendsto_atTop
  have pl (i) : Tendsto (fun n => p n i) atTop (𝓝 0) := by
    apply ((xl i).div_atTop hn).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n h
    exact mul_div_cancel_left₀ _ h.ne'
  have yl (i) : Tendsto (fun n => y n i) atTop (𝓝 (freq d)) := by
    have z := (xl i).sub ((tendsto_const_nhds (x:=shift d)).mul (pl i))
    rw [mul_zero,sub_zero] at z
    exact z.congr fun n => (sub_mul _ _ _).symm
  obtain ⟨s,σ,hσ,b⟩ := frequent_choice (stable_choice hd yl wl (fun n => (grid (φ n)).2.2.1))
  apply hq.not_ge
  exact fixed_branch hd (N:=N ∘ σ) (p:=p ∘ σ) (w:=w ∘ σ)
    (hn.comp hσ) (fun n => grid (φ (σ n))) (fun i => (pl i).comp hσ)
    (fun i => (wl i).comp hσ) s (b 0).2.2 (y ∘ σ) (fun _ _ => rfl)
    (fun i => (yl i).comp hσ) (fun n => ⟨(b n).1,(b n).2.1⟩)


theorem second_upper (hd : 8 ≤ d) {q : ℝ} (hq : nextCoeff d < q) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*((N:ℝ)*supInf (dataFamily d N)-candidate d) ≤ q := by
  have pd : 0 < d := by omega
  filter_upwards [grid_second_bound hd hq,eventually_ge_atTop d] with N h hn
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ub : (candidate d + q/N)/N ∈ upperBounds (rawBounds d N) := by
    rintro z ⟨n,y,u,hsz,hm,hpos,lower⟩
    obtain ⟨p,w,hp,hw,sw,e⟩ := raw_grid_upper hsz y u hm hpos
    have ex := h p w
    unfold HardGrid at ex
    simp only [hp,hw,sw,true_and,implies_true] at ex
    push Not at ex
    obtain ⟨m,hm',sm,b⟩ := ex
    obtain ⟨a,a',k,hk,hh⟩ := e N m (by exact_mod_cast np) hm' sm
    have v := lower m (fun i => y i (a i)+(y i (a' i)-y i (a i))*((k i:ℝ)/m i)) sm
      (fun i => realize_two (y i) (a i) (a' i) (hm' i) (hk i))
    rw [le_div_iff₀ np,mul_comm]
    rw [mul_div_assoc] at hh
    exact (mul_le_mul_of_nonneg_left v np.le).trans (hh.trans b.le)
  have ne : (rawBounds d N).Nonempty := ⟨_,raw_lower (by omega) hn⟩
  rw [data_supInf pd ne ⟨_,ub⟩]
  have e := (le_div_iff₀ np).mp (csSup_le ne ub)
  have b := mul_le_mul_of_nonneg_left e np.le
  rw [mul_add,mul_div_cancel₀ _ np.ne'] at b
  unfold worst
  linarith only [b]

/-- Global second-order expansion over all datasets in the original
grouped least-squares model with replacement. -/
theorem second_order (hd : 8 ≤ d) :
    Tendsto (fun N : ℕ => (N:ℝ)*((N:ℝ)*supInf (dataFamily d N)-candidate d))
      atTop (𝓝 (nextCoeff d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [second_lower (d:=d) (by omega) he,
    second_upper hd (show nextCoeff d < nextCoeff d + ε/2 by linarith)] with N l u
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem second_order_eight :
    Tendsto (fun N : ℕ => (N:ℝ)*((N:ℝ)*supInf (dataFamily 8 N)-1921/1098))
      atTop (𝓝 (4649341/401868)) := by
  have e : candidate 8 = 1921/1098 := by norm_num [candidate,index,switch]
  rw [← e,← coeff_eight.2]
  exact second_order le_rfl

end GroupedSelection
end
