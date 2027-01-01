import Stable
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000
variable {d : ℕ}

/-- An obstruction to a proposed scaled upper bound on the finite grid. -/
def HardGrid (N : ℕ) (p w : Fin d → ℝ) (C : ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ 1/2) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
  ∀ m : Fin d → ℕ, (∀ i, 0 < m i) → (∑ i, m i) = N →
    C ≤ ∑ i, w i * (g (N*p i) ((m i:ℝ)/N)/(1-p i))

lemma zero_test {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) : g x t ≤ x := by
  apply le_trans ((g_min hx ht).2 ⟨0,rfl⟩)
  simp only [scaledError,Nat.cast_zero,zero_div,zero_sub,neg_sq]
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h,pow_two]

/-- At a finite frequency use a fixed numerator, at an escaping frequency
use the nearest integer. Both estimates work for every positive limit share. -/
lemma coordinate_test {N p t : ℕ → ℝ} {x u : ℝ}
    (hn : Tendsto N atTop atTop) (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1/2)
    (ht : Tendsto t atTop (𝓝 u)) (hu : 0 < u) (hx : 0 ≤ x)
    (conv : Tendsto (fun n => N n*p n) atTop (𝓝 x) ∨
      (x = 0 ∧ Tendsto (fun n => (1+N n*p n)⁻¹) atTop (𝓝 0))) (k : ℕ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (scaledError x u k / x)) ∧
      ∀ᶠ n in atTop, g (N n*p n) (t n)/(1-p n) ≤ f n := by
  have good := (hn.eventually (eventually_gt_atTop 0)).and (ht.eventually (Ioi_mem_nhds hu))
  rcases conv with h|⟨rfl,h⟩
  · have pl : Tendsto p atTop (𝓝 0) := by
      apply (h.div_atTop hn).congr'
      filter_upwards [good] with n a
      exact mul_div_cancel_left₀ _ (show 0 < N n from a.1).ne'
    have den := (tendsto_const_nhds (x:=(1:ℝ))).sub pl
    rw [sub_zero] at den
    rcases hx.eq_or_lt with e|xp
    · subst x
      rw [div_zero]
      refine ⟨fun n => N n*p n/(1-p n),by simpa [Pi.div_def] using h.div den one_ne_zero,?_⟩
      filter_upwards [good] with n a
      exact div_le_div_of_nonneg_right (zero_test (mul_nonneg (show 0 < N n from a.1).le (hp n).1)
        (le_of_lt a.2)) (by linarith [(hp n).2])
    refine ⟨fun n => (scaledError (N n*p n) (t n) k/(N n*p n))/(1-p n),?_,?_⟩
    · have z := (((((tendsto_const_nhds (x:=(k:ℝ))).div ht hu.ne').sub h).pow 2).div
        h xp.ne').div den one_ne_zero
      rw [div_one] at z
      exact z
    filter_upwards [good] with n a
    exact div_le_div_of_nonneg_right ((g_min (mul_nonneg (show 0 < N n from a.1).le (hp n).1)
      (le_of_lt a.2)).2 ⟨k,rfl⟩) (by linarith [(hp n).2])
  rw [div_zero]
  refine ⟨fun n => (1+N n*p n)⁻¹ / (t n)^2,by
    simpa [Pi.div_def] using h.div (ht.pow 2) (by positivity),?_⟩
  filter_upwards [good,h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n a b
  have np : 0 < N n := a.1
  have tp : 0 < t n := a.2
  have x0 := mul_nonneg np.le (hp n).1
  change (1+N n*p n)⁻¹ < 1/2 at b
  rw [← one_div,div_lt_iff₀ (by linarith : 0 < 1+N n*p n)] at b
  have xp : 0 < N n*p n := by linarith
  have lp : 0 < 1-p n := by linarith [(hp n).2]
  apply le_trans (div_le_div_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < N n*p n * t n^2)).mpr (g_cap xp tp)) lp.le)
  have pp : 0 < p n := pos_of_mul_pos_right xp np.le
  rw [← one_div]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (hp n).2 xp.le]



lemma choose_late {α : Type} [Nonempty α] {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ a, P n a) : ∃ a : ℕ → α, ∀ᶠ n in atTop, P n (a n) := by
  classical
  let a := fun n => if e : ∃ b, P n b then e.choose else Classical.arbitrary α
  refine ⟨a,?_⟩
  filter_upwards [h] with n hn
  simp only [a,dif_pos hn]
  exact hn.choose_spec

lemma bounded_over_large {f g : ℕ → ℝ} {L : ℝ}
    (h : ∀ᶠ n in atTop, |f n| ≤ L) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => f n / g n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hg.const_div_atTop (-L))
    (hg.const_div_atTop L)
  · filter_upwards [h,hg.eventually (eventually_ge_atTop 0)] with n e b
    exact div_le_div_of_nonneg_right (abs_le.mp e).1 b
  filter_upwards [h,hg.eventually (eventually_ge_atTop 0)] with n e b
  exact div_le_div_of_nonneg_right (abs_le.mp e).2 b

lemma test_positive {N : ℕ → ℕ} {p w : ℕ → Fin d → ℝ} {C : ℕ → ℝ}
    {x v t : Fin d → ℝ} (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (grid : ∀ n, HardGrid (N n) (p n) (w n) (C n))
    (hc : Tendsto C atTop (𝓝 (candidate d)))
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (conv : ∀ i, Tendsto (fun n => (N n:ℝ)*p n i) atTop (𝓝 (x i)) ∨
      (x i = 0 ∧ Tendsto (fun n => (1+(N n:ℝ)*p n i)⁻¹) atTop (𝓝 0)))
    (ht : ∀ i, 0 < t i) (ts : ∑ i, t i = 1) (k : Fin d → ℕ) :
    candidate d ≤ generalLoss x v t k := by
  have big : ∀ᶠ n in atTop, ∀ i, 1 ≤ (N n:ℝ)*t i :=
    eventually_all.mpr fun i => (hn.atTop_mul_const (ht i)).eventually (eventually_ge_atTop _)
  have ex : ∀ᶠ n in atTop, ∃ m : Fin d → ℕ, (∑ i, m i) = N n ∧
      (∀ i, 0 < m i) ∧ ∀ i, |(m i:ℝ)-(N n:ℝ)*t i| ≤ 1 := by
    filter_upwards [big] with n b
    obtain ⟨m,s,a,_,l⟩ := round_active (N:=N n) univ (fun i => (N n:ℝ)*t i)
      (fun i _ => b i) (by rw [← mul_sum,ts]; simp)
    exact ⟨m,s,a,fun i => l i (mem_univ _)⟩
  obtain ⟨m,hm⟩ := choose_late ex
  have tl (i) : Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (t i)) := by
    have z := bounded_over_large (f:=fun n => (m n i:ℝ)-(N n:ℝ)*t i) (L:=1)
      (hm.mono fun _ h => h.2.2 i) hn
    have a := z.add (tendsto_const_nhds (x:=t i))
    rw [zero_add] at a
    apply a.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n b
    field_simp
    ring
  choose f hf hle using fun i => coordinate_test hn (p:=fun n => p n i)
    (fun n => (grid n).1 i) (tl i) (ht i) (hx i) (conv i) (k i)
  unfold generalLoss
  simp only [mul_div_assoc]
  apply le_of_tendsto_of_tendsto hc (tendsto_finsetSum univ fun i _ => (hw i).mul (hf i))
  filter_upwards [hm,eventually_all.mpr hle] with n h b
  exact ((grid n).2.2.2 (m n) h.2.1 h.1).trans
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) ((grid n).2.1 i))

/-- Positive full allocations are dense. A zero share is tested with
numerator zero, respecting the convention for division by zero. -/
lemma positive_to_extreme (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (test : ∀ t : Fin d → ℝ, (∀ i, 0 < t i) → (∑ i, t i) = 1 →
      ∀ k, candidate d ≤ generalLoss x w t k) : extreme x w := by
  intro t k ht
  obtain ⟨u,m,hu,s,b⟩ := fill_budget (k:=k) (by omega) hx hw hs ht
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let z := fun n : ℕ => 1/((n:ℝ)+1)
  have zl : Tendsto z atTop (𝓝 0) :=
    (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop 1
  let r := fun n i => (u i + z n)/(1 + d*z n)
  let l := fun i => if u i = 0 then 0 else m i
  have lim (i) : Tendsto (fun n => w i*scaledError (x i) (r n i) (l i)/x i) atTop
      (𝓝 (w i*scaledError (x i) (u i) (m i)/x i)) := by
    by_cases e : u i = 0
    · simp only [scaledError,l,e,if_true,Nat.cast_zero,zero_div,div_zero]
      exact tendsto_const_nhds
    have a : Tendsto (fun n => r n i) atTop (𝓝 (u i)) := by
      have den := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(d:ℝ))).mul zl)
      simpa [r,Pi.div_def] using ((tendsto_const_nhds (x:=u i)).add zl).div den (by simp)
    simp only [scaledError,l,if_neg e]
    exact (tendsto_const_nhds.mul
      (((tendsto_const_nhds.div a e).sub tendsto_const_nhds).pow 2)).div_const _
  have low : candidate d ≤ generalLoss x w u m := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_finsetSum univ fun i _ => lim i)
    intro n
    have zp : 0 < z n := by unfold z; positivity
    exact test (r n) (fun i => div_pos (add_pos_of_nonneg_of_pos (hu i) zp) (by positivity))
      (by unfold r; simp only [div_eq_mul_inv]; rw [← sum_mul,sum_add_distrib,s,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]) l
  exact (le_max_iff.mp (low.trans b)).resolve_right (by
    have h : (8:ℝ) ≤ d := by exact_mod_cast hd
    linarith [(candidate_bounds hd).1])


/-- Every sequence of near-maximal finite grids has a subsequence converging
to the unique symmetric parameters. Compactify each x by 1/(1+x). -/
theorem localize_grid (hd : 8 ≤ d) {N : ℕ → ℕ} {p w : ℕ → Fin d → ℝ} {C : ℕ → ℝ}
    (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (grid : ∀ n, HardGrid (N n) (p n) (w n) (C n))
    (hc : Tendsto C atTop (𝓝 (candidate d))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, Tendsto (fun n => (N (φ n):ℝ)*p (φ n) i) atTop (𝓝 (freq d))) ∧
      (∀ i, Tendsto (fun n => w (φ n) i) atTop (𝓝 (uniform d i))) := by
  let y := fun n i => (1+(N n:ℝ)*p n i)⁻¹
  have yp (n i) : 0 ≤ (N n:ℝ)*p n i := mul_nonneg (Nat.cast_nonneg _) ((grid n).1 i).1
  have yc (n) : y n ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor
    · intro i
      exact inv_nonneg.mpr (by linarith [yp n i] : 0 ≤ 1+(N n:ℝ)*p n i)
    intro i
    change (1+(N n:ℝ)*p n i)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [yp n i])
  have wc (n) : w n ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨(grid n).2.1,?_⟩
    intro i
    exact (single_le_sum (f:=w n) (fun j _ => (grid n).2.1 j) (mem_univ i)).trans_eq
      (grid n).2.2.1
  obtain ⟨b,hb,φ,hφ,lφ⟩ := isCompact_Icc.tendsto_subseq yc
  obtain ⟨v,hv,ψ,hψ,lψ⟩ := isCompact_Icc.tendsto_subseq (x:=w ∘ φ) (fun n => wc (φ n))
  let σ := φ ∘ ψ
  have sl : StrictMono σ := hφ.comp hψ
  have wl (i) : Tendsto (fun n => w (σ n) i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp lψ i
  have sw : ∑ i, v i = 1 := tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => wl i)
    (tendsto_const_nhds.congr (fun n => (grid (σ n)).2.2.1.symm))
  let x := fun i => if b i = 0 then 0 else (b i)⁻¹ - 1
  have conv (i) : Tendsto (fun n => (N (σ n):ℝ)*p (σ n) i) atTop (𝓝 (x i)) ∨
      (x i = 0 ∧ Tendsto (fun n => (1+(N (σ n):ℝ)*p (σ n) i)⁻¹) atTop (𝓝 0)) := by
    have l : Tendsto (fun n => y (σ n) i) atTop (𝓝 (b i)) :=
      (tendsto_pi_nhds.mp lφ i).comp hψ.tendsto_atTop
    by_cases e : b i = 0
    · exact Or.inr ⟨if_pos e,e ▸ l⟩
    left
    simp only [x,if_neg e]
    apply ((l.inv₀ e).sub (tendsto_const_nhds (x:=(1:ℝ)))).congr
    intro n
    simp [y]
  have xp (i) : 0 ≤ x i := by
    rcases conv i with h|h
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n => yp (σ n) i)
    exact h.1.ge
  have ext := positive_to_extreme hd xp hv.1 sw (fun _ ht ts =>
    test_positive (hn.comp sl.tendsto_atTop) (fun n => grid (σ n))
      (hc.comp sl.tendsto_atTop) xp wl conv ht ts)
  obtain ⟨fx,fw⟩ := extreme_unique hd xp hv.1 sw ext
  refine ⟨σ,sl,?_,fw ▸ wl⟩
  intro i
  have e : x i = freq d := congrFun fx i
  rw [← e]
  exact (conv i).resolve_right fun h => (freq_lt (show 4 ≤ d by omega)).1.ne (h.1.symm.trans e)

end GroupedSelection
end
