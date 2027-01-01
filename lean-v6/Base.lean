import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
分组最小二乘数据选择 · 第 4 节
零份额时 Lean 采用 k / 0 = 0，所以 scaledError = x²。
在 x > 0 时，这是论文中单组误差乘 x，尚未对自然数 k 取最小值。
-/
noncomputable section
namespace GroupedSelection
open Finset

-- d 为组数，x 为各组共同的放大频率，t 为单组份额，k 为所选稀有标签的次数。
def scaledError (x t : ℝ) (k : ℕ) : ℝ := ((k : ℝ) / t - x)^2

def branch (d x r : ℝ) : ℝ := (d-r)*x^2 + r*(r-x)^2

def switch (j : ℕ) : ℝ :=
  (3*(j : ℝ)^2 + 3*j + 1) / (4*(j : ℝ)+2)

def index (d : ℕ) : ℕ := (9*d-1)/16

theorem switch_spec {j : ℕ} (hj : 2 ≤ j) :
    0 < switch j ∧ switch j ≤ (j : ℝ) ∧ 3*(j : ℝ) ≤ 4*switch j ∧
    (4*(j : ℝ)+2)*switch j = 3*(j : ℝ)^2+3*j+1 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 0 < 4*(j:ℝ)+2 := by positivity
  unfold switch
  refine ⟨by positivity, (div_le_iff₀ hd).2 ?_, ?_, ?_⟩
  · nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ hd]
    nlinarith
  · field_simp

-- 任意正份额，任意正整数次数。无需预设次数为一，也无需预设均分。
theorem supporting_line {x r t : ℝ} {k : ℕ}
    (ht : 0 < t) (hk : 0 < k) (hr : x ≤ r) :
    (r-x)^2 + 2*(r-x)*(r-r^2*t) ≤ scaledError x t k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 2*r-r^2*t ≤ (k:ℝ)/t := by
    apply (le_div_iff₀ ht).2
    nlinarith [sq_nonneg (r*t-1)]
  unfold scaledError
  nlinarith [sq_nonneg ((k:ℝ)/t-r), mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hb)]

-- 两个相邻整数之间没有第三个整数。
theorem gap (j r : ℕ) :
    0 ≤ ((r:ℝ)-j)*((r:ℝ)-j-1) := by
  rcases le_or_gt r j with h | h
  · have h' : (r:ℝ) ≤ j := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (j:ℝ)+1 ≤ r := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

theorem branch_gap (d : ℝ) {j : ℕ} (hj : 2 ≤ j) (r : ℝ) :
    branch d (switch j) r - branch d (switch j) j =
      (r-j)*(r-j-1)*(r+2*j+1-2*switch j) := by
  obtain ⟨_,_,_,he⟩ := switch_spec hj
  unfold branch
  have hz := congrArg (fun z : ℝ => (r-j)*z) he
  linarith only [hz]

theorem branch_min (d : ℝ) {j : ℕ} (hj : 2 ≤ j) (r : ℕ) :
    branch d (switch j) j ≤ branch d (switch j) r := by
  apply sub_nonneg.mp
  rw [branch_gap d hj]
  have h := (switch_spec hj).2.1
  have hr : 0 ≤ (r:ℝ) := by positivity
  exact mul_nonneg (gap j r) (by linarith)

theorem few_groups (d : ℝ) {j : ℕ} (hj : 2 ≤ j) {r : ℝ} (hr : r ≤ switch j) :
    branch d (switch j) j ≤ (d-r)*(switch j)^2 := by
  obtain ⟨hx,hxj,hlo,_⟩ := switch_spec hj
  generalize switch j = x at *
  have h : 0 ≤ x^2 + x*j - (j:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 4*x+3*(j:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (j:ℝ) by positivity)]
  unfold branch
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxj) h,
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg x)]

-- 分组求和。集合 s 以外各组全选常见标签，贡献 x²。
theorem split_sum {d : ℕ} (s : Finset (Fin d)) (f : Fin d → ℝ) (c : ℝ)
    (hout : ∀ i, i ∉ s → f i = c) :
    ∑ i, f i = ((d : ℝ)-s.card)*c + ∑ i ∈ s, f i := by
  have sub : s ⊆ univ := subset_univ _
  have le : s.card ≤ d := by simpa using card_le_card sub
  rw [← sum_sdiff sub (f := f)]
  congr 1
  calc
    _ = ∑ _i ∈ univ \ s, c := sum_congr rfl fun i hi => hout i (mem_sdiff.mp hi).2
    _ = _ := by simp [card_sdiff_of_subset sub, nsmul_eq_mul, Nat.cast_sub le]

-- 核心下界。份额可以不等，可以有剩余，次数可以任意大。
theorem lower {d j : ℕ} (hj : 2 ≤ j) (t : Fin d → ℝ) (k : Fin d → ℕ)
    (ht : ∀ i, 0 ≤ t i) (budget : ∑ i, t i ≤ 1) :
    branch d (switch j) j ≤ ∑ i, scaledError (switch j) (t i) (k i) := by
  let x := switch j
  let s := univ.filter fun i => 0 < t i ∧ 0 < k i
  let r : ℝ := s.card
  have hout : ∀ i, i ∉ s → scaledError x (t i) (k i) = x^2 := by
    intro i hi
    by_cases hp : 0 < t i
    · have hk : k i = 0 := by
        by_contra hn
        exact hi (mem_filter.mpr ⟨mem_univ _, hp, Nat.pos_of_ne_zero hn⟩)
      simp [scaledError, hk]
    · have hz := le_antisymm (not_lt.mp hp) (ht i)
      simp [scaledError, hz]
  rw [split_sum s _ (x^2) hout]
  rcases le_total r x with h | h
  · apply (few_groups d hj h).trans
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)
  · apply (branch_min d hj s.card).trans
    change ((d:ℝ)-r)*x^2 + r*(r-x)^2 ≤ ((d:ℝ)-r)*x^2 + ∑ i ∈ s, scaledError x (t i) (k i)
    apply add_le_add_right
    have ht' : ∑ i ∈ s, t i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => ht i)).trans budget
    calc
      r*(r-x)^2 ≤ r*(r-x)^2 + 2*(r-x)*(r^2*(1-∑ i ∈ s, t i)) := by
        have h1 := sub_nonneg.mpr h
        have h2 := sub_nonneg.mpr ht'
        exact le_add_of_nonneg_right (by positivity)
      _ = ∑ i ∈ s, ((r-x)^2 + 2*(r-x)*(r-r^2*t i)) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
        simp only [sum_const, nsmul_eq_mul, r]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨_,hi1,hi2⟩ := mem_filter.mp hi
        exact supporting_line hi1 hi2 h

def feasible {d : ℕ} (t : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1

def losses {d : ℕ} (x : ℝ) (w : Fin d → ℝ) : Set ℝ :=
  {L | ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧
    L = (∑ i, w i * scaledError x (t i) (k i)) / x}

def uniform (d : ℕ) : Fin d → ℝ := fun _ => 1 / (d : ℝ)

def candidate (d : ℕ) : ℝ :=
  let x := switch (index d)
  x - 2*(index d : ℝ)^2/d + (index d : ℝ)^3/(d*x)

theorem index_range {d : ℕ} (hd : 4 ≤ d) :
    2 ≤ index d ∧ index d + 1 ≤ d := by
  unfold index
  omega

theorem uniform_loss {d : ℕ} (hd : 0 < (d:ℝ)) {x : ℝ} (hx : 0 < x)
    (t : Fin d → ℝ) (k : Fin d → ℕ) :
    (∑ i, uniform d i * scaledError x (t i) (k i))/x =
    (∑ i, scaledError x (t i) (k i))/((d:ℝ)*x) := by
  unfold uniform
  rw [← mul_sum]
  field_simp

theorem candidate_eq {d : ℕ} (hd : 4 ≤ d) :
    candidate d = branch d (switch (index d)) (index d) / ((d:ℝ)*switch (index d)) := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx := (switch_spec (index_range hd).1).1
  unfold candidate branch
  field_simp
  ring

-- 任意 r 个组均分，稀有标签各取一次。
theorem equal_plan {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d) (x : ℝ) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧
      (∑ i, t i) = 1 ∧ (∑ i, k i) = r ∧
      ∑ i, scaledError x (t i) (k i) = branch d x r := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d))) (by simpa using hrd)
  let t := fun i => if i ∈ s then 1/(r:ℝ) else 0
  let k := fun i => if i ∈ s then (1:ℕ) else 0
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hsum : ∑ i, t i = 1 := by
    simp [t, sum_ite_mem, hs, nsmul_eq_mul, hr'.ne']
  refine ⟨t,k,⟨?_,hsum.le⟩,hsum,?_,?_⟩
  · intro i
    unfold t
    split <;> positivity
  · simp [k, sum_ite_mem, hs]
  · rw [split_sum s _ (x^2) (by
      intro i hi
      simp [scaledError, t, k, hi])]
    have he : ∑ i ∈ s, scaledError x (t i) (k i) = ∑ _i ∈ s, ((r:ℝ)-x)^2 := by
      apply sum_congr rfl
      intro i hi
      simp [scaledError, t, k, hi]
    rw [he]
    simp [branch, hs, nsmul_eq_mul]

theorem two_plans {d : ℕ} (hd : 4 ≤ d) {r : ℕ}
    (hr : r = index d ∨ r = index d + 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧
      (∑ i, t i) = 1 ∧ (∑ i, k i) = r ∧
      (∑ i, uniform d i * scaledError (switch (index d)) (t i) (k i))
        / switch (index d) = candidate d := by
  obtain ⟨hj,hjd⟩ := index_range hd
  obtain ⟨t,k,ht,hs,hk,he⟩ := equal_plan (r := r) (d := d) (by omega) (by omega) (switch (index d))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨t,k,ht,hs,hk,?_⟩
  rw [uniform_loss hd' (switch_spec hj).1, he, candidate_eq hd]
  congr 1
  apply sub_eq_zero.mp
  rw [branch_gap _ hj]
  rcases hr with h | h <;> rw [h] <;> push_cast <;> ring

theorem symmetric_minimum {d : ℕ} (hd : 4 ≤ d) :
    IsLeast (losses (switch (index d)) (uniform d)) (candidate d) := by
  obtain ⟨hj,_⟩ := index_range hd
  have hx := (switch_spec hj).1
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨t,k,h,_,_,he⟩ := two_plans hd (Or.inl rfl)
  refine ⟨⟨t,k,h,he.symm⟩,?_⟩
  rintro L ⟨u,b,hu,rfl⟩
  rw [uniform_loss hd' hx, candidate_eq hd]
  exact div_le_div_of_nonneg_right (lower hj u b hu.1 hu.2) (by positivity)

theorem four_minimum :
    IsLeast (losses (19/10) (uniform 4)) (181/190) := by
  have h := symmetric_minimum (d := 4) (by decide)
  norm_num [candidate, index, switch] at h
  exact h

/-! 非渐近的原始数据下界。等大组，每组都只有标签 0 和 1。-/
def risk {d : ℕ} (p : ℝ) (y : Fin d → ℝ) : ℝ :=
  (∑ i, ((1-p)*(y i)^2 + p*(1-y i)^2)) / d

theorem risk_split {d : ℕ} (hd : 0 < (d:ℝ)) (p : ℝ) (y : Fin d → ℝ) :
    risk p y = p*(1-p) + (∑ i, (y i-p)^2) / d := by
  have hh : ∀ z : ℝ, (1-p)*z^2+p*(1-z)^2 = p*(1-p)+(z-p)^2 := by intro z; ring
  unfold risk
  simp_rw [hh]
  rw [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul]
  field_simp

theorem full_data_minimum {d : ℕ} (hd : 0 < (d:ℝ)) (p : ℝ) :
    IsLeast {z | ∃ y : Fin d → ℝ, z = risk p y} (p*(1-p)) := by
  constructor
  · refine ⟨fun _ => p, ?_⟩
    rw [risk_split hd]
    simp
  · rintro L ⟨y,rfl⟩
    rw [risk_split hd]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => sq_nonneg _) hd.le)

-- 每个组的总行数与其中标签 1 的行数。均为自然数。
def rows (d n : ℕ) : ℕ := n*(4*index d+2)
def ones (d : ℕ) : ℕ := 3*(index d)^2+3*index d+1
def frequency (d n : ℕ) : ℝ := (ones d:ℝ) / (rows d n:ℝ)

theorem frequency_spec {d n : ℕ} (hd : 4 ≤ d) (hn : d ≤ n) :
    0 < ones d ∧ ones d < rows d n ∧
    0 < frequency d n ∧ frequency d n < 1 ∧
    (n:ℝ) * frequency d n = switch (index d) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hj,hjd⟩ := index_range hd
  obtain ⟨hx,hxj,_,_⟩ := switch_spec hj
  have hjn : (index d:ℝ) < n := by exact_mod_cast (show index d < n by omega)
  have hrows : 0 < (rows d n:ℝ) := by unfold rows; push_cast; positivity
  have he : (n:ℝ) * frequency d n = switch (index d) := by
    unfold frequency rows ones switch
    push_cast
    field_simp
  have hp : 0 < frequency d n := by unfold frequency ones; positivity
  have hp1 : frequency d n < 1 := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    rw [he, mul_one]
    exact hxj.trans_lt hjn
  have ho : (ones d:ℝ) < rows d n := (div_lt_one hrows).mp hp1
  exact ⟨by unfold ones; omega, by exact_mod_cast ho, hp, hp1, he⟩

def predict {d : ℕ} (m k : Fin d → ℕ) : Fin d → ℝ :=
  fun i => (k i:ℝ)/(m i:ℝ)

theorem scale_identity {d : ℕ} (hd : 0 < (d:ℝ)) {n p : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) (m k : Fin d → ℕ) :
    n * ((risk p (predict m k) - p*(1-p))/(p*(1-p))) =
      ((∑ i, uniform d i * scaledError (n*p) ((m i:ℝ)/n) (k i))/(n*p))/(1-p) := by
  have he : ∀ i, scaledError (n*p) ((m i:ℝ)/n) (k i) =
      n^2 * (predict m k i - p)^2 := by
    intro i
    unfold scaledError predict
    rw [div_div_eq_mul_div]
    ring
  rw [risk_split hd, add_sub_cancel_left]
  simp_rw [he, uniform]
  rw [← mul_sum, ← mul_sum]
  have hs := sub_pos.mpr hp1
  field_simp

-- 任意整数分配，甚至放宽了 k i ≤ m i 的限制，仍然有此界。
theorem finite_lower {d n : ℕ} (hd : 4 ≤ d) (hn : d ≤ n)
    (m k : Fin d → ℕ) (hbudget : ∑ i, m i = n) :
    let p := frequency d n
    candidate d / (1-p) ≤ (n:ℝ)*((risk p (predict m k) - p*(1-p))/(p*(1-p))) := by
  obtain ⟨_,_,hp,hp1,he⟩ := frequency_spec hd hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : Fin d → ℝ := fun i => (m i:ℝ)/n
  have hf : feasible t := by
    refine ⟨fun i => by unfold t; positivity, ?_⟩
    unfold t
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, hbudget]
    exact (mul_inv_cancel₀ hn'.ne').le
  dsimp only
  rw [scale_identity hd' hn' hp hp1, he]
  exact div_le_div_of_nonneg_right
    ((symmetric_minimum hd).2 ⟨t,k,hf,rfl⟩) (sub_nonneg.mpr hp1.le)

theorem four_finite_lower (m k : Fin 4 → ℕ) (hbudget : ∑ i, m i = 60) :
    (10860:ℝ)/11039 ≤ 60*((risk (19/600) (predict m k) - (19/600)*(1-19/600)) /
      ((19/600)*(1-19/600))) := by
  have h := finite_lower (d := 4) (n := 60) (by decide) (by decide) m k hbudget
  norm_num [frequency, rows, ones, candidate, index, switch] at h ⊢
  exact h

/-! 任意损失权重。去掉一个不超过平均权重的组，反复做，直到还剩 r 组。-/
theorem heavy {d : ℕ} (w : Fin d → ℝ) (a : ℝ) (r : ℕ)
    (s : Finset (Fin d)) (hr : r ≤ s.card) (hw : s.card*a ≤ ∑ i ∈ s, w i) :
    ∃ b : Finset (Fin d), b.card = r ∧ r*a ≤ ∑ i ∈ b, w i := by
  by_cases h : r = s.card
  · exact ⟨s,h.symm,by rw [h]; exact hw⟩
  have hpos : 0 < s.card := by omega
  obtain ⟨i,hi,hmin⟩ := exists_le_of_sum_le (f := w) (g := fun _ => (∑ i ∈ s, w i)/s.card)
    (card_pos.mp hpos) (by
      have hp : 0 < (s.card:ℝ) := by exact_mod_cast hpos
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'])
  have hp : (1:ℝ) ≤ s.card := by exact_mod_cast hpos
  have hmin' := (le_div_iff₀ (by linarith : 0 < (s.card:ℝ))).mp hmin
  apply heavy w a r (s.erase i)
  · rw [card_erase_of_mem hi]
    omega
  · rw [card_erase_of_mem hi, Nat.cast_sub hpos, Nat.cast_one]
    have he := sum_erase_add s w hi
    by_cases ha : w i ≤ a
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (le_of_not_ge ha))]
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

theorem weighted_plan {d r : ℕ} (hd : 0 < (d:ℝ)) (hr : 0 < r) (hrd : r ≤ d)
    (x : ℝ) (hx : 0 < x) (hgain : (r:ℝ) ≤ 2*x)
    (w : Fin d → ℝ) (hw : ∑ i, w i = 1) :
    ∃ L ∈ losses x w, L ≤ branch d x r / ((d:ℝ)*x) := by
  obtain ⟨s,hs,hsw⟩ := heavy w (1/(d:ℝ)) r univ (by simpa using hrd)
    (by rw [card_fin,hw]; simp [hd.ne'])
  let t := fun i => if i ∈ s then 1/(r:ℝ) else 0
  let k := fun i => if i ∈ s then (1:ℕ) else 0
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have ht : feasible t := by
    constructor
    · intro i; unfold t; split <;> positivity
    · simp [t, sum_ite_mem, hs, nsmul_eq_mul, hr'.ne']
  refine ⟨_, ⟨t,k,ht,rfl⟩,?_⟩
  have point : ∀ i, w i * scaledError x (t i) (k i) =
      w i*x^2 - (if i ∈ s then w i else 0)*(x^2-((r:ℝ)-x)^2) := by
    intro i
    by_cases h : i ∈ s
    · simp [scaledError,t,k,h]; ring
    · simp [scaledError,t,k,h]
  simp_rw [point]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hw, sum_ite_mem, univ_inter]
  have hg : 0 ≤ x^2-((r:ℝ)-x)^2 := by
    nlinarith [mul_nonneg hr'.le (sub_nonneg.mpr hgain)]
  calc
    _ ≤ (1*x^2 - r*(1/(d:ℝ))*(x^2-((r:ℝ)-x)^2))/x :=
      div_le_div_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_right hsw hg) _) hx.le
    _ = _ := by unfold branch; field_simp; ring

-- 直接在整数名额上给出两组与三组方案的取等证书。
def fourRatios : Set ℝ :=
  {z | ∃ m k : Fin 4 → ℕ, (∑ i, m i) = 60 ∧ (∀ i, k i ≤ m i) ∧
    z = 60*((risk (19/600) (predict m k) - (19/600)*(1-19/600)) /
      ((19/600)*(1-19/600)))}

theorem four_exact_plan (r : ℕ) (hr : r = 2 ∨ r = 3) :
    ∃ m k : Fin 4 → ℕ, (∑ i, m i) = 60 ∧ (∀ i, k i ≤ m i) ∧ (∑ i, k i) = r ∧
    (10860:ℝ)/11039 = 60*((risk (19/600) (predict m k) - (19/600)*(1-19/600)) /
      ((19/600)*(1-19/600))) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 4)))
    (n := r) (by rw [card_fin]; omega)
  let m := fun i => if i ∈ s then 60/r else 0
  let k := fun i => if i ∈ s then (1:ℕ) else 0
  refine ⟨m,k,?_,?_,?_,?_⟩
  · simp [m, sum_ite_mem,hs]
    rcases hr with h|h <;> rw [h]
  · intro i
    unfold m k
    split
    · rcases hr with h|h <;> rw [h] <;> decide
    · exact le_rfl
  · simp [k,sum_ite_mem,hs]
  · rw [risk_split (by norm_num)]
    rw [split_sum s _ ((19/600:ℝ)^2) (by intro i hi; simp [predict,m,k,hi])]
    have hsum : ∑ i ∈ s, (predict m k i-19/600)^2 =
        ∑ _i ∈ s, (1/((60/r:ℕ):ℝ)-19/600)^2 := by
      refine sum_congr rfl ?_
      intro i hi
      simp [predict,m,k,hi]
    rw [hsum, sum_const, hs, nsmul_eq_mul]
    rcases hr with h | h <;> rw [h] <;> norm_num

theorem four_finite_exact : IsLeast fourRatios (10860/11039) := by
  obtain ⟨m,k,hb,hk,_,he⟩ := four_exact_plan 2 (Or.inl rfl)
  refine ⟨⟨m,k,hb,hk,he⟩,?_⟩
  rintro L ⟨u,b,hs,_,rfl⟩
  exact four_finite_lower u b hs

/-! 第 4.2 节。直接比较相邻切换点，避免微积分与近似计算。-/
def peak (d j : ℕ) : ℝ := branch d (switch j) j / switch j

theorem step_sign {d k : ℕ} (hk : 2 ≤ k) :
    (k < index d → peak d k ≤ peak d (k+1)) ∧
    (index d ≤ k → peak d (k+1) ≤ peak d k) := by
  let r : ℝ := (k:ℝ)+1
  let x := switch k
  let y := switch (k+1)
  have hr : 3 ≤ r := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold r; linarith
  obtain ⟨hx,_,_,sx⟩ := switch_spec hk
  obtain ⟨hy,_,_,sy⟩ := switch_spec (show 2 ≤ k+1 by omega)
  have h1 : (4*r-2)*x = 3*r^2-3*r+1 := by
    unfold r x; linarith only [sx]
  have h2 : (4*r+2)*y = 3*r^2+3*r+1 := by
    push_cast at sy
    exact sy
  have hc : 0 < (4*r-2)*(4*r+2) := mul_pos (by linarith) (by linarith)
  have hxy : 0 ≤ y-x := by
    apply nonneg_of_mul_nonneg_left _ hc
    have key : (y-x)*((4*r-2)*(4*r+2)) = 12*r^2-4 := by
      linarith only [congrArg (fun a : ℝ => a*(4*r+2)) h1,
        congrArg (fun a : ℝ => a*(4*r-2)) h2]
    rw [key]; nlinarith
  let P := 9*r^4-3*r^2+1
  let E := 4*r*(3*r^2-4)
  have hp : 0 ≤ E := mul_nonneg (by linarith) (by nlinarith)
  have hpe : E ≤ P := by
    unfold E P
    have hs := sub_nonneg.mpr hr
    linarith only [pow_nonneg hs 4, pow_nonneg hs 3, sq_nonneg (r-3), hs]
  have hp0 : 0 ≤ P := hp.trans hpe
  have identity : 9*((4*r-2)*(4*r+2))*((d:ℝ)*x*y-r^3) =
      (9*(d:ℝ)-16*r)*P-E := by
    have hh := congrArg₂ (fun a b : ℝ => 9*d*a*b) h1 h2
    unfold P E
    linarith only [hh]
  have tie : branch d x k = branch d x r := by
    have hh := branch_gap (d:ℝ) hk r
    unfold r at *
    unfold x
    linarith only [hh]
  have delta : peak d (k+1) - peak d k =
      (y-x)*((d:ℝ)*x*y-r^3)/(x*y) := by
    change branch d y ((k+1:ℕ):ℝ)/y - branch d x k/x = _
    rw [Nat.cast_add,Nat.cast_one,tie]
    change branch d y r/y - branch d x r/x = _
    change 0 < x at hx
    change 0 < y at hy
    unfold branch
    field_simp
    ring
  have hdxy : 0 ≤ x*y := mul_nonneg hx.le hy.le
  have hfactor : 0 < 9*((4*r-2)*(4*r+2)) := by positivity
  constructor
  · intro h
    have hh : 16*(k+1)+1 ≤ 9*d := by unfold index at h; omega
    have hh' : 16*r+1 ≤ 9*(d:ℝ) := by unfold r; exact_mod_cast hh
    have hdiff : 0 ≤ (d:ℝ)*x*y-r^3 := by
      apply nonneg_of_mul_nonneg_right _ hfactor
      rw [identity]
      nlinarith only [hpe, mul_nonneg (sub_nonneg.mpr hh') hp0]
    apply sub_nonneg.mp
    rw [delta]
    exact div_nonneg (mul_nonneg hxy hdiff) hdxy
  · intro h
    have hh : 9*d ≤ 16*(k+1) := by unfold index at h; omega
    have hh' : 9*(d:ℝ) ≤ 16*r := by unfold r; exact_mod_cast hh
    have hdiff : (d:ℝ)*x*y-r^3 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hfactor
      rw [identity]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') hp0).trans hp)
    apply sub_nonpos.mp
    rw [delta]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hxy hdiff) hdxy

theorem peak_max {d : ℕ} (hd : 4 ≤ d) (r : ℕ) (hr : 2 ≤ r) :
    peak d r ≤ peak d (index d) := by
  rcases le_total r (index d) with h | h
  · refine Nat.decreasingInduction (motive := fun k _ => 2 ≤ k → peak d k ≤ peak d (index d))
      ?_ (fun _ => le_rfl) h hr
    intro k hk ih h2
    exact ((step_sign (d:=d) h2).1 hk).trans (ih (by omega))
  · have hj := (index_range hd).1
    refine Nat.le_induction (P := fun k _ => peak d k ≤ peak d (index d)) le_rfl ?_ r h
    intro k hk ih
    exact ((step_sign (d:=d) (k:=k) (by omega)).2 hk).trans ih

-- 将每一段的目标乘以正数 x，化为开口向上的二次式。
theorem interpolate {d r u v x b : ℝ} (hd : 0 ≤ d) (hux : u ≤ x) (hxv : x ≤ v)
    (hu : branch d u r ≤ u*b) (hv : branch d v r ≤ v*b) :
    branch d x r ≤ x*b := by
  rcases hux.eq_or_lt with h|h
  · rwa [← h]
  have hvu : 0 < v-u := by linarith
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ hvu
  have f := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hxv)
  have g := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hux)
  have l := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hux))
    (mul_nonneg (sub_nonneg.mpr hxv) hvu.le)
  unfold branch at *
  linarith only [f,g,l]

theorem peak_two_bound {d : ℕ} (hd : 4 ≤ d) :
    (19:ℝ)/10*d-72/19 ≤ peak d (index d) := by
  apply le_trans _ (peak_max hd 2 le_rfl)
  unfold peak switch branch
  norm_num
  linarith

theorem endpoint {d r : ℕ} (hd : 4 ≤ d) (hr : 2 ≤ r) :
    branch d (switch r) r ≤ switch r * peak d (index d) := by
  rw [mul_comm]
  exact (div_le_iff₀ (switch_spec hr).1).mp (peak_max hd r hr)

-- 对 x ≥ 6/5，选择右端点能覆盖 x 的第一段。两端由切换点或 x=d 控制。
theorem find_branch {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : 6/5 ≤ x) (hxd : x ≤ (d:ℝ)) :
    ∃ r : ℕ, 0 < r ∧ r ≤ d ∧ (r:ℝ) ≤ 2*x ∧ branch d x r ≤ x * peak d (index d) := by
  classical
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  let p := fun r : ℕ => 2 ≤ r ∧ (x ≤ switch r ∨ r = d)
  have pd : p d := ⟨by omega, Or.inr rfl⟩
  have ex : ∃ r, p r := ⟨d,pd⟩
  let r := Nat.find ex
  have hr : p r := Nat.find_spec ex
  have hrd : r ≤ d := Nat.find_min' ex pd
  obtain ⟨hr2,hend⟩ := hr
  let u := if r = 2 then (6:ℝ)/5 else switch (r-1)
  have left : u ≤ x ∧ (r:ℝ) ≤ 2*u ∧ branch d u r ≤ u*peak d (index d) := by
    by_cases h : r = 2
    · unfold u
      rw [if_pos h,h]
      refine ⟨hx,by norm_num,?_⟩
      have hb := peak_two_bound hd
      norm_num [branch]
      linarith
    · have hk : 2 ≤ r-1 := by omega
      have hn : ¬ p (r-1) := Nat.find_min ex (show r-1 < r by omega)
      have hu : u = switch (r-1) := if_neg h
      rw [hu]
      have he : ((r-1:ℕ):ℝ) + 1 = r := by
        exact_mod_cast (show r-1+1=r by omega)
      have hl : (2:ℝ) ≤ ((r-1:ℕ):ℝ) := by exact_mod_cast hk
      have tie := branch_gap (d:ℝ) hk (r:ℝ)
      have ht : (r:ℝ)-((r-1:ℕ):ℝ)-1 = 0 := by linarith
      rw [ht, mul_zero, zero_mul] at tie
      rw [sub_eq_zero.mp tie]
      exact ⟨le_of_not_ge (fun h' => hn ⟨hk,Or.inl h'⟩),
        by linarith only [he,hl,(switch_spec hk).2.2.1],endpoint hd hk⟩
  refine ⟨r,by omega,hrd,by linarith [left.1,left.2.1],?_⟩
  rcases hend with hh | hh
  · exact interpolate (by positivity) left.1 hh left.2.2 (endpoint hd hr2)
  · apply interpolate (by positivity) left.1 hxd left.2.2
    rw [hh]
    have hb : 0 ≤ peak d (index d) := by linarith [peak_two_bound hd]
    simpa [branch] using (mul_nonneg (show (0:ℝ) ≤ d by positivity) hb)

theorem candidate_times {d : ℕ} (hd : 4 ≤ d) :
    (d:ℝ)*candidate d = peak d (index d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx := (switch_spec (index_range hd).1).1
  rw [candidate_eq hd]
  unfold peak
  field_simp

-- 小 x 另用零组或一组。这样可绕开含根号的第一个切换点。
theorem same_frequency_upper {d : ℕ} (hd : 4 ≤ d) (x : ℝ) (hx : 0 < x)
    (w : Fin d → ℝ) (hw : ∑ i, w i = 1) :
    ∃ L ∈ losses x w, L ≤ candidate d := by
  have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hc : 9/10 ≤ candidate d := by
    apply le_of_mul_le_mul_left _ hd'
    rw [candidate_times hd]
    linarith [peak_two_bound hd]
  by_cases small : x ≤ 9/10
  · refine ⟨x, ⟨fun _ => 0,fun _ => 0, ⟨by simp, by simp⟩,?_⟩, small.trans hc⟩
    simp [scaledError, ← sum_mul, hw, sq, hx.ne']
  by_cases large : (d:ℝ) ≤ x
  · refine ⟨0, ⟨fun _ => 1/x,fun _ => 1, ⟨fun _ => by positivity, ?_⟩,?_⟩, by linarith⟩
    · rw [sum_const,card_fin,nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_le_one hx).mpr large
    · simp [scaledError]
  have choice : ∃ r : ℕ, 0 < r ∧ r ≤ d ∧ (r:ℝ) ≤ 2*x ∧ branch d x r ≤ x*peak d (index d) := by
    rcases le_total (6/5:ℝ) x with h | h
    · exact find_branch hd h (le_of_not_ge large)
    · refine ⟨1,by decide,by omega,by norm_num; linarith,?_⟩
      apply interpolate hd'.le (le_of_not_ge small) h
      · norm_num [branch]; linarith [peak_two_bound hd]
      · norm_num [branch]; linarith [peak_two_bound hd]
  obtain ⟨r,hr,hrd,hgain,hb⟩ := choice
  obtain ⟨L,hL,h⟩ := weighted_plan hd' hr hrd x hx hgain w hw
  refine ⟨L,hL,h.trans ((div_le_iff₀ (by positivity : 0 < (d:ℝ)*x)).2 ?_)⟩
  rw [← candidate_times hd] at hb
  linarith only [hb]

-- 以所有可行损失的共同下界表示最优值，避免引入非必要的紧性前提。
-- b 属于集合当且仅当有一种公共频率及权重，让每个可行方案的损失都不低于 b。
def commonBounds (d : ℕ) : Set ℝ :=
  {b | ∃ (x : ℝ) (w : Fin d → ℝ), 0 < x ∧ (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧ ∀ L ∈ losses x w, b ≤ L}

theorem common_maximum {d : ℕ} (hd : 4 ≤ d) :
    IsGreatest (commonBounds d) (candidate d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  constructor
  · refine ⟨switch (index d), uniform d, (switch_spec (index_range hd).1).1,
      (fun i => by unfold uniform; positivity),?_,?_⟩
    · simp [uniform,nsmul_eq_mul,hd'.ne']
    · exact fun _ h => (symmetric_minimum hd).2 h
  · rintro b ⟨x,w,hx,_,hw,hb⟩
    obtain ⟨L,hL,h⟩ := same_frequency_upper hd x hx w hw
    exact (hb L hL).trans h

theorem four_common_maximum :
    IsGreatest (commonBounds 4) (181/190) := by
  have h := common_maximum (d := 4) (by decide)
  norm_num [candidate,index,switch] at h
  exact h

-- 附录 B 的证书判定原理。Q = B*N。这里只证明不等式的蕴含，
-- 不预设任何 C++ 输出为真，也没有把所有盒子的证书导入 Lean。
theorem certificate_sound {d : ℕ} (family : Finset (Finset (Fin d)))
    (p z c : Fin d → ℝ) (b weight : Finset (Fin d) → ℝ)
    {Q S : ℝ} (hQ : 0 < Q) (hS : 0 < S)
    (hz : ∀ i, 0 ≤ z i)
    (hw : ∀ I ∈ family, 0 ≤ weight I)
    (hc : ∀ i, Q*p i ≤ c i)
    (hprice : ∀ I ∈ family, S*(∑ i ∈ I, z i) ≤ b I)
    (hcover : ∀ i, S*c i ≤ Q*(∑ I ∈ family, if i ∈ I then weight I else 0))
    (htotal : ∑ I ∈ family, weight I*b I < S^2) :
    ∑ i, p i*z i < 1 := by
  have coin (i : Fin d) : S*p i ≤ ∑ I ∈ family, if i ∈ I then weight I else 0 := by
    apply le_of_mul_le_mul_left _ hQ
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hc i) hS.le).trans (hcover i)
  have exchange : (∑ i, (∑ I ∈ family, if i ∈ I then weight I else 0)*z i) =
      ∑ I ∈ family, weight I*(∑ i ∈ I, z i) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro I _
    rw [mul_sum]
    simp [ite_mul, sum_ite_mem]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg S)
  rw [mul_one]
  calc
    S^2*(∑ i, p i*z i) = S*(∑ i, S*p i*z i) := by
      rw [sq,mul_assoc,mul_sum univ (fun i => p i*z i) S]
      simp_rw [mul_assoc]
    _ ≤ S*(∑ i, (∑ I ∈ family, if i ∈ I then weight I else 0)*z i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (coin i) (hz i)) hS.le
    _ = ∑ I ∈ family, S*(weight I*(∑ i ∈ I, z i)) := by rw [exchange,mul_sum]
    _ ≤ ∑ I ∈ family, weight I*b I := by
      apply sum_le_sum
      intro I hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hprice I hi) (hw I hi)
    _ < S^2 := htotal

-- 从显式频率族上得出严格的有限样本下界。
theorem finite_strict {d n : ℕ} (hd : 4 ≤ d) (hn : d ≤ n)
    (m k : Fin d → ℕ) (hbudget : ∑ i, m i = n) :
    let p := frequency d n
    candidate d < (n:ℝ)*((risk p (predict m k) - p*(1-p))/(p*(1-p))) := by
  dsimp only
  obtain ⟨_,_,hp,hp1,_⟩ := frequency_spec hd hn
  have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < candidate d := by
    apply pos_of_mul_pos_right _ (by linarith : 0 ≤ (d:ℝ))
    rw [candidate_times hd]
    linarith [peak_two_bound hd]
  apply lt_of_lt_of_le _ (finite_lower hd hn m k hbudget)
  apply (lt_div_iff₀ (sub_pos.mpr hp1)).2
  nlinarith only [mul_pos hc hp]

-- 审计关键结论的公理依赖。
#print axioms common_maximum
#print axioms four_common_maximum
#print axioms symmetric_minimum
#print axioms two_plans
#print axioms four_minimum
#print axioms full_data_minimum
#print axioms frequency_spec
#print axioms finite_lower
#print axioms finite_strict
#print axioms four_exact_plan
#print axioms four_finite_exact
#print axioms certificate_sound

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
def dot (u p : Fin d → ℝ) := ∑ i, u i * p i
def box (p : Fin d → ℝ) := ∀ i, 0 ≤ p i ∧ p i ≤ 1
def frac (p : Fin d → ℝ) := univ.filter fun i => 0 < p i ∧ p i < 1
def bit (p : Fin d → ℝ) := ∀ i, p i = 0 ∨ p i = 1

lemma partial_iff {p : Fin d → ℝ} {i : Fin d} :
    i ∈ frac p ↔ 0 < p i ∧ p i < 1 := by simp [frac]

def unitAt (i : Fin d) (a : ℝ) (j : Fin d) := if i = j then a else 0
lemma dot_unit (u : Fin d → ℝ) (i : Fin d) (a : ℝ) :
    dot u (unitAt i a) = u i * a := by simp [dot, unitAt]
lemma dot_add (u p r : Fin d → ℝ) :
    dot u (p+r) = dot u p + dot u r := by simp [dot, mul_add, sum_add_distrib]
lemma dot_neg (u p : Fin d → ℝ) :
    dot u (-p) = -dot u p := by simp [dot]
lemma dot_move (u p r : Fin d → ℝ) (t : ℝ) :
    dot u (fun i => p i+t*r i) = dot u p + t*dot u r := by
  simp only [dot, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

-- 取沿给定方向的第一个边界点。
lemma push {p r : Fin d → ℝ} (hp : box p)
    (hs : ∀ i, r i ≠ 0 → i ∈ frac p) (hn : ∃ i, r i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ box (fun i => p i + t*r i) ∧
      frac (fun i => p i + t*r i) ⊂ frac p := by
  let S := univ.filter fun i => r i ≠ 0
  have non : S.Nonempty := by simpa [S,Finset.Nonempty] using hn
  let a := fun i => if 0 < r i then (1-p i)/r i else (-p i)/r i
  obtain ⟨j,hj,hmin⟩ := exists_min_image S a non
  have rj := (mem_filter.mp hj).2
  obtain ⟨pj,qj⟩ := partial_iff.mp (hs j rj)
  have pos : 0 < a j := by
    unfold a
    split
    · exact div_pos (by linarith) (by assumption)
    · exact div_pos_of_neg_of_neg (by linarith) (by grind)
  refine ⟨a j,pos,?_,?_,?_⟩
  · intro i
    obtain ⟨pi,qi⟩ := hp i
    by_cases h : r i = 0
    · simpa [h] using hp i
    have hm := hmin i (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_cases g : 0 < r i
    · rw [show a i = (1-p i)/r i from if_pos g] at hm
      constructor <;> linarith [(le_div_iff₀ g).mp hm, mul_pos pos g]
    · have f : r i < 0 := by grind
      rw [show a i = (-p i)/r i from if_neg g] at hm
      constructor <;> linarith [(le_div_iff_of_neg f).mp hm, mul_neg_of_pos_of_neg pos f]
  · intro i hi
    by_cases h : r i = 0
    · simpa [partial_iff,h] using hi
    exact hs i h
  · intro h
    have hi := partial_iff.mp (h (hs j rj))
    unfold a at hi
    split at hi <;> rw [div_mul_cancel₀ _ rj] at hi <;> linarith

def mass (p : Fin d → ℝ) := dot (fun _ => 1) p

lemma lone {p : Fin d → ℝ} (hp : box p) (hc : (frac p).card ≤ 1)
    (hm : ∃ k : ℕ, mass p = k) : bit p := by
  obtain ⟨k,hk⟩ := hm
  intro i
  by_contra! hi
  have pi := hp i
  have fi : i ∈ frac p := partial_iff.mpr (by grind)
  let S := univ.filter fun j => p j = 1
  have eq : p = (fun j => if j ∈ S then 1 else 0) + unitAt i (p i) := by
    funext j
    by_cases h : i = j
    · subst j
      simp [unitAt,S,hi.2]
    have hj : j ∉ frac p := fun hj => h (card_le_one.mp hc _ fi _ hj)
    rw [partial_iff] at hj
    have pj := hp j
    simp [unitAt,S,h]
    split <;> grind
  have ee : mass p = (S.card:ℝ) + p i := by
    unfold mass
    conv => lhs; arg 2; rw [eq]
    rw [dot_add,dot_unit]
    simp [dot]
  have a : S.card < k := by exact_mod_cast (show (S.card:ℝ) < k by grind)
  have b : k < S.card + 1 := by exact_mod_cast (show (k:ℝ) < S.card + 1 by grind)
  omega

-- 沿正负两方向中不降低线性目标的方向走。u 为成本，z 为收益。
lemma improve {p r : Fin d → ℝ} (hp : box p) (u z : Fin d → ℝ)
    (hs : ∀ i, r i ≠ 0 → i ∈ frac p) (hn : ∃ i, r i ≠ 0) :
    ∃ q : Fin d → ℝ, box q ∧ frac q ⊂ frac p ∧ dot z p ≤ dot z q ∧
      (mass r = 0 → mass q = mass p) ∧
      (dot u r = 0 → dot u q = dot u p) ∧
      (∀ i, r i = 1 → (dot u q - dot u p)^2 ≤ (dot u r)^2 ∧
       (dot u q - dot u p)^2 ≤ (1-2*p i)*dot u r*(dot u q-dot u p) + (dot u r)^2/4) := by
  have go : ∃ t : ℝ, box (fun i => p i + t*r i) ∧
      frac (fun i => p i + t*r i) ⊂ frac p ∧ 0 ≤ t*dot z r := by
    rcases le_total 0 (dot z r) with h|h
    · obtain ⟨t,ht,hb,hf⟩ := push hp hs hn
      exact ⟨t,hb,hf,mul_nonneg ht.le h⟩
    · obtain ⟨t,ht,hb,hf⟩ := push (r:=-r) hp (by simpa using hs) (by simpa using hn)
      refine ⟨-t,by simpa using hb,by simpa using hf,?_⟩
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h
  obtain ⟨t,hb,hf,ht⟩ := go
  refine ⟨_,hb,hf,?_,?_,?_,?_⟩
  · rw [dot_move]; linarith
  · unfold mass; intro h; rw [dot_move,h]; ring
  · intro h; rw [dot_move,h]; ring
  · intro i hi
    have a := hp i
    have b := hb i
    simp only [hi, mul_one] at b
    have tt : t^2 ≤ 1 := by nlinarith [show -1 ≤ t by linarith,show t ≤ 1 by linarith]
    rw [dot_move,add_sub_cancel_left]
    constructor
    · rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) tt
    · have h : t^2 ≤ (1-2*p i)*t + 1/4 := by
        nlinarith [sq_nonneg (p i-1/2),mul_nonneg b.1 (sub_nonneg.mpr b.2)]
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (dot u r))]

lemma finish_step {p r : Fin d → ℝ} (hp : box p) (u z : Fin d → ℝ)
    {D C : ℝ} (hc : 0 ≤ C) (hr : (dot u r)^2 ≤ D)
    (hs : ∀ i, r i ≠ 0 → i ∈ frac p) (i : Fin d) (hi : r i = 1) :
    ∃ q : Fin d → ℝ, box q ∧ frac q ⊂ frac p ∧
      dot z p + C*((dot u q-dot u p)^2-D/4) ≤ dot z q ∧
      (mass r = 0 → mass q = mass p) ∧ (dot u q-dot u p)^2 ≤ D := by
  let A := C*(1-2*p i)*dot u r
  let f := fun j => z j-A*u j
  have eq (q : Fin d → ℝ) : dot f q = dot z q-A*dot u q := by
    simp only [f,dot,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  obtain ⟨q,hb,hf,hl,hm,_,he⟩ := improve hp u f hs ⟨i,by simp [hi]⟩
  rw [eq,eq] at hl
  obtain ⟨a,b⟩ := he i hi
  refine ⟨q,hb,hf,?_,hm,a.trans hr⟩
  unfold A at hl
  linarith only [hl,mul_le_mul_of_nonneg_left b hc,mul_le_mul_of_nonneg_left hr hc]

-- 第一种取整只保持总成本。第二种额外保持总人数。
theorem round_bonus {C : ℝ} (hC : 0 ≤ C) {p u z : Fin d → ℝ} {D : ℝ} (hp : box p)
    (hu : ∀ i, 0 < u i) (hd : 0 ≤ D) (fixed : Prop)
    (hm : fixed → ∃ k : ℕ, mass p = k)
    (free : ¬fixed → ∀ i, (u i)^2 ≤ D)
    (pair : fixed → ∀ i j, (u i-u j)^2 ≤ D) :
    ∃ q : Fin d → ℝ, bit q ∧ dot z p + C*((dot u q-dot u p)^2-D/4) ≤ dot z q ∧ (dot u q - dot u p)^2 ≤ D := by
  suffices aux : ∀ n : ℕ, ∀ p : Fin d → ℝ, (frac p).card ≤ n → box p →
      (fixed → ∃ k : ℕ, mass p = k) →
      ∃ q : Fin d → ℝ, bit q ∧ dot z p + C*((dot u q-dot u p)^2-D/4) ≤ dot z q ∧ (dot u q - dot u p)^2 ≤ D from
    aux _ p le_rfl hp hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hc hb hk
    have done : bit p → ∃ q, bit q ∧ dot z p + C*((dot u q-dot u p)^2-D/4) ≤ dot z q ∧ (dot u q - dot u p)^2 ≤ D :=
      fun h => ⟨p,h,by rw [sub_self]; nlinarith,by simpa using hd⟩
    by_cases empty : (frac p).card = 0
    · apply done
      intro i
      have h : i ∉ frac p := by simp [card_eq_zero.mp empty]
      rw [partial_iff] at h
      have := hb i
      grind
    have step : ∀ r : Fin d → ℝ, (∀ i, r i ≠ 0 → i ∈ frac p) → (∃ i, r i ≠ 0) →
        (fixed → mass r = 0) → dot u r = 0 →
        ∃ q, bit q ∧ dot z p + C*((dot u q-dot u p)^2-D/4) ≤ dot z q ∧ (dot u q - dot u p)^2 ≤ D := by
      intro r hs hn hr he
      obtain ⟨a,ha,hf,hl,hm',he',_⟩ := improve hb u z hs hn
      obtain ⟨q,hq,hz,hD⟩ := ih _ (lt_of_lt_of_le (card_lt_card hf) hc) a le_rfl ha
        (fun h => by rw [hm' (hr h)]; exact hk h)
      rw [he' he] at hz hD
      exact ⟨q,hq,by linarith only [hl,hz],hD⟩
    by_cases one : (frac p).card ≤ 1
    · by_cases h : fixed
      · exact done (lone hb one (hk h))
      obtain ⟨i,hi⟩ := card_eq_one.mp (show (frac p).card = 1 by omega)
      obtain ⟨q,hq,hf,hz,_,hd'⟩ := finish_step (r:=unitAt i 1) (D:=D) hb u z hC
        (by simpa [dot_unit] using free h i) (by simp [hi,unitAt]) i (by simp [unitAt])
      have hf' := card_eq_zero.mp (show (frac q).card = 0 by have := card_lt_card hf; omega)
      refine ⟨q,?_,hz,hd'⟩
      intro j
      have t : j ∉ frac q := by simp [hf']
      rw [partial_iff] at t
      have := hq j
      grind
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge one)
    by_cases h : fixed
    · by_cases two : (frac p).card = 2 ∨ u i = u j
      · let r := unitAt i 1 + unitAt j (-1)
        have hs : ∀ l, r l ≠ 0 → l ∈ frac p := by
          intro l; simp [r,unitAt]; grind
        have hi' : r i = 1 := by simp [r,unitAt,Ne.symm hij]
        have hz : mass r = 0 := by simp [mass,r,dot_add,dot_unit]
        have he : dot u r = u i - u j := by simp [r,dot_add,dot_unit,sub_eq_add_neg]
        rcases two with t|t
        · obtain ⟨q,hq,hf,hl,hm',hd'⟩ := finish_step (D:=D) hb u z hC
            (by rw [he]; exact pair h i j) hs i hi'
          have hf' := card_lt_card hf
          have iq := lone hq (by omega) (by rw [hm' hz]; exact hk h)
          exact ⟨q,iq,hl,hd'⟩
        · exact step r hs ⟨i,by simp [hi']⟩ (fun _ => hz) (by rw [he,t,sub_self])
      obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
        (s:={i,j}) (t:=frac p) (by rw [card_insert_of_notMem (by simp [hij]),card_singleton]; omega)
      simp at hl'
      apply step (unitAt i (u j-u l) + unitAt j (u l-u i) + unitAt l (u i-u j))
      · intro a; simp [unitAt]; grind
      · exact ⟨l,by simp [unitAt,Ne.symm hl'.1,Ne.symm hl'.2,sub_ne_zero.mpr (not_or.mp two).2]⟩
      · intro; simp only [mass,dot_add,dot_unit]; ring
      · simp only [dot_add,dot_unit]; ring
    · apply step (unitAt i (u j) + unitAt j (-u i))
      · intro a; simp [unitAt]; grind
      · exact ⟨i,by simp [unitAt,Ne.symm hij,ne_of_gt (hu j)]⟩
      · intro f; exact (h f).elim
      · simp only [dot_add,dot_unit]; ring

theorem round_linear {p u z : Fin d → ℝ} {D : ℝ} (hp : box p)
    (hu : ∀ i, 0 < u i) (hd : 0 ≤ D) (fixed : Prop)
    (hm : fixed → ∃ k : ℕ, mass p = k)
    (free : ¬fixed → ∀ i, (u i)^2 ≤ D)
    (pair : fixed → ∀ i j, (u i-u j)^2 ≤ D) :
    ∃ q : Fin d → ℝ, bit q ∧ dot z p ≤ dot z q ∧ (dot u q - dot u p)^2 ≤ D := by
  simpa using round_bonus (z:=z) (C:=0) le_rfl hp hu hd fixed hm free pair

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

-- 在目标附近用一条直线控制所需收益。成本误差为 e，预留量为 5D。
set_option maxHeartbeats 600000 in
lemma tangent {q e D : ℝ} (h : 1/4 ≤ q) (h' : q ≤ 2/5)
    (hd : D ≤ 1/256) (he : e^2 ≤ D) :
    1 ≤ 1+q+e-5*D ∧ 1+q+e-5*D < 2 ∧
    (1-q^2)^2 ≤ (1-q^2+2*q*e)*(1-(1+q+e-5*D-1)^2) := by
  have ep : -1/16 ≤ e := by nlinarith
  have en : e ≤ 1/16 := by nlinarith
  have hp : 0 ≤ D := (sq_nonneg e).trans he
  refine ⟨by linarith,by linarith,?_⟩
  let P := 1-q^2+2*q*e
  have hp' : 3/4 ≤ P := by unfold P; nlinarith
  have ht : (e-5*D)^2 ≤ 7/4*D := by nlinarith
  have hc : 4*q^2 ≤ (10*q-7/4)*P := by
    have a : 4*q^2 ≤ (10*q-7/4)*(3/4) := by nlinarith
    exact a.trans (mul_le_mul_of_nonneg_left hp' (by linarith))
  have f := mul_le_mul_of_nonneg_left ht (show 0 ≤ P by linarith)
  have g := mul_le_mul_of_nonneg_left he (show 0 ≤ 4*q^2 by positivity)
  have k := mul_le_mul_of_nonneg_right hc hp
  unfold P at f k
  linarith only [f,g,k]

def demand (v : Fin d → ℝ) (l : ℝ) := fun i => l*(1-v i)
def target (v y : Fin d → ℝ) := ∑ i, y i*(1-v i)

theorem round_plan {v y : Fin d → ℝ} {B D q l : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hb : 0 < B) (hd : 0 ≤ D) (hd' : 256*D ≤ B^2)
    (hq : 1/4 ≤ q) (hq' : q ≤ 2/5) (hl : 1 ≤ l*(1-q^2))
    (hp : box (demand v l)) (fixed : Prop)
    (hm : fixed → ∃ k : ℕ, mass (demand v l) = k)
    (free : ¬fixed → ∀ i, (v i)^2 ≤ D)
    (pair : fixed → ∀ i j, (v i-v j)^2 ≤ D)
    (hslack : 5*D ≤ B*((1+q)*B - dot v (demand v l))) :
    ∃ a : Fin d → ℝ, ∃ s : ℝ, bit a ∧ 1 ≤ s ∧ s < 2 ∧
      dot v a ≤ B*s ∧ target v y ≤ dot y a * (1-(s-1)^2) := by
  let T := target v y
  have ht : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hv i).2)
  let p := demand v l
  let A := (1-q^2)^2
  let C := 2*q*T/B
  let z := fun i => A*y i-C*v i
  have lin (a : Fin d → ℝ) : dot z a = A*dot y a-C*dot v a := by
    simp only [dot,z,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
  have eq : dot y p = l*T := by
    simp only [dot,p,demand,T,target,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  obtain ⟨a,ha,hz,hdiff⟩ := round_linear (z:=z) hp (fun i => (hv i).1) hd fixed hm free pair
  change dot z p ≤ dot z a at hz
  change (dot v a - dot v p)^2 ≤ D at hdiff
  rw [lin,lin,eq] at hz
  let e := (dot v a-dot v p)/B
  let s := 1+q+e-5*(D/B^2)
  have b2 : 0 < B^2 := by positivity
  obtain ⟨s1,s2,hs⟩ := tangent hq hq'
    (show D/B^2 ≤ 1/256 by rw [div_le_iff₀ b2]; linarith)
    (show e^2 ≤ D/B^2 by unfold e; rw [div_pow]; exact div_le_div_of_nonneg_right hdiff b2.le)
  refine ⟨a,s,ha,s1,s2,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hb
    have ee : B*(B*s) = B*((1+q)*B+dot v a-dot v p)-5*D := by
      unfold s e; field_simp; ring
    rw [ee]
    change 5*D ≤ B*((1+q)*B-dot v p) at hslack
    linarith only [hslack]
  have hA : 0 < 1-q^2 := by nlinarith
  have hR : 0 ≤ 1-(s-1)^2 := by unfold s; nlinarith
  have hC : C*(dot v a-dot v p) = 2*q*T*e := by unfold C e; ring
  have hl' : (1-q^2)*T ≤ A*(l*T) := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hA.le ht)]
  have H : T*(1-q^2+2*q*e) ≤ A*dot y a := by linarith only [hC,hl',hz]
  apply le_of_mul_le_mul_left _ (show 0 < A by unfold A; positivity)
  change A ≤ (1-q^2+2*q*e)*(1-(s-1)^2) at hs
  change A*T ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs ht,mul_le_mul_of_nonneg_right H hR]
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

-- 第一次取整专用的二次估计，允许预留量缩小到原来的四分之一。
set_option maxHeartbeats 800000 in
theorem quadratic_price {e D : ℝ} (he : e^2 ≤ D) (hd : D ≤ 1/64) :
    1 ≤ 4/3+e-5/4*D ∧ 4/3+e-5/4*D < 2 ∧
    (8/9:ℝ)^2 ≤ (8/9+2/3*e+11/5*(e^2-D/4))*(1-(4/3+e-5/4*D-1)^2) := by
  have hp : 0 ≤ D := (sq_nonneg e).trans he
  have ep : -1/8 ≤ e := by nlinarith
  have en : e ≤ 1/8 := by nlinarith
  let H := 8/9+2/3*e
  let R := 1-(4/3+e-5/4*D-1)^2
  have hlo : 4/5 ≤ H := by unfold H; linarith
  have hhi : H ≤ 1 := by unfold H; linarith
  have rh : R ≤ 1 := by unfold R; nlinarith [sq_nonneg (4/3+e-5/4*D-1)]
  have rl : 3/4 ≤ R := by unfold R; nlinarith
  have h2 : 5/8*D ≤ H*(5/6*D-25/16*D^2) := by
    have a : 4/5*D ≤ 5/6*D-25/16*D^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ H by linarith),
      mul_le_mul_of_nonneg_right hlo hp,hp]
  have h3 : 0 ≤ (11/5*R-H-4/9)*e^2+5/2*H*e*D+3/40*D := by
    rcases le_total 0 e with h|h
    · have c : 0 ≤ 11/5*R-H-4/9 := by linarith
      linarith only [mul_nonneg c (sq_nonneg e),hp,
        mul_nonneg (mul_nonneg (show 0 ≤ H by linarith) h) hp]
    · have r : 8/9 ≤ R := by unfold R; nlinarith
      have hh : H ≤ 8/9 := by unfold H; linarith
      have c : 3/5 ≤ 11/5*R-H-4/9 := by linarith
      have m := mul_le_mul_of_nonpos_right hh (mul_nonpos_of_nonpos_of_nonneg h hp)
      linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg e),m,
        sq_nonneg (e+2*D),mul_le_mul_of_nonneg_right hd hp,hp,sq_nonneg e]
  have h4 := mul_le_mul_of_nonneg_right rh hp
  unfold R H at *
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [h2,h3,h4]

theorem first_plan {v y : Fin d → ℝ} {B : ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hslack : (8 ≤ B ∧ 5/4 ≤ B*(4/3*B - dot v (demand v (9/8)))) ∨
       dot v (demand v (9/8)) + 1 ≤ 4/3*B) :
    ∃ a : Fin d → ℝ, ∃ s : ℝ, bit a ∧ 1 ≤ s ∧ s < 2 ∧
      dot v a ≤ B*s ∧ target v y ≤ dot y a * (1-(s-1)^2) := by
  let T := target v y
  have ht : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hv i).2)
  let p := demand v (9/8)
  have hp : box p := by
    intro i; unfold p demand; constructor <;> linarith [(hv i).1,(hv i).2]
  have hpos : ∀ i, 0 < v i := fun i => by linarith [(hv i).1]
  have hu : ∀ i, (v i)^2 ≤ 1 := fun i => by nlinarith [(hv i).1,(hv i).2]
  have eq : dot y p = 9/8*T := by
    simp only [dot,p,demand,T,target,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rcases hslack with ⟨hb,sl⟩|sl
  · have bp : 0 < B := by linarith
    let A := (8/9:ℝ)^2
    let C := 2/3*T/B
    let z := fun i => A*y i-C*v i
    have lin (a : Fin d → ℝ) : dot z a = A*dot y a-C*dot v a := by
      simp only [dot,z,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
    obtain ⟨a,ha,hz,hdiff⟩ := round_bonus (z:=z) (C:=11/5*T/B^2) (by positivity)
      hp hpos (D:=1) (by norm_num) False (by simp) (fun _ => hu) (by simp)
    rw [lin,lin,eq] at hz
    let e := (dot v a-dot v p)/B
    let D := 1/B^2
    let s := 4/3+e-5/4*D
    have b2 : 0 < B^2 := by positivity
    have he : e^2 ≤ D := by
      unfold e D; rw [div_pow]; exact div_le_div_of_nonneg_right hdiff b2.le
    have hd : D ≤ 1/64 := by unfold D; rw [div_le_iff₀ b2]; nlinarith only [hb]
    obtain ⟨s1,s2,hs⟩ := quadratic_price he hd
    refine ⟨a,s,ha,s1,s2,?_,?_⟩
    · apply le_of_mul_le_mul_left _ bp
      have ee : B*(B*s) = B*(4/3*B+dot v a-dot v p)-5/4 := by
        unfold s e D; field_simp; ring
      rw [ee]
      change 5/4 ≤ B*(4/3*B-dot v p) at sl
      linarith only [sl]
    have hR : 0 ≤ 1-(s-1)^2 := by unfold s; nlinarith only [s1,s2]
    have hC : C*(dot v a-dot v p) = 2/3*T*e := by unfold C e; ring
    have hD : 11/5*T/B^2*((dot v a-dot v p)^2-1/4) = 11/5*T*(e^2-D/4) := by
      unfold e D; ring
    have H : T*(8/9+2/3*e+11/5*(e^2-D/4)) ≤ A*dot y a := by
      unfold A at *
      linarith only [hC,hD,hz]
    apply le_of_mul_le_mul_left _ (show 0 < A by unfold A; norm_num)
    change A ≤ (8/9+2/3*e+11/5*(e^2-D/4))*(1-(s-1)^2) at hs
    change A*T ≤ _
    rw [mul_comm A T,← mul_assoc]
    have hh := mul_le_mul_of_nonneg_left hs ht
    rw [← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right H hR)
  · obtain ⟨a,ha,hz,hdiff⟩ := round_linear (z:=y)
      hp hpos (D:=1) (by norm_num) False (by simp) (fun _ => hu) (by simp)
    change dot v p + 1 ≤ 4/3*B at sl
    refine ⟨a,4/3,ha,by norm_num,by norm_num,?_,?_⟩
    · nlinarith only [hdiff,sl]
    · change T ≤ _; linarith only [eq,hz]

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

-- 周期修正项是精确恒等式。
set_option maxHeartbeats 800000 in
theorem period_formula (hd : 4 ≤ d) :
    let m := (index d:ℝ)+1/2
    candidate d * d = 27/128*(d:ℝ)^2 + 7/18 - 2/3*(m-9*(d:ℝ)/16)^2
      + (d:ℝ)/(16*m) - 8/(9*(12*m^2+1)) := by
  have h : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  dsimp only [candidate,switch]
  field_simp
  ring

lemma Kbounds (hd : 32 ≤ d) :
    27/128*(d:ℝ) ≤ candidate d ∧ candidate d ≤ 212/1000*(d:ℝ) := by
  have hd' : (32:ℝ) ≤ d := by exact_mod_cast hd
  have pd : (0:ℝ) < d := by linarith
  let m := (index d:ℝ)+1/2
  have l : (9:ℝ)*d ≤ 16*((index d:ℝ)+1) := by
    exact_mod_cast (show 9*d ≤ 16*(index d+1) by unfold index; omega)
  have r : (16:ℝ)*index d ≤ 9*(d:ℝ) := by
    exact_mod_cast (show 16*index d ≤ 9*d by unfold index; omega)
  have b : -1/2 ≤ m-9*(d:ℝ)/16 ∧ m-9*(d:ℝ)/16 ≤ 1/2 := by
    unfold m; constructor <;> linarith
  have hm : (d:ℝ) ≤ 2*m := by unfold m; linarith
  have h : 1 ≤ m := by linarith
  have pm : 0 < m := by linarith
  have hi : (d:ℝ)/(16*m) ≤ 1/8 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hj : 8/(9*(12*m^2+1)) ≤ 1/10 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have e := period_formula (d:=d) (by omega)
  change candidate d * d = 27/128*(d:ℝ)^2 + 7/18 - 2/3*(m-9*(d:ℝ)/16)^2
      + (d:ℝ)/(16*m) - 8/(9*(12*m^2+1)) at e
  have bb : (m-9*(d:ℝ)/16)^2 ≤ 1/4 := by nlinarith [b.1,b.2]
  constructor
  · apply le_of_mul_le_mul_right _ pd
    linarith only [e,bb,hj,show 0 ≤ (d:ℝ)/(16*m) by positivity]
  · apply le_of_mul_le_mul_right _ pd
    nlinarith only [e,hi,sq_nonneg (m-9*(d:ℝ)/16),show 0 ≤ 8/(9*(12*m^2+1)) by positivity,
      show (1024:ℝ) ≤ (d:ℝ)^2 by nlinarith]

lemma large_branch (hd : 4 ≤ d) {x : ℝ} (hx : 18 ≤ x) (hxd : 2*x ≤ d) :
    ∃ k : ℕ, 5/4*x ≤ k ∧ (k:ℝ) ≤ 139/100*x ∧
      branch d x k ≤ x * (d * candidate d) := by
  have hd' : (0:ℝ) < d := by positivity
  let P := fun i => 2 ≤ i ∧ x ≤ switch i
  have pd : P d := ⟨by omega,by linarith [(switch_spec (show 2 ≤ d by omega)).2.2.1]⟩
  have ex : ∃ i, P i := ⟨d,pd⟩
  let k := Nat.find ex
  have hp : P k := Nat.find_spec ex
  obtain ⟨hk,hxk⟩ := hp
  have hkk : 18 ≤ k := by
    exact_mod_cast (show (18:ℝ) ≤ k by linarith [(switch_spec hk).2.1])
  have hprev : 2 ≤ k-1 := by omega
  have hu : switch (k-1) ≤ x := le_of_not_ge fun h =>
    Nat.find_min ex (show k-1 < k by omega) ⟨hprev,h⟩
  have he : ((k-1:ℕ):ℝ)+1=k := by exact_mod_cast (show k-1+1=k by omega)
  have b : (18:ℝ) ≤ k := by exact_mod_cast hkk
  have up : switch k ≤ 4/5*(k:ℝ) := by
    unfold switch; rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨k,by linarith,by linarith [(switch_spec hprev).2.2.1],?_⟩
  rw [candidate_times hd]
  refine interpolate hd'.le hu hxk ?_ (endpoint hd hk)
  have tie := branch_gap (d:ℝ) hprev (k:ℝ)
  rw [show (k:ℝ)-((k-1:ℕ):ℝ)-1 = 0 by linarith, mul_zero, zero_mul] at tie
  rw [sub_eq_zero.mp tie]
  exact endpoint hd hprev

lemma parameters (hd : 48 ≤ d) {b : ℝ} (hb : 45/100 ≤ b) (hb' : b ≤ 55/100) :
    ∃ q l : ℝ, 1/4 ≤ q ∧ q ≤ 2/5 ∧ 1 ≤ l*(1-q^2) ∧
      1 ≤ l ∧ l ≤ 6/5 ∧ (∃ k : ℕ, l*d*(1-b) = k) ∧
      l*d*b*(1-b) = (1+q)*candidate d := by
  let K := candidate d
  let x := K/b
  have hd' : (48:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  obtain ⟨lo,hi⟩ := Kbounds (d:=d) (by omega)
  have bp : 0 < b := by linarith
  have bp' : 0 < 1-b := by linarith
  have hx : 18 ≤ x := by unfold x K; rw [le_div_iff₀ bp]; linarith
  have hxd : 2*x ≤ d := by
    unfold x K; rw [← mul_div_assoc,div_le_iff₀ bp]
    nlinarith
  obtain ⟨k,kl,ku,kb⟩ := large_branch (by omega) hx hxd
  let q := (k:ℝ)/x-1
  let l := (k:ℝ)/(d*(1-b))
  have xp : 0 < x := by linarith
  have eq : (1+q)*x = k := by unfold q; field_simp; ring
  have el : l*d*(1-b) = k := by unfold l; field_simp
  have xb : x*b = K := div_mul_cancel₀ _ bp.ne'
  have link : l*d*b*(1-b) = (1+q)*K := by
    rw [← xb]; linarith only [congrArg (fun u => u*b) el,congrArg (fun u => u*b) eq]
  have eq' : branch d x k = d*x^2-(k:ℝ)*(1-q^2)*x^2 := by
    unfold branch q; field_simp; ring
  rw [eq',show candidate d = x*b from xb.symm] at kb
  have hk : d*(1-b) ≤ (k:ℝ)*(1-q^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
    linarith only [kb]
  have h1 : 1 ≤ l*(1-q^2) := by
    apply le_of_mul_le_mul_right _ (mul_pos dp bp')
    linarith only [hk,congrArg (fun u => u*(1-q^2)) el]
  have lp : 0 ≤ l := by unfold l; positivity
  refine ⟨q,l,by nlinarith,by nlinarith,h1,by nlinarith [mul_nonneg lp (sq_nonneg q)],?_,⟨k,el⟩,link⟩
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos dp bp) bp')
  have b2 : 247/1000 ≤ b*(1-b) := by nlinarith
  change K ≤ _ at hi
  have qh : 1+q ≤ 139/100 := by nlinarith
  have kp : 0 ≤ K := by rw [← xb]; positivity
  linarith only [link,mul_le_mul_of_nonneg_right qh kp,hi,mul_le_mul_of_nonneg_left b2 dp.le,dp]

def spread (v : Fin d → ℝ) (b : ℝ) := ∑ i, (v i - b)^2

lemma spread_nonneg (v : Fin d → ℝ) (b : ℝ) : 0 ≤ spread v b :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma member_spread (v : Fin d → ℝ) (b : ℝ) (i : Fin d) :
    (v i-b)^2 ≤ spread v b :=
  single_le_sum (f:=fun j => (v j-b)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma spread_eq (v : Fin d → ℝ) (b : ℝ) :
    spread v b = (∑ i, (v i)^2) - 2*b*(∑ i, v i) + d*b^2 := by
  simp only [spread, sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

lemma demand_eq (v : Fin d → ℝ) (b l : ℝ) :
    dot v (demand v l) = l*((1-2*b)*(∑ i, v i)+d*b^2-spread v b) := by
  have h : dot v (demand v l) = l*((∑ i, v i)-(∑ i, (v i)^2)) := by
    simp only [dot,demand, ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [h,spread_eq]
  ring

def budget (K V : ℝ) := if V < 1/4 then K else K-4/9*V

lemma far_slack {K V B : ℝ} (h : 48 ≤ d)
    (hK : 27/128*(d:ℝ) ≤ K) (hV : 1/9 ≤ V)
    (he : B = budget K V) :
    (8 ≤ B ∧ 5/4 ≤ B*(4/3*B-9/8*((d:ℝ)/4-V))) ∨
      9/8*((d:ℝ)/4-V)+1 ≤ 4/3*B := by
  have hd : (48:ℝ) ≤ d := by exact_mod_cast h
  unfold budget at he
  split at he
  · have a : 10 ≤ B := by linarith
    have c : 1/8 ≤ 4/3*B-9/8*((d:ℝ)/4-V) := by linarith
    exact Or.inl ⟨by linarith,by nlinarith⟩
  · by_cases t : V < 1/2
    · have a : 49/5 ≤ B := by linarith
      have c : 13/100 ≤ 4/3*B-9/8*((d:ℝ)/4-V) := by linarith
      exact Or.inl ⟨by linarith,by nlinarith⟩
    · by_cases u : V < 2
      · have a : 9 ≤ B := by linarith
        have c : 1/4 ≤ 4/3*B-9/8*((d:ℝ)/4-V) := by linarith
        exact Or.inl ⟨by linarith,by nlinarith⟩
      · right; linarith

lemma near_data (hd : 48 ≤ d) {v : Fin d → ℝ} (hV : spread v (1/2) < 1/9) :
    ∃ b : ℝ, 45/100 ≤ b ∧ b ≤ 55/100 ∧ (∑ i, v i) = d*b ∧ spread v b < 1/9 := by
  have hd' : (48:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  let b := (∑ i, v i)/(d:ℝ)
  have he : (∑ i, v i) = d*b := (mul_div_cancel₀ _ dp.ne').symm
  have e : spread v (1/2) = spread v b + d*(b-1/2)^2 := by
    rw [spread_eq,spread_eq,he]; ring
  have lt : (d:ℝ)*(b-1/2)^2 < 1/9 := by linarith [spread_nonneg v b]
  have lv : 48*(b-1/2)^2 < 1/9 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd' (sq_nonneg _)) lt
  refine ⟨b,by nlinarith only [lv],by nlinarith only [lv],he,?_⟩
  linarith only [e,hV,mul_nonneg dp.le (sq_nonneg (b-1/2))]


end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

theorem selection_plan (hd : 48 ≤ d) {v y : Fin d → ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) :
    ∃ a : Fin d → ℝ, ∃ s : ℝ, bit a ∧ 1 ≤ s ∧ s < 2 ∧
      dot v a ≤ budget (candidate d) (spread v (1/2))*s ∧
      target v y ≤ dot y a * (1-(s-1)^2) := by
  have hv' : ∀ i, 0 < v i ∧ v i ≤ 1 := fun i =>
    ⟨by linarith [(hv i).1],(hv i).2⟩
  have hd' : (48:ℝ) ≤ d := by exact_mod_cast hd
  have hk := (Kbounds (d:=d) (by omega)).1
  have kp : 10 ≤ candidate d := by linarith
  by_cases hV : spread v (1/2) < 1/9
  · obtain ⟨b,hb,hb',hs,hw⟩ := near_data hd hV
    obtain ⟨q,l,hq,hq',hl,hl1,hl2,hk',hlink⟩ := parameters hd hb hb'
    rw [budget,if_pos (show spread v (1/2) < 1/4 by linarith)]
    have hw' := spread_nonneg v b
    apply round_plan (D:=2*spread v b) (q:=q) (l:=l) hv' hy
      (by linarith) (by linarith) (by nlinarith only [kp,hw]) hq hq' hl _ True
    · intro _
      obtain ⟨k,he⟩ := hk'
      refine ⟨k,?_⟩
      simp only [mass,dot,demand,one_mul,← mul_sum,sum_sub_distrib,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,hs]
      linarith only [he]
    · intro h; exact (h trivial).elim
    · intro _ i j
      by_cases h : i = j
      · rw [h,sub_self]; nlinarith
      have g : (v i-b)^2+(v j-b)^2 ≤ spread v b := by
        have t := sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ)
          (f:=fun l => (v l-b)^2) (subset_univ _) (fun _ _ _ => sq_nonneg _)
        simpa [spread,h] using t
      nlinarith only [g,sq_nonneg (v i+v j-2*b)]
    · rw [demand_eq v b,hs,← hlink]
      have hkl : 10 ≤ candidate d*l := by nlinarith only [kp,hl1]
      linarith only [mul_le_mul_of_nonneg_right hkl hw']
    · intro i
      have h : 1/6 ≤ v i := by nlinarith only [member_spread v (1/2) i,hV]
      unfold demand
      constructor <;> nlinarith only [hl1,hl2,h,(hv i).2]
  · apply first_plan hv hy
    have h := far_slack hd hk (le_of_not_gt hV) rfl
    rw [demand_eq v (1/2)]
    rw [show (1-2*(1/2:ℝ))*(∑ i, v i)+d*(1/2:ℝ)^2-spread v (1/2) =
        (d:ℝ)/4-spread v (1/2) by ring]
    exact h

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

-- 低频组暂不选择。频率特别高的组只用很少份额就能准确预测。
-- 中间的组交给取整算法。v=1、y=0 表示该组不需要参与取整。
def cost (K x : ℝ) := if K < x ∧ 1/9 ≤ K/x then K/x else 1
def gain (K x w : ℝ) := if K < x ∧ 1/9 ≤ K/x then w*x else 0
def reserve (K x : ℝ) := if K < x ∧ K/x < 1/9 then K/x else 0

lemma costs {K x : ℝ} (hk : 0 < K) :
    1/9 ≤ cost K x ∧ cost K x ≤ 1 := by
  unfold cost
  split
  · next h => exact ⟨h.2, (div_le_one (hk.trans h.1)).mpr h.1.le⟩
  · norm_num

lemma reserves {K : ℝ} (x : Fin d → ℝ) :
    (∑ i, reserve K (x i)) + budget K (spread (cost K ∘ x) (1/2)) ≤ K := by
  unfold budget
  split
  · next h =>
    have hz : ∀ i, reserve K (x i) = 0 := by
      intro i
      unfold reserve
      split
      · next he =>
        have t := member_spread (cost K ∘ x) (1/2) i
        have eq : cost K (x i) = 1 := if_neg (fun g => (not_lt.mpr g.2) he.2)
        rw [Function.comp_apply,eq] at t
        linarith
      · rfl
    simp [hz]
  · have h : (∑ i, reserve K (x i)) ≤ 4/9*spread (cost K ∘ x) (1/2) := by
      rw [spread,mul_sum]
      apply sum_le_sum
      intro i _
      unfold reserve
      split
      · next he =>
        have eq : cost K (x i) = 1 := if_neg (fun g => (not_lt.mpr g.2) he.2)
        rw [Function.comp_apply,eq]
        linarith [he.2]
      · positivity
    linarith

-- 单组的实际份额和稀有标签数。
lemma choose_one {K x w a s : ℝ} (hk : 0 < K) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (ha : a = 0 ∨ a = 1) (hs : 1 ≤ s) :
    ∃ t : ℝ, ∃ k : ℕ, 0 ≤ t ∧ K*s*t ≤ reserve K x*s + cost K x*a ∧
      w*scaledError x t k / x ≤
        w*K + gain K x w*(1-cost K x) - gain K x w*a*(1-(s-1)^2) := by
  have ap : 0 ≤ a := by rcases ha with h|h <;> linarith
  have sp : 0 < s := by linarith
  by_cases h : K < x
  · have xp := hk.trans h
    by_cases g : 1/9 ≤ K/x
    · rw [reserve,if_neg (by grind),cost,if_pos ⟨h,g⟩,gain,if_pos ⟨h,g⟩]
      rcases ha with rfl|rfl
      · refine ⟨0,0,le_rfl,by simp,?_⟩
        simp only [scaledError,Nat.cast_zero,zero_div]
        apply le_of_eq; field_simp; ring
      · refine ⟨1/(x*s),1,by positivity,?_,?_⟩
        · apply le_of_eq; field_simp; ring
        · simp only [scaledError,Nat.cast_one,one_div,inv_inv]
          apply le_of_eq; field_simp; ring
    · rw [reserve,if_pos ⟨h,lt_of_not_ge g⟩,cost,if_neg (by grind),gain,if_neg (by grind)]
      refine ⟨1/x,1,by positivity,?_,?_⟩
      · have e : K*s*(1/x)=K/x*s := by ring
        rw [e]; linarith
      · simp [scaledError,mul_nonneg hw hk.le]
  · rw [reserve,if_neg (by grind),cost,if_neg (by grind),gain,if_neg (by grind)]
    refine ⟨0,0,le_rfl,by simpa using ap,?_⟩
    rcases hx.eq_or_lt with e|xp
    · subst x; simp [mul_nonneg hw hk.le]
    · have e : w*scaledError x 0 0/x = w*x := by
        simp only [scaledError,Nat.cast_zero,zero_div]
        field_simp; ring
      rw [e]; simpa using mul_le_mul_of_nonneg_left (le_of_not_gt h) hw

def generalLoss (x w t : Fin d → ℝ) (k : Fin d → ℕ) :=
  ∑ i, w i*scaledError (x i) (t i) (k i) / x i

theorem different_upper (hd : 48 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧ generalLoss x w t k ≤ candidate d := by
  let K := candidate d
  have hk : 0 < K := by
    have hd' : (48:ℝ) ≤ d := by exact_mod_cast hd
    unfold K; linarith [(Kbounds (d:=d) (by omega)).1]
  let v := cost K ∘ x
  let y := fun i => gain K (x i) (w i)
  have hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1 := fun _ => costs hk
  have hy : ∀ i, 0 ≤ y i := by
    intro i; unfold y gain; split
    · exact mul_nonneg (hw i) (hx i)
    · exact le_rfl
  obtain ⟨a,s,ha,h1,_,hb,hg⟩ := selection_plan hd hv hy
  choose t k ht ht' hL using fun i => choose_one hk (hx i) (hw i) (ha i) h1
  refine ⟨t,k,⟨ht,?_⟩,?_⟩
  · have sp : 0 < s := by linarith
    apply le_of_mul_le_mul_left _ (mul_pos hk sp)
    have h := sum_le_sum (s:=univ) (fun i _ => ht' i)
    rw [← mul_sum,sum_add_distrib,← sum_mul] at h
    change K*s*(∑ i, t i) ≤ (∑ i, reserve K (x i))*s + dot v a at h
    change dot v a ≤ budget K (spread v (1/2))*s at hb
    have hr : (∑ i, reserve K (x i)) + budget K (spread v (1/2)) ≤ K := reserves x
    linarith only [h,hb,mul_le_mul_of_nonneg_right hr sp.le]
  · have h := sum_le_sum (s:=univ) (fun i _ => hL i)
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hsum,← sum_mul] at h
    change generalLoss x w t k ≤ 1*K + target v y - dot y a*(1-(s-1)^2) at h
    change generalLoss x w t k ≤ K
    linarith only [h,hg]

def generalBounds (d : ℕ) : Set ℝ :=
  {b | ∃ x w : Fin d → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
       ∀ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t → b ≤ generalLoss x w t k}

theorem general_maximum (hd : 48 ≤ d) :
    IsGreatest (generalBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (common_maximum (d:=d) (by omega)).1
    refine ⟨fun _ => x,w,fun _ => hx.le,hw,hs,?_⟩
    intro t k ht
    apply h
    exact ⟨t,k,ht,by simp only [generalLoss,div_eq_mul_inv,sum_mul]⟩
  · intro b hb
    obtain ⟨x,w,hx,hw,hs,h⟩ := hb
    obtain ⟨t,k,ht,hk⟩ := different_upper hd x w hx hw hs
    exact (h t k ht).trans hk

#print axioms round_bonus
#print axioms quadratic_price
#print axioms first_plan
#print axioms round_linear
#print axioms tangent
#print axioms round_plan
#print axioms period_formula
#print axioms parameters
#print axioms selection_plan
#print axioms choose_one
#print axioms different_upper
#print axioms general_maximum

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

-- 最近整数。用最小的满足 u ≤ k + 1/2 的自然数。
lemma nearest_nat {u : ℝ} (hu : 0 ≤ u) :
    ∃ k : ℕ, -1/2 ≤ (k:ℝ)-u ∧ (k:ℝ)-u ≤ 1/2 := by
  classical
  have h : ∃ k : ℕ, u ≤ (k:ℝ)+1/2 := by
    obtain ⟨k,hk⟩ := exists_nat_gt u
    exact ⟨k,by linarith⟩
  let k := Nat.find h
  have hk : u ≤ (k:ℝ)+1/2 := Nat.find_spec h
  refine ⟨k,by linarith,?_⟩
  by_cases a : k = 0
  · rw [a,Nat.cast_zero]; linarith
  have b : ¬u ≤ ((k-1:ℕ):ℝ)+1/2 := Nat.find_min h (show k-1 < k by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at b
  linarith

lemma nearest_large {u : ℝ} (hu : 1 ≤ u) :
    ∃ k : ℕ, ((k:ℝ)-u)^2 ≤ 1/4 ∧ ((k:ℝ)-u)^2 ≤ u^2/9 := by
  by_cases h : u ≤ 3/2
  · refine ⟨1,?_⟩
    rw [Nat.cast_one]; constructor <;> nlinarith
  obtain ⟨k,a,b⟩ := nearest_nat (show 0 ≤ u by linarith)
  refine ⟨k,?_⟩
  have e : ((k:ℝ)-u)^2 ≤ 1/4 := by nlinarith
  exact ⟨e,by nlinarith⟩

def completed (x w : Fin d → ℝ) (L : ℝ) :=
  ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
    generalLoss x w t k ≤ L

lemma fill_zero {x w t : Fin d → ℝ} {k : Fin d → ℕ} (ht : feasible t)
    {j : Fin d} (hj : t j = 0 ∨ k j = 0 ∨ x j = 0) {L : ℝ}
    (hl : generalLoss x w t k ≤ L) : completed x w L := by
  let a := 1-∑ i, t i
  have ha : 0 ≤ a := sub_nonneg.mpr ht.2
  let u := fun i => t i + unitAt j a i
  let m := fun i => if j = i then 0 else k i
  refine ⟨u,m,?_,?_,?_⟩
  · intro i
    apply add_nonneg (ht.1 i)
    unfold unitAt; split <;> simp [ha]
  · simp [u,unitAt,sum_add_distrib,a]
  · apply le_trans _ hl
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    by_cases h : j = i
    · subst i
      rcases hj with g|g|g <;> simp [m,scaledError,g]
    simp [u,m,unitAt,h]

lemma fill_between {x w t : Fin d → ℝ} {k : Fin d → ℕ} (ht : feasible t)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hp : ∀ i, 0 < t i)
    (hk : ∀ i, 0 < k i) (hs : 1 ≤ ∑ i, 1/x i) {L : ℝ}
    (hl : generalLoss x w t k ≤ L) : completed x w L := by
  let a := fun i => min (t i) (1/x i)
  let S := ∑ i, 1/x i
  let A := ∑ i, a i
  have aa : A ≤ 1 := (sum_le_sum (fun i _ => min_le_left (t i) (1/x i))).trans ht.2
  let r := (1-A)/(S-A)
  have ss : 1 ≤ S := hs
  have rp : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have r1 : r ≤ 1 := by
    rcases (show 0 ≤ S-A by linarith).eq_or_lt with e|e
    · simp [r,← e]
    exact (div_le_one e).mpr (by linarith)
  let u := fun i => a i+r*(1/x i-a i)
  have bounds (i : Fin d) : 0 < u i ∧ a i ≤ u i ∧ u i ≤ 1/x i := by
    have x0 := hx i
    have pos : 0 < a i := lt_min (hp i) (by positivity)
    have f : a i ≤ 1/x i := min_le_right _ _
    unfold u
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  refine ⟨u,fun _ => 1,fun i => (bounds i).1.le,?_,?_⟩
  · simp only [u,sum_add_distrib,← mul_sum,sum_sub_distrib]
    change A+r*(S-A) = 1
    rcases (show 0 ≤ S-A by linarith).eq_or_lt with e|e
    · rw [← e]; linarith
    unfold r; rw [div_mul_cancel₀ _ e.ne']; ring
  · apply le_trans _ hl
    apply sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (hx i).le
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold scaledError
    rw [Nat.cast_one]
    obtain ⟨ui,au,ux⟩ := bounds i
    have xi := hx i
    have ti := hp i
    have u1 : x i ≤ 1/u i := by rwa [le_div_iff₀ ui,mul_comm,← le_div_iff₀ xi]
    by_cases h : t i ≤ 1/x i
    · have tu : t i ≤ u i := by simpa only [a,min_eq_left h] using au
      have e : 1/u i ≤ (k i:ℝ)/t i := by
        have h1 : (1:ℝ) ≤ k i := by exact_mod_cast (hk i)
        rw [div_le_div_iff₀ ui ti]; nlinarith
      nlinarith
    · have eq : 1/x i ≤ u i := by simpa only [a,min_eq_right (le_of_not_ge h)] using au
      rw [le_antisymm ux eq,one_div,one_div,inv_inv,sub_self]
      simp [sq_nonneg]

lemma spare_error {x w S t : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (hs : 0 < S)
    (hu : 1/x ≤ S) (hc : w*x*S ≤ 1) (he : t = 1/x+(1-S)) (hl : S < 1) :
    ∃ k : ℕ, w*scaledError x t k/x ≤ 5/18 := by
  have pt : 0 < t := by rw [he]; exact add_pos (by positivity) (by linarith)
  have ut : 1 ≤ x*t := by
    have : 1/x ≤ t := by linarith
    rw [div_le_iff₀ hx] at this
    linarith
  obtain ⟨k,a,b⟩ := nearest_large ut
  refine ⟨k,?_⟩
  have eq : w*scaledError x t k/x*(x*t)^2 = w*x*((k:ℝ)-x*t)^2 := by
    unfold scaledError; field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (x*t)^2 by positivity)
  rw [eq]
  have wx := mul_nonneg hw hx.le
  by_cases h : 2/5 ≤ S
  · have h1 : w*x ≤ 5/2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left b wx,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (x*t))]
  · have uw : w ≤ 1 := by
      have ha : 1 ≤ S*x := (div_le_iff₀ hx).mp hu
      linarith only [hc,mul_le_mul_of_nonneg_left ha hw]
    have xa : 1 ≤ S*x := (div_le_iff₀ hx).mp hu
    have x1 : 5/2 ≤ x := by nlinarith
    have t1 : 3/5 ≤ t := by linarith [show 0 < 1/x by positivity]
    have xx : 9/10 ≤ x*t^2 := by
      have t2 : 9/25 ≤ t^2 := by nlinarith
      nlinarith
    linarith only [mul_le_mul_of_nonneg_left a wx,
      mul_le_mul_of_nonneg_right uw hx.le,mul_le_mul_of_nonneg_left xx hx.le]

lemma fill_spare {x w : Fin d → ℝ} (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, w i = 1) (hs : (∑ i, 1/x i) < 1) :
    completed x w (5/18) := by
  let S := ∑ i, 1/x i
  have ne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => w i*x i) ne
  have uj : 1/x j ≤ S := single_le_sum (f:=fun i => 1/x i)
    (fun i _ => div_nonneg zero_le_one (hx i).le) (mem_univ j)
  have ps : 0 < S := lt_of_lt_of_le (one_div_pos.mpr (hx j)) uj
  have hc : w j*x j*S ≤ 1 := by
    unfold S
    rw [mul_sum]
    conv => rhs; rw [← hsum]
    apply sum_le_sum
    intro i hi
    have f := mul_le_mul_of_nonneg_right (hj i hi) (one_div_pos.mpr (hx i)).le
    exact f.trans (by have := hx i; apply le_of_eq; field_simp)
  let t := fun i => 1/x i + unitAt j (1-S) i
  have tj : t j = 1/x j + (1-S) := by simp [t,unitAt]
  obtain ⟨k,hk⟩ := spare_error (hx j) (hw j) ps uj hc tj hs
  let m := fun i => if j = i then k else 1
  refine ⟨t,m,?_,?_,?_⟩
  · intro i
    apply add_nonneg (one_div_pos.mpr (hx i)).le
    unfold unitAt; split
    · exact sub_nonneg.mpr hs.le
    · exact le_rfl
  · simp [t,unitAt,sum_add_distrib,S]
  · unfold generalLoss
    rw [sum_eq_single j]
    · simpa [m] using hk
    · intro i _ hi
      simp [m,t,unitAt,Ne.symm hi,scaledError]
    · simp

-- 将任一允许剩余的方案补成满额，所有 d 都适用。
theorem fill_budget {x w t : Fin d → ℝ} {k : Fin d → ℕ} (hd : 0 < d)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : feasible t) :
    completed x w (max (generalLoss x w t k) (5/18)) := by
  by_cases h : ∃ i, t i = 0 ∨ k i = 0 ∨ x i = 0
  · obtain ⟨j,hj⟩ := h
    exact fill_zero ht hj (le_max_left _ _)
  push Not at h
  have xp : ∀ i, 0 < x i := fun i => lt_of_le_of_ne (hx i) (Ne.symm (h i).2.2)
  have tp : ∀ i, 0 < t i := fun i => lt_of_le_of_ne (ht.1 i) (Ne.symm (h i).1)
  have kp : ∀ i, 0 < k i := fun i => Nat.pos_of_ne_zero (h i).2.1
  rcases le_or_gt 1 (∑ i, 1/x i) with a|a
  · exact fill_between ht hw xp tp kp a (le_max_left _ _)
  obtain ⟨r,m,hr,hs,hl⟩ := fill_spare hd hw xp hsum a
  exact ⟨r,m,hr,hs,hl.trans (le_max_right _ _)⟩

def fullBounds (d : ℕ) : Set ℝ :=
  {b | ∃ x w : Fin d → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
       ∀ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 →
       b ≤ generalLoss x w t k}

theorem full_upper (hd : 48 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    completed x w (candidate d) := by
  obtain ⟨t,k,ht,hl⟩ := different_upper hd x w hx hw hsum
  obtain ⟨u,m,hu,he,hb⟩ := fill_budget (k:=k) (by omega) hx hw hsum ht
  refine ⟨u,m,hu,he,hb.trans (max_le hl ?_)⟩
  have h : (48:ℝ) ≤ d := by exact_mod_cast hd
  linarith [(Kbounds (d:=d) (by omega)).1]

theorem full_maximum (hd : 48 ≤ d) :
    IsGreatest (fullBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (general_maximum hd).1
    exact ⟨x,w,hx,hw,hs,fun t k hp he => h t k ⟨hp,he.le⟩⟩
  · rintro b ⟨x,w,hx,hw,hs,h⟩
    obtain ⟨t,k,hp,he,hl⟩ := full_upper hd x w hx hw hs
    exact (h t k hp he).trans hl

#print axioms nearest_nat
#print axioms fill_budget
#print axioms full_upper
#print axioms full_maximum

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

def nearest (u : ℝ) : ℕ :=
  if h : 0 ≤ u then (nearest_nat h).choose else 0

lemma near_spec {u : ℝ} (hu : 0 ≤ u) :
    -1/2 ≤ (nearest u:ℝ)-u ∧ (nearest u:ℝ)-u ≤ 1/2 := by
  rw [nearest,dif_pos hu]; exact (nearest_nat hu).choose_spec

-- 这一个自然数在所有整数中都使平方距离最小。
theorem closest_integer {u : ℝ} (hu : 0 ≤ u) (m : ℤ) :
    ((nearest u:ℝ)-u)^2 ≤ ((m:ℝ)-u)^2 := by
  obtain ⟨a,b⟩ := near_spec hu
  rcases lt_trichotomy m (nearest u:ℤ) with h|h|h
  · have e : (m:ℝ)+1 ≤ nearest u := by
      exact_mod_cast (show m+1 ≤ (nearest u:ℤ) by omega)
    nlinarith
  · rw [h,Int.cast_natCast]
  · have e : (nearest u:ℝ)+1 ≤ m := by
      exact_mod_cast (show (nearest u:ℤ)+1 ≤ m by omega)
    nlinarith

-- 论文的分段代价 g，包括 t=0 和 x=0。
def g (x t : ℝ) :=
  if x*t ≤ 1/2 then x else ((nearest (x*t):ℝ)-x*t)^2/(x*t^2)

theorem g_min {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    IsLeast {e : ℝ | ∃ k : ℕ, e = scaledError x t k / x} (g x t) := by
  rcases hx.eq_or_lt with e|xp
  · subst x
    simp [IsLeast,lowerBounds,g]
  rcases ht.eq_or_lt with e|tp
  · subst t
    have h : ∀ k, scaledError x 0 k/x = x := by
      intro k; simp only [scaledError,div_zero]; field_simp; ring
    simp [IsLeast,lowerBounds,g,h]
  have eq (k : ℕ) : scaledError x t k/x = ((k:ℝ)-x*t)^2/(x*t^2) := by
    unfold scaledError; field_simp
  unfold g
  split
  · next h =>
    refine ⟨⟨0,?_⟩,?_⟩
    · rw [eq,Nat.cast_zero]; field_simp; ring
    rintro _ ⟨k,rfl⟩
    rw [eq,le_div_iff₀ (by positivity)]
    by_cases a : k = 0
    · rw [a,Nat.cast_zero]; exact le_of_eq (by ring)
    have b : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [mul_nonneg (show (0:ℝ) ≤ k by positivity) (show 0 ≤ (k:ℝ)-2*x*t by linarith)]
  · refine ⟨⟨nearest (x*t),(eq _).symm⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using closest_integer (mul_nonneg xp.le tp.le) (k:ℤ)

theorem paper_upper (hd : 48 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      (∑ i, w i*g (x i) (t i)) ≤ candidate d := by
  obtain ⟨t,k,ht,hs,hl⟩ := full_upper hd x w hx hw hsum
  refine ⟨t,ht,hs,le_trans ?_ hl⟩
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((g_min (hx i) (ht i)).2 ⟨k i,rfl⟩) (hw i)

def paperBounds (d : ℕ) : Set ℝ :=
  {b | ∃ x w : Fin d → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
       ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 →
       b ≤ ∑ i, w i*g (x i) (t i)}

theorem paper_maximum (hd : 48 ≤ d) :
    IsGreatest (paperBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (full_maximum hd).1
    refine ⟨x,w,hx,hw,hs,?_⟩
    intro t hp he
    choose k hk using fun i => (g_min (hx i) (hp i)).1
    apply le_trans (h t k hp he)
    apply sum_le_sum
    intro i _
    rw [mul_div_assoc,hk]
  · rintro b ⟨x,w,hx,hw,hs,h⟩
    obtain ⟨t,hp,he,hl⟩ := paper_upper hd x w hx hw hs
    exact (h t hp he).trans hl

theorem one_maximum : IsGreatest (paperBounds 1) (1/2) := by
  have eq (t : Fin 1 → ℝ) : (∑ i, t i) = t 0 := by simp
  constructor
  · refine ⟨fun _ => 1/2,fun _ => 1,by intro; norm_num,by intro; norm_num,by simp,?_⟩
    intro t _ ht
    rw [eq] at ht
    norm_num [g,ht]
  · rintro b ⟨x,w,hx,_,hw,h⟩
    have e := h (fun _ => 1) (fun _ => zero_le_one) (by simp)
    rw [eq] at hw
    simp only [eq,hw,one_mul,g,mul_one] at e
    split at e
    · exact e.trans (by assumption)
    · next h =>
      have xp : 0 < x 0 := by linarith
      obtain ⟨a,c⟩ := near_spec (hx 0)
      apply e.trans
      rw [one_pow,mul_one,div_le_iff₀ xp]
      nlinarith only [a,c,h]

#print axioms closest_integer
#print axioms g_min
#print axioms paper_upper
#print axioms paper_maximum
#print axioms one_maximum

end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {n : ℕ}

def SSE (y : Fin n → ℝ) (u : ℝ) := ∑ i, (y i-u)^2

-- 组内平方误差分解，无须先除以样本量。
theorem sse_identity (y : Fin n → ℝ) {m : ℝ} (hm : (∑ i, y i) = n*m) (u : ℝ) :
    SSE y u = SSE y m + n*(u-m)^2 := by
  simp only [SSE,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_mul,← mul_sum,hm]
  ring

theorem two_label_bound (y : Fin n → ℝ) {m a b : ℝ}
    (hm : (∑ i, y i) = n*m) (h : ∀ i, (y i-a)*(y i-b) ≥ 0) :
    n*(m-a)*(b-m) ≤ SSE y m := by
  have hn := sum_nonneg (s:=univ) (fun i _ => h i)
  have e : (∑ i, (y i-a)*(y i-b)) = SSE y m - (n:ℝ)*(m-a)*(b-m) := by
    have t (i : Fin n) :
        (y i-a)*(y i-b) = (y i-m)^2+(2*m-a-b)*y i+(a*b-m^2) := by ring
    simp only [t,sum_add_distrib,← mul_sum,hm,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,SSE]
    ring
  exact sub_nonneg.mp (e ▸ hn : 0 ≤ SSE y m - (n:ℝ)*(m-a)*(b-m))

-- 如果均值不是某一行，寻找恰好夹住均值的两行，并把出现概率较小的一端放在后面。
theorem reduce_labels (hn : 0 < n) (y : Fin n → ℝ) {m : ℝ}
    (hm : (∑ i, y i) = n*m) :
    (∃ i, y i = m) ∨
    ∃ i j : Fin n, ∃ p : ℝ, 0 < p ∧ p ≤ 1/2 ∧
      m = y i+(y j-y i)*p ∧ n*(y j-y i)^2*p*(1-p) ≤ SSE y m := by
  classical
  by_cases eq : ∃ i, y i = m
  · exact Or.inl eq
  right
  push Not at eq
  let A := univ.filter fun i => y i < m
  let B := univ.filter fun i => m < y i
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have ea : A.Nonempty := by
    by_contra e
    have lt (i : Fin n) : m < y i := by
      have g : ¬ y i < m := fun h => e ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt g) (Ne.symm (eq i))
    have h := sum_lt_sum_of_nonempty ne (fun i _ => lt i)
    simp [hm] at h
  have eb : B.Nonempty := by
    by_contra e
    have lt (i : Fin n) : y i < m := by
      have g : ¬ m < y i := fun h => e ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt g) (eq i)
    have h := sum_lt_sum_of_nonempty ne (fun i _ => lt i)
    simp [hm] at h
  obtain ⟨i,hi,ha⟩ := exists_max_image A y ea
  obtain ⟨j,hj,hb⟩ := exists_min_image B y eb
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  have h : ∀ l, (y l-y i)*(y l-y j) ≥ 0 := by
    intro l
    rcases (eq l).lt_or_gt with t|t
    · have f := ha l (mem_filter.mpr ⟨mem_univ _,t⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have f := hb l (mem_filter.mpr ⟨mem_univ _,t⟩)
      exact mul_nonneg (by linarith) (by linarith)
  have bound := two_label_bound y hm h
  have diff : 0 < y j-y i := by linarith
  let p := (m-y i)/(y j-y i)
  have he : (y j-y i)*p = m-y i := mul_div_cancel₀ _ diff.ne'
  have hp : 0 < p := div_pos (by linarith) diff
  have hp' : p < 1 := (div_lt_one diff).mpr (by linarith)
  have prod : n*(y j-y i)^2*p*(1-p) = n*(m-y i)*(y j-m) := by
    unfold p; field_simp; ring
  rcases le_total p (1/2) with t|t
  · exact ⟨i,j,p,hp,t,by linarith,prod.le.trans bound⟩
  · refine ⟨j,i,1-p,by linarith,by linarith,by linarith,?_⟩
    linarith only [prod,bound]

-- 从分段函数回到选 m 个样本。所选两行分别重复 m-k 次和 k 次。
lemma grid_count {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m) :
    ∃ k : ℕ, k ≤ m ∧
      g (N*p) ((m:ℝ)/N) = N*((k:ℝ)/m-p)^2/p := by
  have nn : (0:ℝ) < N := by exact_mod_cast hN
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have mul : N*p*((m:ℝ)/N) = m*p := by field_simp
  unfold g
  rw [mul]
  split
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero,zero_div]; field_simp; ring
  · obtain ⟨_,hk⟩ := near_spec (show 0 ≤ (m:ℝ)*p by positivity)
    refine ⟨nearest (m*p),?_,?_⟩
    · exact_mod_cast (show (nearest (m*p):ℝ) ≤ m by nlinarith)
    · field_simp

theorem raw_group_grid (hn : 0 < n) (y : Fin n → ℝ) {u : ℝ}
    (hmean : (∑ i, y i) = n*u) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ ∀ N m : ℕ, 0 < N → 0 < m →
      ∃ (i j : Fin n) (k : ℕ), k ≤ m ∧
        N * (SSE y (y i+(y j-y i)*((k:ℝ)/m)) - SSE y u) ≤
          SSE y u * (g (N*p) ((m:ℝ)/N)/(1-p)) := by
  rcases reduce_labels hn y hmean with ⟨i,hi⟩ | ⟨i,j,p,hp,hp',he,hb⟩
  · refine ⟨0,le_rfl,by norm_num,?_⟩
    intro N m _ _
    exact ⟨i,i,0,Nat.zero_le _,by simp [hi,g]⟩
  refine ⟨p,hp.le,hp',?_⟩
  intro N m hN hm
  obtain ⟨k,hk,eq⟩ := grid_count hp hp' hN hm
  refine ⟨i,j,k,hk,?_⟩
  rw [sse_identity y hmean,eq]
  have pc : 0 < 1-p := by linarith
  have nn : (0:ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ N*((k:ℝ)/m-p)^2/p/(1-p) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hq)
  apply le_of_eq
  rw [he]; field_simp; ring

#print axioms sse_identity
#print axioms two_label_bound
#print axioms reduce_labels
#print axioms grid_count
#print axioms raw_group_grid

-- 每组可有不同的行数，标签允许重复。分母是所有组的最优平方误差之和。
theorem raw_grid_upper {d : ℕ} {size : Fin d → ℕ} (hsize : ∀ i, 0 < size i)
    (y : ∀ i, Fin (size i) → ℝ) (u : Fin d → ℝ)
    (hmean : ∀ i, (∑ a, y i a) = size i*u i)
    (hpos : 0 < ∑ i, SSE (y i) (u i)) :
    ∃ p w : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1/2) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ (N : ℕ) (m : Fin d → ℕ), 0 < N → (∀ i, 0 < m i) → (∑ i, m i) = N →
      ∃ (a b : ∀ i, Fin (size i)) (k : Fin d → ℕ), (∀ i, k i ≤ m i) ∧
        (N:ℝ)*((∑ i, SSE (y i) (y i (a i)+(y i (b i)-y i (a i))*((k i:ℝ)/m i))) -
        (∑ i, SSE (y i) (u i))) / (∑ i, SSE (y i) (u i)) ≤
        ∑ i, w i * (g (N*p i) ((m i:ℝ)/N)/(1-p i)) := by
  choose p hp hp' h using fun i => raw_group_grid (hsize i) (y i) (hmean i)
  let S := ∑ i, SSE (y i) (u i)
  let w := fun i => SSE (y i) (u i)/S
  refine ⟨p,w,fun i => ⟨hp i,hp' i⟩,?_,?_,?_⟩
  · intro i; exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hpos.le
  · simp only [w,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  intro N m hN hm _
  choose a b k hk hbound using fun i => h i N (m i) hN (hm i)
  refine ⟨a,b,k,hk,?_⟩
  rw [← sum_sub_distrib,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro i _
  apply le_trans (mul_le_mul_of_nonneg_right (hbound i) (inv_nonneg.mpr hpos.le))
  apply le_of_eq; unfold w S; ring

#print axioms raw_grid_upper

end GroupedSelection
end
