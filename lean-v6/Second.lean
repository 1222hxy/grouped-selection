import Base
import Mathlib.Topology.Instances.Real.Lemmas

/-! A supporting plane at the two tied counts. Errors are multiplied by d*a. -/
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 800000
variable {d j r : ℕ}

def freq (d : ℕ) := switch (index d)
def slope (a r : ℝ) := 2 * (r-a) * r^2
def shift (d : ℕ) :=
  let j : ℝ := index d
  let a := freq d
  (d:ℝ) - j - 1 - slope a j / (slope a (j+1) - slope a j)
def extra (d : ℕ) := ((d:ℝ) - index d - shift d) * slope (freq d) (index d)
def nextCoeff (d : ℕ) := (freq d + shift d) * candidate d + extra d / (d * freq d)

theorem freq_lt (hd : 4 ≤ d) : 0 < freq d ∧ freq d < index d := by
  obtain ⟨p,_,_,e⟩ := switch_spec (index_range hd).1
  have h : (2:ℝ) ≤ index d := by exact_mod_cast (index_range hd).1
  refine ⟨p,?_⟩
  change switch (index d) < _
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*(index d:ℝ)+2 by positivity)
  rw [e]
  nlinarith

theorem balance (hd : 4 ≤ d) :
    extra d = ((d:ℝ) - ((index d:ℝ)+1) - shift d) * slope (freq d) ((index d:ℝ)+1) := by
  let k : ℝ := index d
  let a := freq d
  have hk : a < k := (freq_lt hd).2
  have kp : 0 < k := (freq_lt hd).1.trans hk
  have h : slope a k < slope a (k+1) := by
    unfold slope
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 2*(k-a) < 2*(k+1-a) by linarith) (sq_pos_of_pos kp))
      (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have he := div_mul_cancel₀ (slope a k) (sub_pos.mpr h).ne'
  unfold extra shift
  dsimp only
  unfold k a at he
  linarith only [he]

theorem coeff_eight : shift 8 = 1471/549 ∧ nextCoeff 8 = 4649341/401868 := by
  norm_num [nextCoeff,extra,shift,slope,freq,candidate,index,switch]

lemma strict_few (hd : 4 ≤ d) {r : ℝ} (hr : r ≤ freq d) :
    branch d (freq d) (index d) < (d-r)*(freq d)^2 := by
  obtain ⟨p,q⟩ := freq_lt hd
  have e : 3*(index d:ℝ) ≤ 4*freq d := (switch_spec (index_range hd).1).2.2.1
  have h : 0 < (freq d)^2 + freq d*index d - (index d:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ 4*freq d+3*(index d:ℝ) by positivity),
      mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ (index d:ℝ) by positivity),
      sq_pos_of_pos (p.trans q)]
  unfold branch
  linarith only [mul_pos (sub_pos.mpr q) h,
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (freq d))]

lemma strict_branch (hd : 4 ≤ d) (ne : r ≠ index d) (ns : r ≠ index d+1) :
    branch d (freq d) (index d) < branch d (freq d) r := by
  have f : 0 < ((r:ℝ)-index d)*((r:ℝ)-index d-1) := by
    rcases lt_or_gt_of_ne ne with h|h
    · have e : (r:ℝ) < index d := by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have e : ((index d:ℝ)+1) < r := by exact_mod_cast (show index d+1 < r by omega)
      exact mul_pos (by linarith) (by linarith)
  apply sub_pos.mp
  unfold freq
  rw [branch_gap _ (index_range hd).1]
  exact mul_pos f (by linarith [(switch_spec (index_range hd).1).2.1, Nat.cast_nonneg (α:=ℝ) r])

/-- A finite gap absorbs any fixed first-order correction. -/
lemma absorb_gap {a b c u v : ℝ} (h : a < b) :
    ∀ᶠ N : ℕ in atTop, a + u/((N:ℝ)-c) ≤ b + v/((N:ℝ)-c) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)-c) atTop atTop :=
    tendsto_atTop.2 (fun b => by
      have l : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [l.eventually (eventually_ge_atTop (b+c))] with n hn
      exact le_sub_iff_add_le.mpr hn)
  have lim (z : ℝ) : Tendsto (fun N : ℕ => z/((N:ℝ)-c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have l : Tendsto (fun N : ℕ => a + u/((N:ℝ)-c)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add (lim u)
  have g : Tendsto (fun N : ℕ => b + v/((N:ℝ)-c)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add (lim v)
  exact (l.eventually_lt g h).mono fun _ e => e.le

def correction (d r : ℕ) := ((d:ℝ)-r-shift d) * slope (freq d) r
def targetSum (d N : ℕ) :=
  branch d (freq d) (index d) + extra d / ((N:ℝ)-shift d)

theorem all_branches (hd : 4 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r ≤ d →
    ( (r:ℝ) ≤ freq d → targetSum d N ≤ ((d:ℝ)-r)*(freq d)^2 ) ∧
    targetSum d N ≤ branch d (freq d) r + correction d r / ((N:ℝ)-shift d) := by
  suffices h : ∀ᶠ N : ℕ in atTop, ∀ i : Fin (d+1),
      ((i.val:ℝ) ≤ freq d → targetSum d N ≤ ((d:ℝ)-i.val)*(freq d)^2) ∧
      targetSum d N ≤ branch d (freq d) i.val + correction d i.val / ((N:ℝ)-shift d) from
    h.mono fun _ z r hr => z ⟨r,by omega⟩
  rw [Filter.eventually_all]
  intro i
  generalize i.val = r
  apply Filter.Eventually.and
  · by_cases hr : (r:ℝ) ≤ freq d
    · filter_upwards [absorb_gap (c:=shift d) (u:=extra d) (v:=0) (strict_few hd hr)] with n h
      exact fun _ => by simpa [targetSum] using h
    exact Eventually.of_forall (fun n h => (hr h).elim)
  by_cases he : r = index d ∨ r = index d + 1
  · have eq : correction d r = extra d := by
      rcases he with h|h
      · subst r; rfl
      subst r
      unfold correction
      push_cast
      exact (balance hd).symm
    exact Eventually.of_forall fun n => by
      rw [eq]; exact add_le_add (branch_min d (index_range hd).1 r) le_rfl
  push Not at he
  exact absorb_gap (strict_branch hd he.1 he.2)


lemma active_count {N : ℕ} (s : Finset (Fin d)) (m : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (sm : ∑ i, m i = N) :
    (∑ i ∈ s, (m i:ℝ)) ≤ (N:ℝ) - ((d:ℝ)-s.card) := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun i => (m i:ℝ)-1)
    (subset_univ s) (fun i _ _ => sub_nonneg.mpr (show (1:ℝ) ≤ m i by exact_mod_cast hm i))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum,sm] at h
  rw [← Nat.cast_sum]; linarith

theorem discrete_support {N : ℕ} (m k : Fin d → ℕ)
    (hm : ∀ i, 0 < m i) (sm : ∑ i, m i = N)
    (hp : 0 < (N:ℝ)-shift d) (s : Finset (Fin d)) (hs : ∀ i ∈ s, 0 < k i)
    (ha : freq d ≤ (s.card:ℝ)) :
    (s.card:ℝ)*((s.card:ℝ)-freq d)^2 + correction d s.card / ((N:ℝ)-shift d) ≤
      ∑ i ∈ s, scaledError (freq d) ((m i:ℝ)/((N:ℝ)-shift d)) (k i) := by
  let r : ℝ := s.card
  let a := freq d
  let H := (N:ℝ)-shift d
  have p : 0 < H := hp
  let t := fun i => (m i:ℝ)/H
  have budget : ((d:ℝ)-r-shift d)/H ≤ 1 - ∑ i ∈ s, t i := by
    unfold t
    rw [show (∑ i ∈ s, (m i:ℝ)/H) = (∑ i ∈ s, (m i:ℝ))/H by simp only [div_eq_mul_inv,← sum_mul]]
    apply le_sub_iff_add_le.mpr
    rw [← add_div,div_le_iff₀ p]
    unfold H r
    linarith [active_count s m hm sm]
  have pos : 0 ≤ r-a := sub_nonneg.mpr ha
  calc
    _ = r*(r-a)^2 + slope a r * (((d:ℝ)-r-shift d)/H) := by
      unfold correction r a H; ring
    _ ≤ r*(r-a)^2 + slope a r * (1 - ∑ i ∈ s, t i) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left budget (by unfold slope; positivity))
    _ = ∑ i ∈ s, ((r-a)^2 + 2*(r-a)*(r-r^2*t i)) := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum]
      simp only [sum_const,nsmul_eq_mul,r,slope]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have e : (0:ℝ) < m i := by exact_mod_cast hm i
      exact supporting_line (div_pos e p) (hs i hi) ha

theorem shifted_lower (hd : 4 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ m k : Fin d → ℕ, (∀ i, 0 < m i) → (∑ i, m i) = N →
      targetSum d N ≤ ∑ i, scaledError (freq d) ((m i:ℝ)/((N:ℝ)-shift d)) (k i) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [all_branches hd,hN.eventually (eventually_gt_atTop (shift d))] with N b h
  intro m k hm sm
  let s := univ.filter fun i => 0 < k i
  have e : ∀ i, i ∉ s →
      scaledError (freq d) ((m i:ℝ)/((N:ℝ)-shift d)) (k i) = (freq d)^2 := by
    intro i hi
    have z : k i = 0 := Nat.eq_zero_of_not_pos fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩)
    simp [scaledError,z]
  rw [split_sum s _ _ e]
  obtain ⟨few,many⟩ := b s.card (by simpa using card_le_univ s)
  rcases le_total (s.card:ℝ) (freq d) with a|a
  · exact (few a).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  apply many.trans
  unfold branch
  rw [add_assoc]
  exact add_le_add le_rfl (discrete_support m k hm sm (sub_pos.mpr h) s
    (fun _ hi => (mem_filter.mp hi).2) a)

def lowerCurve (d N : ℕ) :=
  (candidate d + (extra d / (d * freq d))/((N:ℝ)-shift d)) / ((N:ℝ)-shift d-freq d)

theorem shifted_ratio (hd : 4 ≤ d) :
    ∀ᶠ N : ℕ in atTop, ∀ m k : Fin d → ℕ, (∀ i, 0 < m i) → (∑ i, m i) = N →
      let p := freq d / ((N:ℝ)-shift d)
      lowerCurve d N ≤ (risk p (predict m k)-p*(1-p))/(p*(1-p)) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [shifted_lower hd,hN.eventually (eventually_gt_atTop (shift d+freq d))] with N b h
  have ap := (freq_lt hd).1
  have hp : 0 < (N:ℝ)-shift d := by linarith
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  intro m k hm sm p
  have pp : 0 < p := div_pos ap hp
  have pu : p < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have ep : ((N:ℝ)-shift d)*p = freq d := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  rw [scale_identity dp hp pp pu,ep,uniform_loss dp ap]
  apply (le_div_iff₀ (sub_pos.mpr pu)).mpr
  apply (le_div_iff₀ (mul_pos dp ap)).mpr
  apply le_trans _ (b m k hm sm)
  have hn : 0 < (N:ℝ)-shift d-freq d := by linarith
  have e : candidate d = branch d (freq d) (index d) / ((d:ℝ)*freq d) := candidate_eq hd
  unfold p lowerCurve targetSum
  rw [e]
  apply le_of_eq
  field_simp

end GroupedSelection
end
