import LowerRows
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1100000
variable {d N : ℕ} {κ : ℝ} {r : Rule}

lemma line_witness (hd : 0 < d) {c η : ℝ} (hc : 5/18 < c)
    {x w : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (sw : ∑ i, w i = 1)
    (lo : ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 →
      c ≤ ∑ i, w i*g (x i) (t i))
    {m : Fin d → ℕ} {F : (Fin d → ℕ) → Prop} (hf : F m)
    (size : ∀ i, r.admitSize N (m i)) (hk : 1 ≤ κ)
    (hh : 0 < (N:ℝ)+d*κ)
    (h : ∀ i, RealizesLower (m i) κ ((N:ℝ)+d*κ) (x i) η) :
    κ/((N:ℝ)+d*κ)*(c-η) ∈ lineBounds r d N κ F := by
  choose R hp en hl using h
  let D : Design d κ := ⟨m,R,hp,w,hw,sw,fun i => Or.inr (en i)⟩
  refine ⟨D,hf,size,?_⟩
  intro a v ha b sel
  have s (i) : (R i).attain (a i) (v i) := by
    obtain ⟨z,u,p,e,_⟩ := sel i
    exact ⟨z,u,p,e⟩
  choose t k ht tb tl using fun i => hl i (a i) (v i) (ha i) (s i)
  let H := (N:ℝ)+d*κ
  have f : feasible t := by
    refine ⟨ht,(sum_le_sum (s:=univ) (fun i _ => tb i)).trans ?_⟩
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Nat.cast_sum]
    rw [← div_eq_mul_inv]
    exact (div_le_one hh).mpr (by gcongr; exact b.1)
  obtain ⟨u,j,hu,su,e⟩ := fill_budget (k:=k) hd hx hw sw f
  have a1 : c ≤ generalLoss x w u j := (lo u hu su).trans (sum_le_sum fun i _ => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((g_min (hx i) (hu i)).2 ⟨j i,rfl⟩) (hw i))
  have a2 := (le_max_iff.mp (a1.trans e)).resolve_right hc.not_ge
  have a3 : generalLoss x w t k ≤ H/κ * (∑ i, w i*(v i)^2) + η := by
    have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (tl i) (hw i))
    unfold generalLoss
    simp only [mul_div_assoc]
    apply z.trans
    simp only [mul_add,sum_add_distrib,← sum_mul,sw,one_mul]
    apply le_of_eq
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have kp : 0 < κ := by linarith
  change κ/H*(c-η) ≤ ∑ i, w i*(v i)^2
  rw [div_mul_eq_mul_div,div_le_iff₀ hh]
  have z : c-η ≤ H/κ * (∑ i, w i*(v i)^2) := by linarith only [a2,a3]
  rw [div_mul_eq_mul_div,le_div_iff₀ kp] at z
  linarith only [z]

def DenseSizes (d : ℕ) (m : ℕ → Fin d → ℕ) : Prop :=
  ∀ i, (∀ᶠ n in atTop, n ≤ m n i) ∧ Tendsto (fun n : ℕ => (n:ℝ)/m n i) atTop (𝓝 0)

def EventuallyLower (κ : ℕ → ℝ) (S : ℕ → Set ℝ) (C : ℝ) :=
  ∀ a < C, ∀ᶠ n : ℕ in atTop, ∃ b ∈ S n, a < (n:ℝ)/κ n*b

def EventuallyUpper (κ : ℕ → ℝ) (S : ℕ → Set ℝ) (C : ℝ) :=
  ∀ a > C, ∀ᶠ n : ℕ in atTop, ∀ b ∈ S n, (n:ℝ)/κ n*b ≤ a

lemma asymptotic_join {κ : ℕ → ℝ} {S : ℕ → Set ℝ} {C : ℝ}
    (hk : ∀ n, 1 ≤ κ n) (l : EventuallyLower κ S C) (u : EventuallyUpper κ S C) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n*sSup (S n)) atTop (𝓝 C) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [l (C-ε) (by linarith),u (C+ε/2) (by linarith),eventually_gt_atTop 0]
    with n low high np
  have p : 0 < (n:ℝ)/κ n := div_pos (by exact_mod_cast np) (by linarith [hk n])
  have bnd : (C+ε/2)/((n:ℝ)/κ n) ∈ upperBounds (S n) :=
    fun _ h => (le_div_iff₀ p).mpr (by rw [mul_comm]; exact high _ h)
  obtain ⟨b,hb,t⟩ := low
  have v := (le_div_iff₀ p).mp (csSup_le ⟨b,hb⟩ bnd)
  have z := mul_le_mul_of_nonneg_left (le_csSup ⟨_,bnd⟩ hb) p.le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith


theorem common_lower (hd : 0 < d) (r : Rule) {κ : ℕ → ℝ}
    (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0))
    {m : ℕ → Fin d → ℕ} (dense : DenseSizes d m)
    (F : ℕ → (Fin d → ℕ) → Prop) (hf : ∀ n, F n (m n)) :
    EventuallyLower κ (fun n => lineBounds r d n (κ n) (F n)) (continuum d) := by
  intro a ha
  have half : 1/2 ≤ continuum d := le_csSup (paper_bdd hd) (half_mem hd)
  obtain ⟨c,hc,ac⟩ := exists_lt_of_lt_csSup
    (show (paperBounds d).Nonempty from ⟨_,half_mem hd⟩)
    (show max a (5/18) < sSup (paperBounds d) from max_lt ha (by
      change 5/18 < continuum d; linarith))
  obtain ⟨x,w,hx,hw,sw,lo⟩ := hc
  obtain ⟨ac,cc⟩ := max_lt_iff.mp ac
  let η := (c-a)/2
  have ep : 0 < η := by unfold η; linarith
  let H := fun n : ℕ => (n:ℝ)+d*κ n
  have nn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have kp (n) : 0 < κ n := by linarith [hk n]
  have ge (n : ℕ) : (n:ℝ) ≤ H n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (kp n).le)
  have ht : Tendsto H atTop atTop := tendsto_atTop_mono ge nn
  have rat : Tendsto (fun n : ℕ => H n/n) atTop (𝓝 1) := by
    have l := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(d:ℝ))).mul kl)
    rw [mul_zero,add_zero] at l
    apply l.congr'
    filter_upwards [nn.eventually (eventually_gt_atTop 0)] with n np
    unfold H
    rw [add_div,div_self np.ne',mul_div_assoc]
  have rk : Tendsto (fun n => κ n/H n) atTop (𝓝 0) := by
    have l := kl.div rat one_ne_zero
    rw [zero_div] at l
    apply l.congr'
    filter_upwards [nn.eventually (eventually_gt_atTop 0)] with n np
    exact div_div_div_cancel_right₀ np.ne' _ _
  have each (i) : ∀ᶠ n in atTop, n ≤ m n i ∧
      RealizesLower (m n i) (κ n) (H n) (x i) η := by
    have size : Tendsto (fun n => H n/m n i) atTop (𝓝 0) := by
      have l := rat.mul (dense i).2
      rw [mul_zero] at l
      apply l.congr'
      filter_upwards [nn.eventually (eventually_gt_atTop 0)] with n np
      field_simp
    have tiny := rk.mul (tendsto_const_nhds (x:=x i^2))
    rw [zero_mul] at tiny
    filter_upwards [(dense i).1,eventually_gt_atTop 1,ht.eventually (eventually_gt_atTop (x i)),
      size.eventually (Iio_mem_nhds (half_pos ep)),tiny.eventually (Iio_mem_nhds (half_pos ep))]
      with n h np u b g
    exact ⟨h,lower_rows (by omega) (hk n) ((hx i).trans_lt u) (hx i) u ep b (le_of_lt g)⟩
  have rat' := (tendsto_const_nhds (x:=c-η)).div rat one_ne_zero
  rw [div_one] at rat'
  filter_upwards [eventually_all.mpr each,nn.eventually (eventually_gt_atTop 0),
    rat'.eventually (Ioi_mem_nhds (show a < c-η by unfold η; linarith))] with n h np l
  have hp := np.trans_le (ge n)
  refine ⟨_,line_witness hd cc hx hw sw lo (hf n) (r:=r) (fun i _ => (h i).1)
    (hk n) hp (fun i => (h i).2),?_⟩
  change a < (n:ℝ)/κ n*(κ n/H n*(c-η))
  have p := kp n
  rw [show (n:ℝ)/κ n*(κ n/H n*(c-η)) = (c-η)/(H n/n) by field_simp]
  exact l

lemma free_lower (hd : 0 < d) (r : Rule) {κ : ℕ → ℝ}
    (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    EventuallyLower κ (fun n => lineBounds r d n (κ n)) (continuum d) := by
  apply common_lower hd r hk kl (m:=fun n _ => n*n) _ (fun _ _ => True) (fun _ => trivial)
  intro i
  constructor
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Nat.le_mul_of_pos_right n hn
  have l := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul]
  field_simp

end GroupedSelection
end
