import Profiles
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000
variable {d : ℕ}

def ModePlan (x w : Fin d → ℝ) (B : ℝ) :=
  ∃ (t : Fin d → ℝ) (k : Fin d → Mode), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
    (∀ i, k i ≠ .zero → 0 < t i) ∧ (∀ i, k i = .one → 0 < x i) ∧
    (∑ i, w i*charge (x i) (t i) (k i)) ≤ B

lemma mode_spare {x w : Fin d → ℝ} (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, w i = 1) (hs : (∑ i, 1/x i) < 1) :
    ModePlan x w (1/2) := by
  let S := ∑ i, 1/x i
  have ne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => w i*x i) ne
  have uj : 1/x j ≤ S := single_le_sum (f:=fun i => 1/x i)
    (fun i _ => div_nonneg zero_le_one (hx i).le) (mem_univ j)
  have _ps : 0 < S := lt_of_lt_of_le (one_div_pos.mpr (hx j)) uj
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
  have wj : w j ≤ t j := by
    have a : w j*S ≤ 1/x j := by
      rw [le_div_iff₀ (hx j)]
      linarith only [hc]
    have b : w j ≤ 1 := (single_le_sum (f:=w) (fun i _ => hw i) (mem_univ j)).trans_eq hsum
    linarith only [a,tj,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hs.le)]
  have tp (i) : 0 < t i := by
    unfold t unitAt; split
    · exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (hx i)) (sub_nonneg.mpr hs.le)
    simpa using one_div_pos.mpr (hx i)
  refine ⟨t,fun i => if j = i then .any else .one,?_,?_,?_,?_,?_⟩
  · intro i
    apply add_nonneg (one_div_pos.mpr (hx i)).le
    unfold unitAt; split
    · exact sub_nonneg.mpr hs.le
    · exact le_rfl
  · simp [t,unitAt,sum_add_distrib,S]
  · exact fun i _ => tp i
  · exact fun i _ => hx i
  · rw [sum_eq_single j]
    · simp only [if_true,charge]
      have := tp j
      field_simp
      linarith
    · intro i _ hi
      simp [Ne.symm hi,t,unitAt,charge]
    · simp


lemma mode_trim {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∃ u : ℝ, ∃ l : Mode, 0 ≤ u ∧ u ≤ t ∧ (l ≠ .zero → 0 < u ∧ 0 < x ∧ l = .one) ∧
      charge x u l ≤ g x t := by
  obtain ⟨k,e⟩ := (g_min hx ht).1
  rw [e]
  by_cases h : x = 0 ∨ t = 0 ∨ k = 0
  · refine ⟨0,.zero,le_rfl,ht,by simp,?_⟩
    rcases h with h|h|h
    · simp [charge,h]
    · rcases hx.eq_or_lt with z|z
      · simp [charge,← z]
      simp only [charge,scaledError,h,div_zero,zero_sub,neg_sq]
      rw [sq,mul_div_cancel_right₀ _ z.ne']
    rcases hx.eq_or_lt with z|z
    · simp [charge,← z]
    simp only [charge,scaledError,h,Nat.cast_zero,zero_div,zero_sub,neg_sq]
    rw [sq,mul_div_cancel_right₀ _ z.ne']
  push Not at h
  have xp := lt_of_le_of_ne hx (Ne.symm h.1)
  have tp := lt_of_le_of_ne ht (Ne.symm h.2.1)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero h.2.2
  let u := min t (1/x)
  have up : 0 < u := lt_min tp (one_div_pos.mpr xp)
  refine ⟨u,.one,up.le,min_le_left _ _,fun _ => ⟨up,xp,rfl⟩,?_⟩
  unfold charge scaledError
  apply div_le_div_of_nonneg_right _ hx
  unfold u
  rcases le_total t (1/x) with a|a
  · rw [min_eq_left a]
    have xt : x ≤ 1/t := by rwa [le_div_iff₀ tp,mul_comm,← le_div_iff₀ xp]
    exact pow_le_pow_left₀ (sub_nonneg.mpr xt)
      (sub_le_sub_right (div_le_div_of_nonneg_right kp ht) _) 2
  rw [min_eq_right a,one_div,one_div,inv_inv,sub_self,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

lemma make_modes (hd : 0 < d) {x w : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) {B : ℝ} (hb : continuum d < B) :
    ModePlan x w B := by
  obtain ⟨t,ht,ts,g⟩ := approach_upper hd hb w hw sw x hx
  choose u k hu ut hk e using fun i => mode_trim (hx i) (ht i)
  have c : ∑ i, w i*charge (x i) (u i) (k i) ≤ B :=
    (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (e i) (hw i))).trans g
  have su := (sum_le_sum (s:=univ) (fun i _ => ut i)).trans_eq ts
  by_cases z : ∃ j, k j = .zero
  · obtain ⟨j,hj⟩ := z
    let v := fun i => u i + unitAt j (1-∑ i, u i) i
    have uv (i) : u i ≤ v i := by unfold v unitAt; split <;> linarith
    refine ⟨v,k,fun i => (hu i).trans (uv i),by simp [v,unitAt,sum_add_distrib],
      fun i h => (hk i h).1.trans_le (uv i),
      fun i h => (hk i (by rw [h]; decide)).2.1,?_⟩
    apply le_trans _ c
    exact le_of_eq (sum_congr rfl fun i _ => by
      by_cases b : j = i
      · subst i; simp [hj,charge]
      simp [v,unitAt,b])
  push Not at z
  have xp (i) := (hk i (z i)).2.1
  have up (i) := (hk i (z i)).1
  rcases lt_or_ge (∑ i, 1/x i) 1 with a|a
  · obtain ⟨v,l,h,f,q,r,b⟩ := mode_spare hd hw xp sw a
    exact ⟨v,l,h,f,q,r,b.trans ((le_csSup (paper_bdd hd) (half_mem hd)).trans hb.le)⟩


  let f := fun i => min (u i) (1/x i)
  let S := ∑ i, 1/x i
  let A := ∑ i, f i
  have aa : A ≤ 1 := (sum_le_sum (fun i _ => min_le_left (u i) (1/x i))).trans su
  let r := (1-A)/(S-A)
  have ss : 1 ≤ S := a
  have rp : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have r1 : r ≤ 1 := by
    rcases (show 0 ≤ S-A by linarith).eq_or_lt with e|e
    · simp [r,← e]
    exact (div_le_one e).mpr (by linarith)
  let v := fun i => f i+r*(1/x i-f i)
  have bounds (i : Fin d) : 0 < v i ∧ f i ≤ v i ∧ v i ≤ 1/x i := by
    have pos : 0 < f i := lt_min (up i) (one_div_pos.mpr (xp i))
    have b : f i ≤ 1/x i := min_le_right _ _
    unfold v
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
  refine ⟨v,k,fun i => (bounds i).1.le,?_,fun i _ => (bounds i).1,fun i _ => xp i,?_⟩
  · simp only [v,sum_add_distrib,← mul_sum,sum_sub_distrib]
    change A+r*(S-A) = 1
    rcases (show 0 ≤ S-A by linarith).eq_or_lt with e|e
    · rw [← e]; linarith
    unfold r; rw [div_mul_cancel₀ _ e.ne']; ring
  apply le_trans _ c
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rw [(hk i (z i)).2.2,charge,charge]
  apply div_le_div_of_nonneg_right _ (hx i)
  obtain ⟨vi,l,h⟩ := bounds i
  have xi := xp i
  have q : x i ≤ 1/v i := by rwa [le_div_iff₀ vi,mul_comm,← le_div_iff₀ xi]
  rcases le_total (u i) (1/x i) with b|b
  · have uv : u i ≤ v i := by simpa only [f,min_eq_left b] using l
    exact pow_le_pow_left₀ (sub_nonneg.mpr q)
      (sub_le_sub_right (one_div_le_one_div_of_le (up i) uv) _) 2
  have v1 : 1/x i ≤ v i := by simpa only [f,min_eq_right b] using l
  rw [le_antisymm h v1,one_div,one_div,inv_inv,sub_self]
  simp [sq_nonneg]

lemma charge_limit {x t : ℝ} {X T : ℕ → ℝ} {k : Mode}
    (hx : Tendsto X atTop (𝓝 x)) (ht : Tendsto T atTop (𝓝 t))
    (tp : k ≠ .zero → 0 < t) (xp : k = .one → 0 < x) :
    Tendsto (fun n => charge (X n) (T n) k) atTop (𝓝 (charge x t k)) := by
  cases k with
  | zero => exact hx
  | one => exact (((tendsto_const_nhds.div ht (tp (by decide)).ne').sub hx).pow 2).div hx (xp rfl).ne'
  | any => exact tendsto_const_nhds.div (tendsto_const_nhds.mul ht) (mul_pos (by norm_num : (0:ℝ) < 2) (tp (by decide))).ne'

lemma positive_modes (hd : 0 < d) {x w : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1) {B : ℝ} (hb : continuum d < B) :
    ∃ (t : Fin d → ℝ) (k : Fin d → Mode), (∀ i, 0 < t i) ∧ (∑ i, t i) = 1 ∧
      (∀ i, k i = .one → 0 < x i) ∧ (∑ i, w i*charge (x i) (t i) (k i)) < B := by
  obtain ⟨C,hc,cb⟩ := exists_between hb
  obtain ⟨u,k,hu,s,p,z,l⟩ := make_modes hd hx hw sw hc
  let a := fun n : ℕ => 1/((n:ℝ)+1)
  have al : Tendsto a atTop (𝓝 0) :=
    (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_div_atTop 1
  let r := fun n i => (u i + a n)/(1 + d*a n)
  have rl (i) : Tendsto (fun n => r n i) atTop (𝓝 (u i)) := by
    have den := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(d:ℝ))).mul al)
    simpa [r,Pi.div_def] using ((tendsto_const_nhds (x:=u i)).add al).div den (by simp)
  have q := tendsto_finsetSum univ fun i _ => (tendsto_const_nhds (x:=w i)).mul
    (charge_limit (tendsto_const_nhds (x:=x i)) (rl i) (p i) (z i))
  obtain ⟨n,b⟩ := (q.eventually (Iio_mem_nhds (l.trans_lt cb))).exists
  have ap : 0 < a n := by unfold a; positivity
  exact ⟨r n,k,fun i => div_pos (add_pos_of_nonneg_of_pos (hu i) ap) (by positivity),
    by unfold r; simp only [div_eq_mul_inv]; rw [← sum_mul,sum_add_distrib,s,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)],z,b⟩

end GroupedSelection
end
