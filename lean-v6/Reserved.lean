import GlobalSecond

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1000000
variable {d : ℕ}

lemma reserved_plan (hd : 8 ≤ d) {v y : Fin d → ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) :
    Plan v y (remain (candidate d) v) := by
  rcases lt_or_ge d 48 with h|h
  · exact middle_plan hd h hv hy
  obtain ⟨a,s,b,l,_,u,g⟩ := selection_plan h hv hy
  refine ⟨a,s,b,l,u.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)),g⟩
  have e : ((erased v).card:ℝ)/4 ≤ spread v (1/2) := by
    calc
      _ = ∑ _i ∈ erased v, (1:ℝ)/4 := by rw [sum_const,nsmul_eq_mul]; ring
      _ = ∑ i ∈ erased v, (v i-1/2)^2 := sum_congr rfl fun i hi => by
        rw [(mem_filter.mp hi).2]; norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold budget remain
  split
  · next t =>
    have z : (erased v).card < 1 := by exact_mod_cast
      (show ((erased v).card:ℝ) < 1 by linarith)
    simp [show (erased v).card = 0 by omega]
  linarith

/-- Set aside S. The remaining groups use at most 1 - |S|/(9K)
and their loss is at most K times their (unnormalised) weight. -/
theorem reserved_budget (hd : 8 ≤ d) (S : Finset (Fin d)) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) ∧
      (∑ i ∈ Sᶜ, t i) ≤ 1 - S.card/(9*candidate d) ∧
      (∑ i ∈ Sᶜ, w i * scaledError (x i) (t i) (k i) / x i) ≤
        (∑ i ∈ Sᶜ, w i)*candidate d := by
  let K := candidate d
  have kp : 0 < K := by unfold K; linarith [(all_band hd).2.2.1]
  let v := fun i => if i ∈ S then (1:ℝ) else cost K (x i)
  let y := fun i => if i ∈ S then (0:ℝ) else gain K (x i) (w i)
  have hv (i) : 1/9 ≤ v i ∧ v i ≤ 1 := by
    unfold v; split
    · norm_num
    exact costs kp
  have hy (i) : 0 ≤ y i := by
    unfold y gain
    split
    · exact le_rfl
    split
    · exact mul_nonneg (hw i) (hx i)
    exact le_rfl
  obtain ⟨a,s,ha,hs,b,g⟩ := reserved_plan hd hv hy
  choose t k ht ht' hL using fun i => choose_one kp (hx i) (hw i) (ha i) hs
  have sp : 0 < s := by linarith
  refine ⟨t,k,ht,?_,?_⟩
  · have h := sum_le_sum (s:=Sᶜ) (fun i _ => ht' i)
    rw [← mul_sum,sum_add_distrib,← sum_mul] at h
    have dv : ∑ i ∈ Sᶜ, cost K (x i)*a i ≤ dot v a := by
      calc
        _ = ∑ i ∈ Sᶜ, v i*a i := sum_congr rfl fun i hi => by simp [v,mem_compl.mp hi]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
          rcases ha i with e|e <;> rw [e] <;> linarith [(hv i).1]
    let f := fun i => if v i = 1 then (1:ℝ)/9 else 0
    have costS : ∑ i ∈ S, f i = (S.card:ℝ)/9 := by
      calc
        _ = ∑ _i ∈ S, (1:ℝ)/9 := sum_congr rfl fun i hi => by simp [f,v,hi]
        _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
    have tot : ∑ i, f i = ((erased v).card:ℝ)/9 := by
      unfold f
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      unfold erased; ring
    have re : ∑ i ∈ Sᶜ, reserve K (x i) ≤ ∑ i ∈ Sᶜ, f i := by
      apply sum_le_sum
      intro i hi
      unfold f v reserve
      rw [if_neg (mem_compl.mp hi)]
      split
      · next e =>
        have eq : cost K (x i) = 1 := if_neg (fun z => (not_lt.mpr z.2) e.2)
        rw [if_pos eq]; exact e.2.le
      split <;> norm_num
    have rt : (∑ i ∈ Sᶜ, reserve K (x i)) + (S.card:ℝ)/9 + remain K v ≤ K := by
      unfold remain
      linarith only [re,costS,tot,sum_add_sum_compl S f]
    apply le_of_mul_le_mul_left _ (mul_pos kp sp)
    change K*s*(∑ i ∈ Sᶜ, t i) ≤ K*s*(1-S.card/(9*K))
    rw [show K*s*(1-S.card/(9*K)) = K*s-S.card/9*s by field_simp]
    change dot v a ≤ remain K v*s at b
    linarith only [h,b,dv,mul_le_mul_of_nonneg_right rt sp.le]
  have h := sum_le_sum (s:=Sᶜ) (fun i _ => hL i)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul] at h
  have e (f : Fin d → ℝ) : ∑ i, y i*f i = ∑ i ∈ Sᶜ, gain K (x i) (w i)*f i := by
    rw [← sum_add_sum_compl S]
    rw [sum_eq_zero (s:=S) (fun i hi => by simp [y,hi]),zero_add]
    exact sum_congr rfl fun i hi => by simp [y,mem_compl.mp hi]
  unfold target dot at g
  rw [e,e] at g
  have eq : ∑ i ∈ Sᶜ, gain K (x i) (w i)*(1-v i) =
      ∑ i ∈ Sᶜ, gain K (x i) (w i)*(1-cost K (x i)) :=
    sum_congr rfl fun i hi => by simp [v,mem_compl.mp hi]
  rw [eq] at g
  exact h.trans (by linarith only [g])

lemma full_reserved (hd : 8 ≤ d) (S : Finset (Fin d)) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      (∀ i ∈ S, 1/(9*candidate d) ≤ t i) ∧
      (∑ i ∈ Sᶜ, w i * scaledError (x i) (t i) (k i) / x i) ≤
        (∑ i ∈ Sᶜ, w i)*candidate d := by
  obtain ⟨t,k,ht,b,c⟩ := reserved_budget hd S hx hw
  rcases S.eq_empty_or_nonempty with e|⟨j,hj⟩
  · subst S
    simp only [compl_empty,card_empty,Nat.cast_zero,zero_div,sub_zero,hs,one_mul] at b c
    obtain ⟨r,m,hr,s,l⟩ := fill_budget (k:=k) (by omega) hx hw hs ⟨ht,b⟩
    have kp : 5/18 ≤ candidate d := by linarith [(all_band hd).2.2.1]
    refine ⟨r,m,hr,s,by simp,?_⟩
    simp only [compl_empty,hs,one_mul]
    exact l.trans (max_le c kp)
  let a := 1/(9*candidate d)
  have kp : 0 < candidate d := by linarith [(all_band hd).2.2.1]
  have ap : 0 < a := by unfold a; positivity
  let r := fun i => if i ∈ S then a else t i
  have rt (i) (hi : i ∈ Sᶜ) : r i = t i := if_neg (mem_compl.mp hi)
  have sm : ∑ i, r i ≤ 1 := by
    rw [← sum_add_sum_compl S, sum_congr rfl rt]
    have eq : ∑ i ∈ S, r i = (S.card:ℝ)/(9*candidate d) := by
      calc
        _ = ∑ _i ∈ S, a := sum_congr rfl fun i hi => if_pos hi
        _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold a; ring
    linarith
  let u := fun i => r i + if i = j then 1-∑ l, r l else 0
  have ru (i) : r i ≤ u i := by unfold u; split <;> linarith
  refine ⟨u,k,fun i => le_trans ?_ (ru i),?_,fun i hi => ?_,?_⟩
  · unfold r; split
    · exact ap.le
    exact ht i
  · unfold u; rw [sum_add_distrib]; simp
  · exact le_trans (le_of_eq (if_pos hi).symm) (ru i)
  apply le_trans _ c
  apply sum_le_sum
  intro i hi
  have ne : i ≠ j := by intro e; subst i; exact mem_compl.mp hi hj
  simp only [u,if_neg ne,add_zero,rt i hi,le_refl]

lemma round_full {N : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hs : ∑ i, t i = 1) (hb : 0 < (N:ℝ)-d) :
    ∃ m : Fin d → ℕ, (∑ i, m i) = N ∧ (∀ i, 0 < m i) ∧
      ∀ i, ((N:ℝ)-d)*t i ≤ m i ∧ (m i:ℝ) ≤ ((N:ℝ)-d)*t i+2 := by
  obtain ⟨m,s,p,_,e⟩ := round_active (N:=N) univ (fun i => ((N:ℝ)-d)*t i+1)
    (fun i _ => le_add_of_nonneg_left (mul_nonneg hb.le (ht i)))
    (by rw [sum_add_distrib,← mul_sum,hs,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring)
  refine ⟨m,s,p,fun i => ?_⟩
  obtain ⟨l,u⟩ := abs_le.mp (e i (mem_univ i))
  constructor <;> linarith

end GroupedSelection
end
