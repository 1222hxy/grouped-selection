import Central
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1100000
variable {m : ℕ} {u : Fin m → ℝ} {P : Finset (Fin m)} {c b δ : ℝ}

/-- Remove the largest element. The second moment bound relative to
the first moment survives removal, and bounds the gap between the
two translated ranges. -/
lemma sum_net (hu : ∀ i ∈ P, 0 < u i) {B : ℝ} (_bp : 0 ≤ B)
    (h : ∑ i ∈ P, u i^2 ≤ B * ∑ i ∈ P, u i) {y : ℝ}
    (l : 0 ≤ y) (r : y ≤ (∑ i ∈ P, u i)+B) :
    ∃ A ⊆ P, (∑ i ∈ A, u i) ≤ y ∧ y ≤ (∑ i ∈ A, u i)+B := by
  induction P using Finset.strongInductionOn generalizing y with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with z|ne
    · exact ⟨P,Subset.rfl,by simp [z,l],r⟩
    obtain ⟨j,hj,a⟩ := exists_max_image P u ne
    let Q := P.erase j
    have sub : Q ⊂ P := erase_ssubset hj
    have s : (∑ i ∈ Q, u i)+u j = ∑ i ∈ P, u i := sum_erase_add _ _ hj
    have ssq : (∑ i ∈ Q, u i^2)+u j^2 = ∑ i ∈ P, u i^2 := sum_erase_add _ _ hj
    have up := hu j hj
    have nn : 0 ≤ ∑ i ∈ Q, u i := sum_nonneg fun i hi => (hu i (sub.1 hi)).le
    have g : u j ≤ (∑ i ∈ Q, u i)+B := by
      have h1 : u j^2 ≤ B*((∑ i ∈ Q, u i)+u j) := by
        rw [s]
        exact (single_le_sum (f:=fun i => u i^2) (fun _ _ => sq_nonneg _) hj).trans h
      rcases le_total (u j) B with t|t
      · linarith
      nlinarith [mul_le_mul_of_nonneg_right t nn]
    have new : ∑ i ∈ Q, u i^2 ≤ B * ∑ i ∈ Q, u i := by
      rcases le_total (u j) B with t|t
      · rw [mul_sum]
        exact sum_le_sum fun i hi => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ((a i (sub.1 hi)).trans t) (hu i (sub.1 hi)).le
      rw [← s,← ssq] at h
      nlinarith
    rcases le_total y (u j) with t|t
    · obtain ⟨A,f,e,k⟩ := ih Q sub (fun i hi => hu i (sub.1 hi)) new l (t.trans g)
      exact ⟨A,f.trans sub.1,e,k⟩
    obtain ⟨A,f,e,k⟩ := ih Q sub (fun i hi => hu i (sub.1 hi)) new (sub_nonneg.mpr t) (by linarith)
    refine ⟨insert j A,insert_subset hj (f.trans sub.1),?_⟩
    rw [sum_insert (show j ∉ A from fun hj => notMem_erase _ _ (f hj))]
    constructor <;> linarith

lemma tail_nearest (hu : ∀ i ∈ P, δ ≤ u i) (dp : 0 < δ)
    (bp : 0 < b) (pl : c*b ≤ ∑ i ∈ P, u i) (ps : ∑ i ∈ P, u i^2 ≤ c)
    {t : ℝ} (tp : 0 < t) (tc : t ≤ c) :
    ∃ A ⊆ P, (∑ i ∈ A, u i) ≤ 2*t*b ∧
      |(∑ i ∈ A, u i)-t*b| ≤ 1/(2*b) ∧
      ((∑ i ∈ A, u i)-t*b)^2 ≤ t/2 := by
  have a : ∑ i ∈ P, u i^2 ≤ 1/b*∑ i ∈ P, u i :=
    ps.trans (by rw [one_div,inv_mul_eq_div,le_div_iff₀ bp]; exact pl)
  obtain ⟨A,f,l,r⟩ := sum_net (fun i hi => dp.trans_le (hu i hi)) (one_div_pos.mpr bp).le a
    (y:=t*b+1/(2*b)) (by positivity) (by
      rw [show 1/(2*b) = (1/b)/2 by ring]
      linarith [mul_le_mul_of_nonneg_right tc bp.le,one_div_pos.mpr bp])
  let v := ∑ i ∈ A, u i
  have near : |v-t*b| ≤ 1/(2*b) := by
    rw [abs_le]
    unfold v
    rw [show 1/(2*b) = (1/b)/2 by ring] at *
    constructor <;> linarith
  have ub : 0 ≤ v := sum_nonneg fun i hi => (dp.trans_le (hu i (f hi))).le
  rcases le_total (1/(2*b)) (t*b) with h|h
  · have p := mul_le_mul near (near.trans h) (abs_nonneg _) (by positivity)
    rw [← sq,sq_abs,show 1/(2*b)*(t*b)=t/2 by field_simp] at p
    exact ⟨A,f,by change v ≤ _; linarith [(abs_le.mp near).2],near,p⟩
  refine ⟨∅,empty_subset _,by rw [sum_empty]; positivity,?_,?_⟩
  · rw [sum_empty,zero_sub,abs_neg,abs_of_pos (mul_pos tp bp)]; exact h
  rw [sum_empty,zero_sub,neg_sq,sq]
  exact (mul_le_mul_of_nonneg_right h (mul_pos tp bp).le).trans_eq (by field_simp)

/-- A single attainable positive tail sum suffices for a binary profile.
Use a largest subset sum below the upper cutoff. -/
lemma tail_atom (hu : ∀ i ∈ P, δ ≤ u i) (dp : 0 < δ) (bp : 0 < b)
    (cp : 0 < c) (pl : c*b ≤ ∑ i ∈ P, u i) (ps : ∑ i ∈ P, u i^2 ≤ c)
    {η : ℝ} (ep : 0 < η) :
    ∃ A ⊆ P, let h := ∑ i ∈ A, u i; 0 < h ∧ h ≤ (1+η)/b ∧
                (η/(2*b) ≤ h ∨ η/(2+η)*c*b ≤ h) := by
  let B := (1+η)/b
  let sets := P.powerset.filter fun A => ∑ i ∈ A, u i ≤ B
  have b0 : 0 < B := by unfold B; positivity
  have mem : ∅ ∈ sets := by simp [sets,b0.le]
  obtain ⟨A,hA,maxA⟩ := exists_max_image sets (fun A => ∑ i ∈ A, u i) ⟨_,mem⟩
  obtain ⟨sub,le⟩ := mem_filter.mp hA
  have ap := mem_powerset.mp sub
  let h := ∑ i ∈ A, u i
  rcases le_or_gt (η/(2*b)) h with e|e
  · exact ⟨A,ap,lt_of_lt_of_le (by positivity) e,le,Or.inl e⟩
  have high (i) (hi : i ∈ P \ A) : (2+η)*u i ≤ 2*b*(u i)^2 := by
    obtain ⟨a,g⟩ := mem_sdiff.mp hi
    have ip := dp.trans_le (hu i a)
    have l : B < u i+h := by
      by_contra! z
      have m : insert i A ∈ sets := mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset a ap),by rw [sum_insert g]; exact z⟩
      have w := maxA (insert i A) m
      rw [sum_insert g] at w
      linarith
    have w : 2+η ≤ 2*b*u i := by
      unfold B at l
      rw [div_lt_iff₀ bp] at l
      have v := (lt_div_iff₀ (by positivity : 0 < 2*b)).mp e
      linarith
    linarith only [mul_le_mul_of_nonneg_right w ip.le]
  have z := sum_le_sum high
  rw [← mul_sum,← mul_sum] at z
  have w : ∑ i ∈ P \ A, u i^2 ≤ c :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans ps
  have t : η/(2+η)*c*b ≤ h := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold h
    rw [← sum_sdiff ap] at pl
    linarith only [z,mul_le_mul_of_nonneg_left w bp.le,
      mul_le_mul_of_nonneg_left pl (show 0 ≤ 2+η by positivity)]
  exact ⟨A,ap,lt_of_lt_of_le (by positivity) t,le,Or.inr t⟩

end GroupedSelection
end
