import Reserved

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1000000
variable {d : ℕ}

/-- A cost that also pays for rounding upwards. Once past the first
exact share, keep the universal bound unless using zero rare rows. -/
def safeCost (x t : ℝ) (k : ℕ) :=
  if 1 < x*t ∧ k ≠ 0 then 1/t else scaledError x t k / x

def safeTotal (x w t : Fin d → ℝ) (k : Fin d → ℕ) :=
  ∑ i, w i * safeCost (x i) (t i) (k i)

def safePlan (x w : Fin d → ℝ) (L : ℝ) :=
  ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
    safeTotal x w t k ≤ L

lemma safe_between {x w t : Fin d → ℝ} {k : Fin d → ℕ} (ht : feasible t)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hp : ∀ i, 0 < t i)
    (hk : ∀ i, 0 < k i) (hs : 1 ≤ ∑ i, 1/x i) {L : ℝ}
    (hl : generalLoss x w t k ≤ L) : safePlan x w L := by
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
    have ux' := (bounds i).2.2
    have cap : x i*u i ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ (hx i)]; exact ux'
    rw [safeCost,if_neg (fun e => (not_lt.mpr cap) e.1),← mul_div_assoc]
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

lemma safe_spare {x w : Fin d → ℝ} (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, w i = 1) (hs : (∑ i, 1/x i) < 1) :
    safePlan x w 1 := by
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
  refine ⟨t,fun _ => 1,?_,?_,?_⟩
  · intro i
    apply add_nonneg (one_div_pos.mpr (hx i)).le
    unfold unitAt; split
    · exact sub_nonneg.mpr hs.le
    · exact le_rfl
  · simp [t,unitAt,sum_add_distrib,S]
  · unfold safeTotal
    rw [sum_eq_single j]
    · have h : 1 < x j*t j := by
        rw [mul_comm,← div_lt_iff₀ (hx j)]
        linarith
      rw [safeCost,if_pos ⟨h,one_ne_zero⟩,mul_one_div]
      exact (div_le_one (by linarith [(one_div_pos.mpr (hx j))])).mpr wj
    · intro i _ hi
      have e : t i = 1/x i := by simp [t,unitAt,Ne.symm hi]
      simp [safeCost,e,mul_inv_cancel₀ (hx i).ne',scaledError]
    · simp


lemma safe_reserved (hd : 8 ≤ d) (S : Finset (Fin d)) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      (∀ i ∈ S, 1/(9*candidate d) ≤ t i) ∧
      (∑ i ∈ Sᶜ, w i * safeCost (x i) (t i) (k i)) ≤ (∑ i ∈ Sᶜ, w i)*candidate d := by
  obtain ⟨t,k,ht,ts,hr,c⟩ := full_reserved hd S hx hw hs
  by_cases h : ∃ j, j ∈ S ∨ t j = 0 ∨ k j = 0 ∨ x j = 0
  · obtain ⟨j,hj⟩ := h
    let cut := fun i => i ∉ S ∧ 1 < x i*t i ∧ k i ≠ 0
    classical
    let r := fun i => if cut i then 1/x i else t i
    let l := fun i => if i = j then 0 else if cut i then 1 else k i
    have xp (i) (hi : cut i) : 0 < x i := lt_of_le_of_ne (hx i) (by
      intro e; have b := hi.2.1; rw [← e,zero_mul] at b; linarith)
    have rt (i) : 0 ≤ r i ∧ r i ≤ t i := by
      unfold r
      split
      · next hi =>
        exact ⟨(one_div_pos.mpr (xp i hi)).le,(div_le_iff₀ (xp i hi)).mpr
          (by linarith [hi.2.1])⟩
      exact ⟨ht i,le_rfl⟩
    let u := fun i => r i + unitAt j (1-∑ a, r a) i
    have b : ∑ i, r i ≤ 1 := (sum_le_sum (fun i _ => (rt i).2)).trans_eq ts
    have ru (i) : r i ≤ u i := by unfold u unitAt; split <;> linarith
    refine ⟨u,l,fun i => (rt i).1.trans (ru i),by simp [u,unitAt,sum_add_distrib],
      fun i hi => (hr i hi).trans ?_,?_⟩
    · have e : ¬ cut i := fun z => z.1 hi
      exact (show t i = r i from (if_neg e).symm).le.trans (ru i)
    apply le_trans _ c
    apply sum_le_sum
    intro i hi
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases ij : i = j
    · subst i
      rcases hj with h|h|h|h
      · exact (mem_compl.mp hi h).elim
      · simp [safeCost,l,h,scaledError]
      · simp [safeCost,l,h,scaledError]
      · simp [safeCost,l,h,scaledError]
    have eu : u i = r i := by simp [u,unitAt,Ne.symm ij]
    rw [eu]
    by_cases e : cut i
    · have p := xp i e
      have eq : safeCost (x i) (r i) (l i) = 0 := by
        simp [safeCost,r,l,e,ij,mul_inv_cancel₀ p.ne',scaledError]
      rw [eq]
      exact div_nonneg (sq_nonneg _) p.le
    have ne : ¬(1 < x i*t i ∧ k i ≠ 0) := fun z => e ⟨mem_compl.mp hi,z⟩
    simp [safeCost,r,l,e,ij,ne]
  push Not at h
  have es : S = ∅ := eq_empty_of_forall_notMem fun i => (h i).1
  subst S
  simp only [compl_empty,hs,one_mul] at c ⊢
  have xp (i) := lt_of_le_of_ne (hx i) (Ne.symm (h i).2.2.2)
  have ok : safePlan x w (candidate d) := by
    rcases le_or_gt 1 (∑ i, 1/x i) with a|a
    · exact safe_between ⟨ht,ts.le⟩ hw xp
        (fun i => lt_of_le_of_ne (ht i) (Ne.symm (h i).2.1))
        (k:=k) (fun i => Nat.pos_of_ne_zero (h i).2.2.1) a c
    obtain ⟨u,l,hu,s,b⟩ := safe_spare (by omega) hw xp hs a
    exact ⟨u,l,hu,s,b.trans (by linarith [(all_band hd).2.2.1])⟩
  obtain ⟨u,l,hu,s,b⟩ := ok
  exact ⟨u,l,hu,s,by simp,b⟩

end GroupedSelection
end
