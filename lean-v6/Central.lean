import Repeated
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000
variable {d : ℕ}

lemma center_improve {p r : Fin d → ℝ} (hp : box p) (u z : Fin d → ℝ)
    (hs : ∀ i, r i ≠ 0 → i ∈ frac p) (hn : ∃ i, r i ≠ 0) :
    ∃ q : Fin d → ℝ, box q ∧ frac q ⊂ frac p ∧ dot z p ≤ dot z q ∧
      (∀ i ∉ frac p, q i = p i) ∧
      (mass r = 0 → mass q = mass p) ∧
      (dot u r = 0 → dot u q = dot u p) ∧
      (∀ i, r i = 1 → (dot u q - dot u p)^2 ≤ (dot u r)^2) := by
  have go : ∃ t : ℝ, box (fun i => p i + t*r i) ∧
      frac (fun i => p i + t*r i) ⊂ frac p ∧ 0 ≤ t*dot z r := by
    rcases le_total 0 (dot z r) with h|h
    · obtain ⟨t,ht,hb,hf⟩ := push hp hs hn
      exact ⟨t,hb,hf,mul_nonneg ht.le h⟩
    · obtain ⟨t,ht,hb,hf⟩ := push (r:=-r) hp (by simpa using hs) (by simpa using hn)
      refine ⟨-t,by simpa using hb,by simpa using hf,?_⟩
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h
  obtain ⟨t,hb,hf,ht⟩ := go
  refine ⟨_,hb,hf,?_,?_,?_,?_,?_⟩
  · rw [dot_move]; linarith
  · intro i hi
    simp [show r i = 0 from by by_contra h; exact hi (hs i h)]
  · unfold mass; intro h; rw [dot_move,h]; ring
  · intro h; rw [dot_move,h]; ring
  · intro i hi
    have a := hp i
    have b := hb i
    simp only [hi, mul_one] at b
    have tt : t^2 ≤ 1 := by nlinarith [show -1 ≤ t by linarith,show t ≤ 1 by linarith]
    rw [dot_move,add_sub_cancel_left]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) tt


lemma central_round (p u z : Fin d → ℝ) (hp : box p) {m : ℕ} (hm : mass p = m)
    {δ : ℝ} (he : 0 ≤ δ) (hu : ∀ i ∈ frac p, |u i| ≤ δ) :
    ∃ S : Finset (Fin d), S.card = m ∧ dot z p ≤ ∑ i ∈ S, z i ∧
      |(∑ i ∈ S, u i)-dot u p| ≤ 2*δ := by
  suffices aux : ∀ n : ℕ, ∀ p : Fin d → ℝ, (frac p).card ≤ n → box p → mass p = m →
      (∀ i ∈ frac p, |u i| ≤ δ) →
      ∃ q, bit q ∧ mass q = m ∧ dot z p ≤ dot z q ∧ (dot u q-dot u p)^2 ≤ (2*δ)^2 by
    obtain ⟨q,hq,b,c,e⟩ := aux _ p le_rfl hp hm hu
    let S := univ.filter fun i => q i = 1
    have eq (f : Fin d → ℝ) : dot f q = ∑ i ∈ S, f i := by
      unfold S dot
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by rcases hq i with h|h <;> simp [h]
    unfold mass at b
    rw [eq,sum_const,nsmul_eq_mul,mul_one] at b
    rw [eq] at e c
    exact ⟨S,by exact_mod_cast b,c,abs_le.mpr (by constructor <;> nlinarith)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hc hb hk hδ
    by_cases one : (frac p).card ≤ 1
    · exact ⟨p,lone hb one ⟨m,hk⟩,hk,le_rfl,by simp [sq_nonneg]⟩
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge one)
    have step : ∀ r : Fin d → ℝ, (∀ i, r i ≠ 0 → i ∈ frac p) → (∃ i, r i ≠ 0) →
        mass r = 0 → dot u r = 0 →
        ∃ q, bit q ∧ mass q = m ∧ dot z p ≤ dot z q ∧ (dot u q-dot u p)^2 ≤ (2*δ)^2 := by
      intro r hs hn hr hz
      obtain ⟨a,ha,hf,l,_,hm',he',_⟩ := center_improve hb u z hs hn
      obtain ⟨q,hq,s,b,e⟩ := ih _ (lt_of_lt_of_le (card_lt_card hf) hc) a le_rfl ha
        ((hm' hr).trans hk) (fun i h => hδ i (hf.1 h))
      rw [he' hz] at e
      exact ⟨q,hq,s,l.trans b,e⟩
    by_cases two : (frac p).card = 2 ∨ u i = u j
    · let r := unitAt i 1 + unitAt j (-1)
      have hs : ∀ l, r l ≠ 0 → l ∈ frac p := by intro l; simp [r,unitAt]; grind
      have hi' : r i = 1 := by simp [r,unitAt,Ne.symm hij]
      have hz : mass r = 0 := by simp [mass,r,dot_add,dot_unit]
      have e : dot u r = u i - u j := by simp [r,dot_add,dot_unit,sub_eq_add_neg]
      rcases two with t|t
      · obtain ⟨q,hq,hf,hl,_,hm',_,hd'⟩ := center_improve (r:=r) hb u z hs ⟨i,by simp [hi']⟩
        have hf' := card_lt_card hf
        have mq := (hm' hz).trans hk
        refine ⟨q,lone hq (by omega) ⟨_,mq⟩,mq,hl,(hd' i hi').trans ?_⟩
        rw [e]
        have b : |u i-u j| ≤ 2*δ := by linarith [abs_sub (u i) (u j),hδ i hi,hδ j hj]
        simpa using pow_le_pow_left₀ (abs_nonneg _) b 2
      exact step r hs ⟨i,by simp [hi']⟩ hz (by rw [e,t,sub_self])
    obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
      (s:={i,j}) (t:=frac p) (by rw [card_insert_of_notMem (by simp [hij]),card_singleton]; omega)
    simp at hl'
    apply step (unitAt i (u j-u l) + unitAt j (u l-u i) + unitAt l (u i-u j))
    · intro a; simp [unitAt]; grind
    · exact ⟨l,by simp [unitAt,Ne.symm hl'.1,Ne.symm hl'.2,sub_ne_zero.mpr (not_or.mp two).2]⟩
    · simp only [mass,dot_add,dot_unit]; ring
    · simp only [dot_add,dot_unit]; ring

lemma complete_center {T A : Finset (Fin d)} {u z : Fin d → ℝ} {m : ℕ} {δ β : ℝ}
    (ha : A ⊆ T) (hb : 0 ≤ β) (bu : β ≤ 1) (he : 0 ≤ δ)
    (hu : ∀ i ∈ Tᶜ, |u i| ≤ δ) (cnt : A.card + β*(Tᶜ.card:ℝ) = (m:ℝ)) :
    ∃ S : Finset (Fin d), S.card = m ∧ β*(∑ i ∈ Tᶜ, z i) + (∑ i ∈ A, z i) ≤ ∑ i ∈ S, z i ∧
      |(∑ i ∈ S, u i)-(β*(∑ i ∈ Tᶜ, u i) + ∑ i ∈ A, u i)| ≤ 2*δ := by
  let p := fun i => (if i ∈ Tᶜ then β else 0) + (if i ∈ A then (1:ℝ) else 0)
  have eq (f : Fin d → ℝ) : dot f p = β*(∑ i ∈ Tᶜ, f i) + ∑ i ∈ A, f i := by
    simp only [dot,p,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_mem,univ_inter,← sum_mul]
    rw [mul_comm β]
  have boxp : box p := by
    intro i
    by_cases h : i ∈ A
    · simp [p,h,ha h]
    simp [p,h]; split <;> constructor <;> linarith
  have bound (i) (hi : i ∈ frac p) : |u i| ≤ δ := by
    apply hu
    by_contra h
    rw [partial_iff] at hi
    unfold p at hi
    rw [if_neg h] at hi
    split at hi <;> norm_num at hi
  have c : mass p = m := by
    rw [mass,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    linarith
  obtain ⟨S,s,b,l⟩ := central_round p u z boxp c he bound
  rw [eq] at b l
  exact ⟨S,s,b,l⟩

end GroupedSelection
end
