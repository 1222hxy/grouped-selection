import Witness
noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 1000000
lemma strict_secant {q L l r p : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (ord : l ≤ r) (budget : (1-p)*l+p*r+L*(r-l)^2 < 1+q)
    (short : ¬certified q L → r-l ≤ 18/100) :
    0 < saving l ∧ 0 < saving r ∧
     (1-q^2)*((1-p)*saving r+p*saving l) < saving l*saving r := by
  have lp : 0 ≤ L := by linarith
  have ls : l < 1+q := by nlinarith [mul_nonneg lp (sq_nonneg (r-l))]
  have rs : r < 2 := by
    linarith only [budget,hq',mul_nonneg a (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (r-l)),sq_nonneg (r-l-4/5)]
  have dp : 0 < 1-q^2 := by nlinarith
  have low : 1-q^2 < saving l := by
    unfold saving
    have h : max 0 (l-1) < q := max_lt hq (by linarith)
    nlinarith [le_max_left (0:ℝ) (l-1)]
  have high : 0 < saving r := by
    unfold saving
    rcases le_total 0 (r-1) with h|h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; norm_num
  refine ⟨by linarith,high,?_⟩
  by_cases hr : r < 1+q
  · have v : 1-q^2 < saving r := by
      unfold saving
      have h : max 0 (r-1) < q := max_lt hq (by linarith)
      nlinarith [le_max_left (0:ℝ) (r-1)]
    rcases a.eq_or_lt with e|e
    · subst p; linarith only [mul_lt_mul_of_pos_right low high]
    linarith only [mul_lt_mul_of_pos_left v (mul_pos e (dp.trans low)),
      mul_le_mul_of_nonneg_left low.le (mul_nonneg (sub_nonneg.mpr b) high.le)]
  have sl := ls
  by_cases er : r = 1+q
  · have sr : saving r = 1-q^2 := by
      rw [er,saving,add_sub_cancel_left,max_eq_right hq.le]
    have u : p < 1 := by
      refine lt_of_le_of_ne b ?_
      intro h; rw [h,er] at budget
      linarith only [budget,mul_nonneg lp (sq_nonneg (1+q-l))]
    rw [sr]
    linarith only [mul_pos (mul_pos (sub_pos.mpr u) dp) (sub_pos.mpr low)]
  have hr' : 1+q < r := lt_of_le_of_ne (not_lt.mp hr) (Ne.symm er)
  have h : saving r ≤ 1-q^2 := by
    unfold saving
    rw [max_eq_right (show 0 ≤ r-1 by linarith)]
    nlinarith
  have ck := crossing (h:=1+q-l) (g:=r-(1+q)) hq (by linarith)
    (by linarith) (by linarith) hc (fun h => by linarith [short h])
  rw [show 1+q-(1+q-l) = l by ring,show 1+q+(r-(1+q)) = r by ring] at ck
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ r-l by linarith)
  linarith only [ck,mul_lt_mul_of_pos_right budget (mul_pos dp (sub_pos.mpr (h.trans_lt low)))]

lemma strict_pick_order {q L l r p A B T : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (ord : l ≤ r) (budget : (1-p)*l+p*r+L*(r-l)^2 < 1+q)
    (short : ¬certified q L → r-l ≤ 18/100)
    (ht : 0 < T) (hy : T ≤ ((1-p)*A+p*B)*(1-q^2)) :
    T < A*saving l ∨ T < B*saving r := by
  obtain ⟨sl,sr,s⟩ := strict_secant hq hq' hl hc a b ord budget short
  have d : 0 < 1-q^2 := by nlinarith
  by_contra! e
  have v : (1-p)*(A*saving l)*saving r+p*(B*saving r)*saving l ≤
      T*((1-p)*saving r+p*saving l) := by
    linarith only [mul_le_mul_of_nonneg_right e.2 (mul_nonneg a sl.le),
      mul_le_mul_of_nonneg_right e.1 (mul_nonneg (sub_nonneg.mpr b) sr.le)]
  linarith only [mul_le_mul_of_nonneg_left v d.le,mul_lt_mul_of_pos_left s ht,
    mul_le_mul_of_nonneg_right hy (mul_pos sl sr).le]

lemma strict_pick {q L l r p A B T : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (budget : (1-p)*l+p*r+L*(r-l)^2 < 1+q)
    (short : ¬certified q L → (r-l)^2 ≤ (18/100)^2)
    (ht : 0 < T) (hy : T ≤ ((1-p)*A+p*B)*(1-q^2)) :
    T < A*saving l ∨ T < B*saving r := by
  rcases le_total l r with h|h
  · exact strict_pick_order hq hq' hl hc a b h budget (fun n => by nlinarith only [short n]) ht hy
  exact (strict_pick_order (p:=1-p) hq hq' hl hc (by linarith) (by linarith) h
    (by linarith only [budget]) (fun n => by nlinarith only [short n]) ht
    (A:=B) (B:=A) (by linarith only [hy])).symm
def StrongPlan (v y : Fin d → ℝ) (B : ℝ) :=
   ∃ (a : Fin d → ℝ) (s : ℝ), bit a ∧ 1 ≤ s ∧
     dot v a ≤ B*s ∧ target v y < dot y a*(1-(s-1)^2)

theorem strong_lottery {v y : Fin d → ℝ} {q L B D l : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (_hy : ∀ i, 0 ≤ y i)
    (hb : 0 < B) (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L)
    (hp : box (demand v l)) (he : 1 ≤ l*(1-q^2)) (hd : 0 ≤ D)
    (fixed : Prop) (hm : fixed → ∃ k : ℕ, mass (demand v l) = k)
    (free : ¬fixed → ∀ i ∈ frac (demand v l), (v i)^2 ≤ D)
    (pair : fixed → ∀ i j, (v i-v j)^2 ≤ D)
    (ht : 0 < target v y)
    (budget : L*D < B*((1+q)*B-dot v (demand v l)))
    (short : ¬certified q L → D ≤ (18/100)^2*B^2) :
    StrongPlan v y B := by
  let P := demand v l

  have eq : dot y P = l*target v y := by
    simp only [dot,P,demand,target,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  obtain ⟨a,b,p,ha,hb',pp,pu,ec,ey,ed⟩ := round_two (z:=y) hp (fun i => (hv i).1) hd fixed hm free pair
  let f := fun a => dot v a/B
  have ub : (1-p)*f a+p*f b+L*(f b-f a)^2 < 1+q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ B^2 by positivity)
    rw [show ((1-p)*f a+p*f b+L*(f b-f a)^2)*B^2 =
        ((1-p)*dot v a+p*dot v b)*B+L*(dot v b-dot v a)^2 by unfold f; field_simp,ec]
    linarith only [budget,mul_le_mul_of_nonneg_left ed (show 0 ≤ L by linarith)]
  have sh : ¬certified q L → (f b-f a)^2 ≤ (18/100)^2 := by
    intro n
    unfold f; rw [← sub_div,div_pow,div_le_iff₀ (by positivity)]
    exact ed.trans (short n)
  have price : target v y ≤ ((1-p)*dot y a+p*dot y b)*(1-q^2) := by
    change dot y P ≤ _ at ey
    rw [eq] at ey
    linarith only [mul_le_mul_of_nonneg_right ey (show 0 ≤ 1-q^2 by nlinarith only [hq,hq']),
      mul_le_mul_of_nonneg_right he ht.le]
  have ok (c : Fin d → ℝ) (h : bit c) (w : target v y < dot y c*saving (f c)) :
      StrongPlan v y B := by
    refine ⟨c,1+max 0 (f c-1),h,by linarith [le_max_left (0:ℝ) (f c-1)],?_,?_⟩
    · rw [mul_comm,← div_le_iff₀ hb]; change f c ≤ _
      linarith [le_max_right (0:ℝ) (f c-1)]
    · rw [add_sub_cancel_left]; exact w
  exact (strict_pick hq hq' hl hc pp pu ub sh ht price).elim (ok a ha) (ok b hb')
end GroupedSelection
end
