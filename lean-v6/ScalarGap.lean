import PairLaw
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1400000

def Ufun (t s : ℝ) := 2*s*(1+t*s)/(1+(2*t+1)*s)
def Uder (t s : ℝ) := (2+4*t*s+2*t*(2*t+1)*s^2)/(1+(2*t+1)*s)^2

lemma tangent_U {t a s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hs : 0 ≤ s) :
    Ufun t s ≤ Ufun t a + Uder t a*(s-a) := by
  have e : Ufun t a + Uder t a*(s-a) - Ufun t s =
      2*(t+1)*(a-s)^2/((1+(2*t+1)*a)^2*(1+(2*t+1)*s)) := by
    unfold Ufun Uder
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤
    2*(t+1)*(a-s)^2/((1+(2*t+1)*a)^2*(1+(2*t+1)*s))))

lemma support_U {t a H κ M s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < κ)
    (he : κ*Ufun t a = 1) (hc : H ≤ κ*M) (hm : M ≤ Ufun t s) (hs : 0 ≤ s) :
    max 0 (a+(H-1)/(κ*Uder t a)) ≤ s := by
  have d : 0 < Uder t a := by unfold Uder; positivity
  refine max_le hs ?_
  rw [← le_sub_iff_add_le',div_le_iff₀ (mul_pos hk d)]
  linarith only [he,hc,mul_le_mul_of_nonneg_left (hm.trans (tangent_U ht ha hs)) hk.le]

lemma gap_half {q x c : ℝ} (_h : 0 ≤ c)
    (a : x ≤ q) (b : x ≤ 1-q) (l : 0 ≤ x) (u : 2*x*(1+c) ≤ 1) :
    (1+2*c)*x^2 ≤ q*(1-q) := by
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_right u l]

lemma gap_select {q a b c : ℝ} (h : 0 ≤ c) (ha : 0 ≤ a) (hb : b ≤ 1)
    (l : a ≤ q) (u : q ≤ b) (w : (b-a)*(1+c) ≤ 1) :
    (1+2*c)*(a-q)^2 ≤ q*(1-q) ∨ (1+2*c)*(b-q)^2 ≤ q*(1-q) := by
  rcases le_total (q-a) (b-q) with e|e
  · left
    rw [← neg_sq,neg_sub]
    exact gap_half h (by linarith) (by linarith) (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+c by linarith)])
  right
  exact gap_half h (by linarith) (by linarith) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ 1+c by linarith)])

lemma first_right {M t s r p : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (sr : s < r)
    (hm : M = massRatio s p) (hp : 0 < p) (pu : p < 1) (su : s ≤ 1)
    (gap : (t+1)*p ≤ 1) (ru : r ≤ M) (um : Ufun t r ≤ M) :
    (1+2*(t*r))*(1/(1+t*s)-p/M)^2 ≤ p/M*(1-p/M) := by
  have rp := hs.trans sr
  have mp := rp.trans_le ru
  have ms : M = s+(1-s)*p := hm
  have mu : M ≤ 1 := by nlinarith
  have a : 0 < 1+t*s := by positivity
  have b : 0 < 1+t*r := by positivity
  have d : 0 < 1+(2*t+1)*r := by positivity
  rw [Ufun,div_le_iff₀ d] at um
  let A := 1-(t+1)*M/(1+t*s)
  have az : 0 ≤ A := by
    unfold A
    rw [sub_nonneg,div_le_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr su),
      congrArg (fun x => (t+1)*x) ms]
  have ab : A ≤ 1-(t+1)*M/(1+t*r) :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) a (by nlinarith)) _
  have ra : s*A ≤ M-s := by
    apply le_trans (mul_le_mul sr.le ab az rp.le)
    apply le_trans _ (sub_le_sub_left sr.le M)
    field_simp
    linarith only [um]
  have rb : (1+2*(t*r))*A ≤ 1-M := by
    apply (mul_le_mul_of_nonneg_left ab (by positivity : 0 ≤ 1+2*(t*r))).trans
    field_simp
    linarith only [mul_le_mul_of_nonneg_left um ht]
  have e : (1-s)*(M*(1/(1+t*s)-p/M)) = s*A := by
    unfold A
    field_simp
    rw [ms]
    ring
  have ss : 0 < 1-s := by linarith
  have y : M-s = (1-s)*p := by linarith
  have z : 1-M = (1-s)*(1-p) := by linarith
  have b2 : (1+2*(t*r))*(s*A)^2 ≤ (1-s)^2*(p*(M-p)) := by
    have h := mul_le_mul ra rb (by positivity) (by linarith)
    rw [y,z] at h
    rw [show M-p = s*(1-p) by linarith]
    linarith only [mul_le_mul_of_nonneg_left h hs.le]
  rw [← e] at b2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ss)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos mp)
  rw [show M^2*((1-s)^2*(p/M*(1-p/M))) = (1-s)^2*(p*(M-p)) by field_simp]
  linarith only [b2]

def slot (n s j : ℝ) := j / (n*s+j*(1-s))

lemma slot_heavyFrac {n s j : ℝ} (hn : 0 < n) : heavyFrac s (j/n) = slot n s j := by
  unfold heavyFrac massRatio slot
  rw [show s+(1-s)*(j/n) = (n*s+j*(1-s))/n by field_simp,div_div_div_cancel_right₀ hn.ne']

lemma slot_interior {n s j p r : ℝ} (hn : 1 ≤ n) (hs : 0 < s) (su : s ≤ 1)
    (hj : 1 ≤ j) (hp : n*p ≤ j+1) (hr : r ≤ massRatio s p) :
    (slot n s (j+1)-slot n s j)*(1+(n-1)*r) ≤ 1 := by
  have np : 0 < n := by linarith
  have jp : 0 < j := by linarith
  have v : 0 ≤ 1-s := sub_nonneg.mpr su
  have f : 0 < n*s+j*(1-s) := by positivity
  have g : 0 < n*s+(j+1)*(1-s) := by positivity
  have e : slot n s (j+1)-slot n s j =
      n*s/((n*s+j*(1-s))*(n*s+(j+1)*(1-s))) := by
    unfold slot; field_simp; ring
  rw [e,div_mul_eq_mul_div,div_le_one (mul_pos f g)]
  have b : n*r ≤ n*s+(1-s)*(j+1) := by
    unfold massRatio at hr
    linarith only [mul_le_mul_of_nonneg_left hr np.le,mul_le_mul_of_nonneg_left hp v]
  have a : 0 ≤ (1-s)*(s*(n*(j-1)+j+1)+j*(j+1)*(1-s)) := by
    have : 0 ≤ j-1 := by linarith
    positivity
  linarith only [a,mul_le_mul_of_nonneg_left b
    (show 0 ≤ s*(n-1) by exact mul_nonneg hs.le (by linarith))]

lemma heavyFrac_mono {s p u : ℝ} (hs : 0 < s) (su : s ≤ 1) (hp : 0 ≤ p) (h : p ≤ u) :
    heavyFrac s p ≤ heavyFrac s u := by
  rw [heavyFrac,heavyFrac,div_le_div_iff₀ (mr_pos hs su hp) (mr_pos hs su (hp.trans h))]
  unfold massRatio
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

lemma scalar_gap {n : ℕ} {s p r : ℝ} (hn : 0 < n) (hs : 0 < s) (su : s ≤ 1)
    (hp : 0 < p) (pu : p < 1) (hr : 0 ≤ r) (ru : r ≤ massRatio s p)
    (um : Ufun ((n:ℝ)-1) r ≤ massRatio s p) :
    ∃ k : ℕ, k ≤ n ∧ (1+2*((n:ℝ)-1)*r)*pairRisk s p ((k:ℝ)/n) ≤ 1 := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have tp : 0 ≤ (n:ℝ)-1 := by linarith
  obtain ⟨qp,qu⟩ := mr_gap hs su hp pu
  let i := ⌊(n:ℝ)*p⌋₊
  have l : (i:ℝ) ≤ n*p := Nat.floor_le (by positivity)
  have u : (n:ℝ)*p ≤ (i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h : i < n := by exact_mod_cast (show (i:ℝ) < n by nlinarith)
  have z : 0 ≤ (i:ℝ) := by positivity
  have lo := heavyFrac_mono hs su (div_nonneg z np.le) ((div_le_iff₀ np).mpr (by linarith : (i:ℝ) ≤ p*n))
  have up := heavyFrac_mono hs su hp.le ((le_div_iff₀ np).mpr (by linarith : p*n ≤ (i:ℝ)+1))
  have a : 0 ≤ heavyFrac s (i/n) := div_nonneg (by positivity) (mr_pos hs su (by positivity)).le
  have b : heavyFrac s (((i:ℝ)+1)/n) ≤ 1 := by
    have r1 : ((i:ℝ)+1)/n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast h)
    apply (heavyFrac_mono hs su (by positivity) r1).trans
    simp [heavyFrac,massRatio]
  have chooseK (k : ℕ) (hk : k ≤ n)
      (e : (1+2*(((n:ℝ)-1)*r))*(heavyFrac s (k/n)-heavyFrac s p)^2 ≤ heavyFrac s p*(1-heavyFrac s p)) :
      ∃ k : ℕ, k ≤ n ∧ (1+2*((n:ℝ)-1)*r)*pairRisk s p ((k:ℝ)/n) ≤ 1 := by
    refine ⟨k,hk,?_⟩
    rw [pairRisk,← mul_div_assoc,div_le_one (mul_pos qp (sub_pos.mpr qu)),mul_assoc (2:ℝ)]
    exact e
  have first : heavyFrac s (1/(n:ℝ)) = 1/(1+((n:ℝ)-1)*s) := by
    rw [slot_heavyFrac np,slot]; congr 1; ring
  by_cases e : i = 0 ∧ s < r
  · apply chooseK 1 hn
    rw [Nat.cast_one,first]
    exact first_right tp hs e.2 rfl hp pu su
      (by rw [e.1,Nat.cast_zero] at u; linarith) ru um
  have width : (heavyFrac s (((i:ℝ)+1)/n) - heavyFrac s (i/n))*(1+((n:ℝ)-1)*r) ≤ 1 := by
    by_cases hi : i = 0
    · have rs : r ≤ s := le_of_not_gt (fun b => e ⟨hi,b⟩)
      rw [hi,Nat.cast_zero,zero_add,first,zero_div,show heavyFrac s 0 = 0 by simp [heavyFrac],sub_zero,
        div_mul_eq_mul_div,div_le_one (by positivity)]
      nlinarith
    rw [slot_heavyFrac np,slot_heavyFrac np]
    exact slot_interior n1 hs su (by exact_mod_cast Nat.pos_of_ne_zero hi) u ru
  rcases gap_select (mul_nonneg tp hr) a b lo up width with q|q
  · exact chooseK i h.le q
  exact chooseK (i+1) h (by push_cast; exact q)

end GroupedSelection
end
