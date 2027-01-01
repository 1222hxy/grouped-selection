import Witness
noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 1400000

lemma strict_slack {b a B G x : ℝ} (hb : b ≤ B) (ha : a+9/8*(x-1/2)^2 ≤ G)
    (pb : 5/8 < b*9/8) (pa : 0 ≤ a)
    (check : (b*9/8)^2 < 4*(b*9/8-5/8)*(b*a+b*9/32)) :
    5/8*x^2 < B*G := by
  have bp : 0 ≤ b := by linarith
  have gp : 0 ≤ G := by nlinarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hb gp)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ha bp)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b*9/8-5/8 by linarith)
  linarith only [check,sq_nonneg (2*(b*9/8-5/8)*x-b*9/8)]

lemma strict_erased {d m : ℕ} {K V x : ℝ} (hd : 8 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ d)
    (hk : 27/128*(d:ℝ) ≤ K) (hk' : 1749/1000 ≤ K) (hx : 0 < x) (hu : x ≤ 1)
    (hs : m/4+(x-1/2)^2 ≤ V) :
    let B := K-m/9
    5/8*x^2 < B*((1+1/3)*B-9/8*((d:ℝ)/4-V)) := by
  have d8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have md : (m:ℝ) ≤ d := by exact_mod_cast hm'
  dsimp only
  by_cases h : m = 1
  · subst m; rw [Nat.cast_one] at hs ⊢
    by_cases g : d = 8
    · subst d; norm_num at ⊢
      apply strict_slack (b:=163/100) (a:=21/100) <;> norm_num <;> linarith
    · have d9 : (9:ℝ) ≤ d := by exact_mod_cast (show 9 ≤ d by omega)
      apply strict_slack (b:=178/100) (a:=133/1000) <;> norm_num <;> linarith
  by_cases h' : m ≤ 5
  · have m2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have m5 : (m:ℝ) ≤ 5 := by exact_mod_cast h'
    apply strict_slack (b:=119/100) (a:=266/1000) <;> norm_num <;> linarith
  have m6 : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have u : 798/1000 ≤ K-(m:ℝ)/9 := by linarith
  have v : 798/1000 ≤ (1+1/3)*(K-(m:ℝ)/9)-9/8*((d:ℝ)/4-V) := by
    linarith [sq_nonneg (x-1/2)]
  nlinarith only [u,v,hx,hu]
theorem weak_narrow {v : Fin d → ℝ} {K : ℝ} (hd : 8 ≤ d) (hn : checkBand d K)
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1)
    (j : Fin d) (bad : K*((1+1/3)*K-9/8*((d:ℝ)/4-spread v (1/2))) ≤ 5/8*(v j)^2) :
    ∃ b : ℝ, 395/1000 ≤ b ∧ b ≤ 605/1000 ∧ (∑ i, v i) = d*b ∧
      spread v b ≤ 318/1000 ∧ (∀ i, cut d ≤ v i) ∧
      1515/1000*K*(1-cut d) ≤ d*(b*(1-b)) := by
  let c := cv K
  let E := offset K d
  let r := (7:ℝ)/100
  let a := margin d
  let V := spread v (1/2)
  let z := v j-1/2
  obtain ⟨_,_,hk,_,hc,he,hcut,hmean,hl⟩ := hn
  have kp : 0 < K := by linarith
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have cp : 0 < c := by unfold c cv; positivity
  change c ≤ 318/1000 at hc
  have c1 : c < 1 := by linarith
  have err : V+E ≤ c*(v j)^2 := by
    apply le_of_mul_le_mul_left _ kp
    have cc : K*c = 5/9 := by unfold c cv; field_simp
    rw [← mul_assoc,cc]; unfold V E offset; linarith only [bad]
  have small : V ≤ 318/1000 := by
    have u : (v j)^2 ≤ 1 := by nlinarith [(hv j).1,(hv j).2]
    change c*(cut d)^2 ≤ E at he
    linarith only [err,hc,he,mul_nonneg cp.le (sq_nonneg (cut d)),mul_le_mul_of_nonneg_left u cp.le]
  have vi (i : Fin d) : cut d ≤ v i := by
    by_contra! t
    by_cases h : i = j
    · subst i
      have v2 : (v j)^2 < (cut d)^2 := by nlinarith [(hv j).1]
      change c*(cut d)^2 ≤ E at he
      have vv : 0 ≤ V := spread_nonneg _ _
      linarith only [err,he,vv,mul_lt_mul_of_pos_left v2 cp]
    have g := sq_pair v (1/2) h
    have ca : cut d ≤ 1/2 := by unfold cut; split <;> norm_num
    have h2 : (1/2-cut d)^2 < (v i-1/2)^2 := by nlinarith only [ca,t]
    have f := discr_bound (z:=z) (a:=c) (b:=(1/2-cut d)^2+E-c/4) c1 hcut
    unfold z at f
    unfold V at err
    linarith only [err,f,g,h2]
  let b := (∑ i, v i)/(d:ℝ)
  have eq : (∑ i, v i) = d*b := (mul_div_cancel₀ _ dp.ne').symm
  have bounds (s : ℝ) (hs : s = r ∨ s = -r) : s*(b-1/2) ≤ r*a := by
    have h2 : (c+2*s)^2 ≤ (c+2*r)^2 := by
      rcases hs with h|h
      · rw [h]
      · rw [h]; unfold r; linarith
    have f := discr_bound (z:=z) (a:=c+2*s)
      (b:=2*r*d*a-((d:ℝ)-1)*r^2+E-c/4) c1 (h2.trans hmean)
    have g := shifted v eq j s
    rw [show s^2 = r^2 by rcases hs with h|h <;> simp [h]] at g
    apply le_of_mul_le_mul_left _ dp
    unfold z at f; unfold V at err
    linarith only [f,g,err]
  have lo : -a ≤ b-1/2 := by
    have l := bounds (-r) (Or.inr rfl)
    unfold r at l; linarith
  have hi : b-1/2 ≤ a := by
    have l := bounds r (Or.inl rfl)
    unfold r at l; linarith
  have aa : a ≤ 105/1000 := by unfold a margin; split <;> norm_num
  refine ⟨b,by linarith,by linarith,eq,?_,vi,?_⟩
  · apply le_trans _ small
    unfold V
    rw [spread_eq,spread_eq,eq]
    linarith only [mul_nonneg dp.le (sq_nonneg (b-1/2))]
  · exact hl.trans (mul_le_mul_of_nonneg_left (show 1/4-a^2 ≤ b*(1-b) by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]) dp.le)
theorem all_band (hd : 8 ≤ d) : checkBand d (candidate d) := by
  rcases lt_or_ge d 48 with h|h
  · exact band hd h
  obtain ⟨kl,ku⟩ := Kbounds (show 32 ≤ d by omega)
  have d48 : (48:ℝ) ≤ d := by exact_mod_cast h
  have pd : 0 < (d:ℝ) := by linarith
  have kp : 0 < candidate d := by linarith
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
  let c := cv (candidate d)
  let E := offset (candidate d) d
  have cp : 0 < c := by unfold c cv; positivity
  have cm : c ≤ 56/1000 := by unfold c cv; rw [div_le_iff₀ (by positivity)]; linarith
  have ep : 0 ≤ E := by unfold E offset; linarith
  have hE : 1/4 ≤ E*d := by
    have z : 1/10 ≤ (d:ℝ)/(16*m) := by rw [le_div_iff₀ (by positivity)]; linarith [b.2]
    unfold E offset; linarith only [e,bb,hj,z]
  have hcd : c*d ≤ 3 := by
    unfold c cv; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  have hc : cut d = 27/100 := if_neg (by omega)
  have ha : margin d = 103/1000 := if_neg (by omega)
  unfold checkBand
  dsimp only
  rw [hc,ha]
  unfold c at cp cm hcd
  unfold E at hE ep
  generalize hc1 : cv (candidate d) = C at *
  generalize he1 : offset (candidate d) d = L at *
  refine ⟨kl,by linarith,by linarith,Or.inr (by linarith),by linarith,?_,?_,?_,by linarith⟩
  · apply le_of_mul_le_mul_right _ pd; linarith
  · nlinarith [mul_nonneg ep (show 0 ≤ 1-C by linarith)]
  · nlinarith [mul_nonneg ep (show 0 ≤ 1-C by linarith),
      mul_le_mul_of_nonneg_right cm pd.le]

end GroupedSelection
end
