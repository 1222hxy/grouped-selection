import Strict
import Bands
noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 1200000
lemma strict_fixed {v y : Fin d → ℝ} {K b l L q : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) (ht : 0 < target v y)
    (lower : ∀ i, cut d ≤ v i) (sum : (∑ i, v i) = d*b)
    (kp : 0 < K) (lp : 0 ≤ l) (cap : l*(1-cut d) ≤ 1)
    (hm : ∃ k : ℕ, l*d*(1-b) = k)
    (hq : 0 < q) (hq' : q ≤ 52/100) (he : 1 ≤ l*(1-q^2))
    (hl : 5/8 ≤ L) (hc : estimate q L)
    (slack : 2*L*spread v b < K*((1+q)*K-l*d*b*(1-b)+l*spread v b))
    (short : ¬certified q L → 2*spread v b ≤ (18/100)^2*K^2) :
    StrongPlan v y K := by
  have hp : box (demand v l) := by
    intro i; unfold demand
    exact ⟨mul_nonneg lp (sub_nonneg.mpr (hv i).2),
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (lower i) _) lp).trans cap⟩
  have wp := spread_nonneg v b
  apply strong_lottery (D:=2*spread v b) hv hy kp hq hq' hl hc hp he (by positivity) True
  · intro _
    obtain ⟨k,ek⟩ := hm
    refine ⟨k,?_⟩
    simp only [mass,dot,demand,one_mul,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum]
    linarith only [ek]
  · intro n; exact (n trivial).elim
  · intro _ i j
    by_cases h : i = j
    · rw [h,sub_self]; nlinarith
    nlinarith only [sq_pair v b h,sq_nonneg (v i+v j-2*b)]
  · exact ht
  · rw [demand_eq v b,sum]; linarith only [slack]
  · exact short

lemma strict_eight_last {v y : Fin 8 → ℝ} {K b : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) (ht : 0 < target v y)
    (lower : ∀ i, cut 8 ≤ v i) (sum : (∑ i, v i) = (8:ℝ)*b)
    (hk : 1749/1000 ≤ K) (hk' : K ≤ 175/100)
    (hb : 118/100*K ≤ 4*b) (hb' : 4*b ≤ 1185/1000*K) (hw : 45/1000 ≤ spread v b) :
    StrongPlan v y K := by
  let l := 5/(8*(1-b))
  have pb : 0 < 1-b := by linarith
  have el : l*8*(1-b) = 5 := by unfold l; field_simp
  have ll : 129/100 ≤ l := by unfold l; rw [le_div_iff₀ (by positivity)]; linarith
  have lu : l ≤ 131/100 := by unfold l; rw [div_le_iff₀ (by positivity)]; linarith
  have mass' : ∃ k : ℕ, l*(8:ℕ)*(1-b) = k := ⟨5,by norm_num; exact el⟩
  apply strict_fixed (l:=l) (L:=5/8) (q:=47/100) hv hy ht lower (by simpa using sum)
    (by linarith) (by linarith) (by norm_num [cut]; linarith) mass'
    (by norm_num) (by norm_num) (by linarith) le_rfl (Or.inl curve47)
  · norm_num only [Nat.cast_ofNat]
    have rw5 : l*8*b*(1-b) = 5*b := by linarith only [congrArg (fun t => t*b) el]
    rw [rw5]
    have h1 : 129/100*(1749/1000) ≤ K*l := by nlinarith only [hk,ll]
    have h2 : 0 ≤ 1185/1000*K-4*b := by linarith
    have sq : K^2 ≤ (175/100:ℝ)^2 := by nlinarith only [hk,hk']
    linarith only [mul_nonneg (show 0 ≤ K by linarith) h2,sq,hw,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ spread v b by linarith)]
  · intro n; exact (n curve47).elim

theorem strict_second (hd : 8 ≤ d) (hn : checkBand d (candidate d))
    {v y : Fin d → ℝ} (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) (ht : 0 < target v y)
    (j : Fin d) (bad : candidate d*((1+1/3)*candidate d-9/8*((d:ℝ)/4-spread v (1/2))) ≤
      5/8*(v j)^2) (diff : ∀ b, 0 < spread v b) : StrongPlan v y (candidate d) := by
  obtain ⟨b,hb,hb',sum,_,lower,lim⟩ := weak_narrow hd hn hv j bad
  obtain ⟨q,l,ql,qu,he,lp,cap,hm,link,alt⟩ := mid_parameters hd hn hb hb' lim
  have k := hn.2.2.1
  have kp : 0 < candidate d := by linarith
  have qp : 0 < q := by linarith
  have wp := diff b
  have basecase (L : ℝ) (hl : 5/8 ≤ L) (hc : estimate q L)
      (hkl : 2*L < candidate d*l)
      (short : ¬certified q L → 2*spread v b ≤ (18/100)^2*(candidate d)^2) :
      StrongPlan v y (candidate d) := by
    apply strict_fixed hv hy ht lower sum kp (show 0 ≤ l by linarith) cap hm qp qu he hl hc _ short
    rw [link]
    linarith only [mul_lt_mul_of_pos_right hkl wp]
  by_cases t : d = 8
  · have ll : 1033/1000 ≤ l := by
      have f : (18/100:ℝ)^2 ≤ q^2 := by nlinarith only [ql]
      linarith only [he,mul_le_mul_of_nonneg_left f (show 0 ≤ l by linarith)]
    have hk : 2*(9/10) < candidate d*l := by nlinarith only [k,ll]
    by_cases e : 185/1000 ≤ q
    · have c := curve_between (by norm_num) (by norm_num) (by norm_num) e qu
        curve185 (curve52 _ (Or.inl rfl))
      exact basecase _ (by norm_num) (Or.inl c) hk (fun n => (n c).elim)
    by_cases w : spread v b ≤ 45/1000
    · exact basecase _ (by norm_num) (Or.inr ⟨ql,le_of_not_ge e,rfl⟩) hk
        (fun _ => by nlinarith only [k,w])
    have f := alt.resolve_left e
    subst d
    apply strict_eight_last (K:=candidate 8) hv hy ht lower (by simpa using sum) k
      (by norm_num [candidate,index,switch]) _ _ (le_of_not_ge w)
    · linarith only [f,mul_le_mul_of_nonneg_right ql kp.le]
    · linarith only [f,mul_le_mul_of_nonneg_right (le_of_not_ge e) kp.le]
  · have h19 := hn.2.2.2.1.resolve_left t
    have c := curve_between (by norm_num) (by norm_num) (by norm_num) ql qu
      curve18 (curve52 _ (Or.inr rfl))
    exact basecase _ (by norm_num) (Or.inl c) (by nlinarith only [h19,lp]) (fun n => (n c).elim)
theorem strict_middle (hd : 8 ≤ d) {v y : Fin d → ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (ht : 0 < target v y) (diff : ∀ b, 0 < spread v b) :
    StrongPlan v y (remain (candidate d) v) := by
  have hn := all_band hd
  let K := candidate d
  let B := remain K v
  let G := (1+1/3)*B-9/8*((d:ℝ)/4-spread v (1/2))
  have m : (erased v).card ≤ d := by simpa using card_le_univ (erased v)
  have md : ((erased v).card:ℝ) ≤ d := by exact_mod_cast m
  have pd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk : 27/128*(d:ℝ) ≤ K := hn.1
  have bp : 0 < B := by unfold B remain; linarith
  have gp : 0 ≤ G := by unfold G B remain; linarith only [hk,erased_mass v,show (0:ℝ) ≤ (erased v).card by positivity]
  have hpos : ∀ i, 0 < v i ∧ v i ≤ 1 := fun i => ⟨by linarith [(hv i).1],(hv i).2⟩
  by_cases good : ∀ i ∈ frac (demand v (9/8)), 5/8*(v i)^2 < B*G
  · have gp' : 0 < G := by
      have e : 27/128*(d:ℝ) < K := by
        have a := hn.2.2.2.2.2.1
        have hk0 : 0 < candidate d := by unfold K at hk; linarith
        have cp : 0 < cv (candidate d) := by unfold cv; positivity
        have cq : 0 < cut d := by unfold cut; split <;> norm_num
        unfold offset at a
        unfold K
        linarith only [a,mul_pos cp (sq_pos_of_pos cq)]
      unfold G B remain; linarith only [e,erased_mass v,show (0:ℝ) ≤ (erased v).card by positivity]
    obtain ⟨D,dp,ub,db⟩ : ∃ D : ℝ, 0 ≤ D ∧
        (∀ i ∈ frac (demand v (9/8)), (v i)^2 ≤ D) ∧ 5/8*D < B*G := by
      by_cases t : (frac (demand v (9/8))).Nonempty
      · obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun i => (v i)^2) t
        exact ⟨_,sq_nonneg _,hm,good i hi⟩
      exact ⟨0,le_rfl,fun i h => (t ⟨i,h⟩).elim,by linarith [mul_pos bp gp']⟩
    have hp : box (demand v (9/8)) := by
      intro i; unfold demand; constructor <;> linarith [(hv i).1,(hv i).2]
    apply strong_lottery (D:=D) hpos hy bp (q:=1/3) (L:=5/8) (by norm_num) (by norm_num)
      le_rfl (Or.inl curve13) hp (by norm_num) dp False
    · intro h; contradiction
    · intro _ i hi; exact ub i hi
    · intro h; contradiction
    · exact ht
    · rw [demand_eq v (1/2)]
      unfold G at db; linarith only [db]
    · intro n; exact (n curve13).elim
  push Not at good
  obtain ⟨i,hi,fail⟩ := good
  have ne : v i ≠ 1 := by
    intro he
    have g := (partial_iff.mp hi).1
    simp [demand,he] at g
  by_cases z : (erased v).card = 0
  · have e : B = K := by unfold B remain; simp [z]
    unfold G at fail
    rw [e] at fail
    change StrongPlan v y B
    rw [e]
    exact strict_second hd hn hpos hy ht i fail diff
  exact (not_le_of_gt (strict_erased hd (Nat.one_le_iff_ne_zero.mpr z) m hk hn.2.2.1
    (hpos i).1 (hpos i).2 (spread_rest v i ne)) fail).elim

end GroupedSelection
end
