import LowerLimit
import FloorTransfer

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1200000
variable {d N : ℕ}

lemma continuum_pos (hd : 0 < d) : 0 < continuum d :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_csSup (paper_bdd hd) (half_mem hd))

lemma pick_margin {C a : ℝ} (cp : 0 < C) (ha : C < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10 ∧ (1+4*ε)*(C+ε+ε) ≤ (1-ε)*a := by
  have ap := cp.trans ha
  let ε := min (1/10) ((a-C)/(4*C+3+a))
  have ep : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have eu : ε ≤ 1/10 := min_le_left _ _
  refine ⟨ε,ep,eu,?_⟩
  have e : ε*(4*C+3+a) ≤ a-C := (le_div_iff₀ (by positivity : 0 < 4*C+3+a)).mp
    (min_le_right _ _)
  linarith only [e,ep,mul_le_mul_of_nonneg_left eu ep.le]

lemma small_linear {κ : ℕ → ℝ} (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0))
    (A B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A+B*κ n ≤ ε*n := by
  have l := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop A).add
    ((tendsto_const_nhds (x:=B)).mul kl)
  rw [mul_zero,add_zero] at l
  filter_upwards [eventually_gt_atTop 0,l.eventually (Iio_mem_nhds he)] with n h b
  have np : 0 < (n:ℝ) := by exact_mod_cast h
  rw [← div_le_iff₀ np,add_div,mul_div_assoc]
  exact le_of_lt b

theorem repeat_upper (hd : 0 < d) {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n)
    (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    EventuallyUpper κ (fun n => lineBounds .repeatRows d n (κ n)) (continuum d) := by
  intro a ha
  obtain ⟨ε,ep,eu,fin⟩ := pick_margin (continuum_pos hd) ha
  let σ := ε/(2*d)
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have sp : 0 < σ := by unfold σ; positivity
  let M := 1/(σ^2*ε)
  have mp : 0 < M := by unfold M; positivity
  have cap : 1 ≤ M*σ^2*ε := by unfold M; apply le_of_eq; field_simp
  filter_upwards [eventually_gt_atTop 0,small_linear kl (2*d) (2*d/(2*ε)) ep,
    small_linear kl M 0 ep,small_linear kl (16*M^2*(d+1)) (16*M^2/(2*ε)) ep]
    with n np sz lim big
  rintro b ⟨D,_,_,l⟩
  have kp : 0 < κ n := by linarith [hk n]
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  let L := κ n/(2*ε)
  have lp : 0 ≤ L := by unfold L; positivity
  choose p hp pu e using fun i => leverage_pair (D.rows i) (hk n) ep (by linarith)
  obtain ⟨m,hm,ml,s,g⟩ := floor_transfer (C:=continuum d+ε) lp hd nr ep eu rfl mp cap
    (by unfold L; simp only [div_eq_mul_inv] at sz ⊢; linarith) (by linarith)
    (by unfold L; simp only [div_eq_mul_inv] at big ⊢; linarith)
    p D.w (fun i => ⟨hp i,pu i⟩) D.wp D.mass
    (approach_upper hd (by linarith) D.w D.wp D.mass)
  choose v hv ve using fun i => e i n (m i) np (hm i) (by
    have t := (div_le_iff₀ (by positivity : 0 < 2*ε)).mp (ml i); linarith)
  have lb := l m v hm ⟨s.le,fun _ => s⟩ (fun i => pick_repeat (hv i))
  have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (ve i) (D.wp i))
  simp only [mul_left_comm (D.w _) ((1-ε)*(n:ℝ)),mul_left_comm (D.w _) (κ n),← mul_sum] at z
  have up := z.trans (mul_le_mul_of_nonneg_left (g.trans fin) kp.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ kp]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-ε)
  linarith only [up,mul_le_mul_of_nonneg_left lb
    (mul_nonneg (by linarith : 0 ≤ 1-ε) nr.le)]

theorem leverage_limit (hd : 0 < d) {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n)
    (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * lineValue .repeatRows d n (κ n))
      atTop (𝓝 (continuum d)) :=
  asymptotic_join hk (free_lower hd .repeatRows hk kl) (repeat_upper hd hk kl)

end GroupedSelection
end
