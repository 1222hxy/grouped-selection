import Minimax
import Second

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 850000
variable {d N : ℕ}

lemma rational_freq (d N : ℕ) :
    ∃ q : ℚ, (q:ℝ) = freq d / ((N:ℝ)-shift d) := by
  let j : ℚ := index d
  let a : ℚ := (3*j^2+3*j+1)/(4*j+2)
  let E : ℚ → ℚ := fun r => 2*(r-a)*r^2
  refine ⟨a / ((N:ℚ)-((d:ℚ)-j-1-E j/(E (j+1)-E j))),?_⟩
  unfold shift slope freq switch E a j
  push_cast
  rfl

lemma rational_size {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (hr : ∃ q : ℚ, (q:ℝ) = p) :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Finset (Fin n), (S.card:ℝ) = n*p := by
  obtain ⟨q,rfl⟩ := hr
  have dn : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have h : (q.num:ℝ) = (q.den:ℝ)*(q:ℝ) := by
    conv_rhs => rw [Rat.cast_def]
    field_simp
  have pos : 0 ≤ q.num := by
    have he : 0 ≤ (q.num:ℝ) := by rw [h]; positivity
    exact_mod_cast he
  have num : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
  have small : (q.num.toNat:ℝ) ≤ q.den := by
    rw [num,h]; nlinarith
  have a : q.num.toNat ≤ q.den := by exact_mod_cast small
  obtain ⟨S,_,he⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin q.den))) (n:=q.num.toNat)
    (by simpa using a)
  exact ⟨q.den,q.den_pos,S,by rw [he,num,h]⟩

/-- Translate the labels before taking the supremum. This prevents an empty group
from saving a compulsory row even if a zero prediction was previously perfect. -/
theorem covered_witness (hd : 0 < d) {p c : ℝ} (hp : 0 < p) (hu : p < 1)
    (hr : ∃ q : ℚ, (q:ℝ) = p)
    (hc : ∀ m k : Fin d → ℕ, (∀ i, 0 < m i) → (∑ i, m i) = N →
      c ≤ (risk p (predict m k)-p*(1-p))/(p*(1-p))) :
    c ∈ rawBounds d N := by
  obtain ⟨n,hn,S,hS⟩ := rational_size hp hu hr
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have vp := mul_pos hp (sub_pos.mpr hu)
  let M := 1 + |c*(p*(1-p))*d|
  let Y := fun j => if j ∈ S then (1:ℝ) else 0
  let y := fun j => M + Y j
  have sy : (∑ j, y j) = n*(M+p) := by
    have e : ∑ j, Y j = (n:ℝ)*p := by simpa [Y,sum_boole] using hS
    simp only [y,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,e]
    ring
  have base : (∑ _i : Fin d, SSE y (M+p)) = n*(p*(1-p)*d) := by
    have t : SSE y (M+p) = SSE Y p := by
      unfold SSE
      exact sum_congr rfl (fun i _ => by unfold y; ring)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,t]
    unfold Y
    rw [binary_risk S hS]; ring
  have v := mul_pos np (mul_pos vp dp)
  refine ⟨fun _ => n,fun _ => y,fun _ => M+p,fun _ => hn,fun _ => sy,base.symm ▸ v,?_⟩
  intro m z sm hz
  have diff : (∑ i, SSE y (z i)) - (∑ _i : Fin d, SSE y (M+p)) =
      (n:ℝ) * ∑ i, (z i - (M+p))^2 := by
    simp_rw [sse_identity y sy (z _)]
    rw [sum_add_distrib,← mul_sum,add_sub_cancel_left]
  rw [diff,base,le_div_iff₀ v,← mul_assoc,mul_comm c (n:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ np.le
  by_cases full : ∀ i, 0 < m i
  · have counts (i : Fin d) : ∃ k : ℕ, z i = M + (k:ℝ)/m i := by
      obtain ⟨f,hf⟩ := hz i
      refine ⟨(univ.filter fun j => f j ∈ S).card,?_⟩
      have mp : (0:ℝ) < m i := by exact_mod_cast full i
      rw [hf]
      simp only [y,Y,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← sum_filter,add_div]
      simp [mp.ne']
    choose k hk using counts
    have b := hc m k full sm
    rw [risk_split dp,add_sub_cancel_left,le_div_iff₀ vp,le_div_iff₀ dp] at b
    rw [← mul_assoc]
    apply b.trans
    exact sum_le_sum fun i _ => by rw [hk]; unfold predict; exact le_of_eq (by ring)
  push Not at full
  obtain ⟨i,hi⟩ := full
  have ez : z i = 0 := by
    obtain ⟨f,hf⟩ := hz i
    rw [hf]; simp [show m i = 0 by omega]
  apply le_trans _ (single_le_sum (f:=fun j => (z j-(M+p))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [ez,← mul_assoc]
  have hh : c*(p*(1-p))*d ≤ M-1 := by unfold M; rw [add_sub_cancel_left]; exact le_abs_self _
  have hM : 1 ≤ M := by unfold M; exact le_add_of_nonneg_right (abs_nonneg _)
  nlinarith [sq_nonneg (M+p-1)]

theorem raw_second_lower (hd : 4 ≤ d) :
    ∀ᶠ N : ℕ in atTop, lowerCurve d N ∈ rawBounds d N := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [shifted_ratio hd,hN.eventually (eventually_gt_atTop (shift d+freq d))] with N b h
  have ap := (freq_lt hd).1
  have hp : 0 < (N:ℝ)-shift d := by linarith
  exact covered_witness (by omega) (div_pos ap hp) ((div_lt_iff₀ hp).mpr (by linarith))
    (rational_freq d N) b


/-- Convert a rational finite lower curve to the second-order coefficient. -/
theorem curve_limit (d : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)*((N:ℝ)*lowerCurve d N - candidate d)) atTop
      (𝓝 (nextCoeff d)) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim (x : ℝ) : Tendsto (fun N : ℕ => x/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have aux (x : ℝ) : Tendsto (fun N : ℕ => 1-x/(N:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (lim x)
  let T := extra d / (d * freq d)
  let B := (freq d+shift d)*candidate d
  have l : Tendsto (fun N : ℕ =>
      (B + T / (1-shift d/(N:ℝ))) / (1-(shift d+freq d)/(N:ℝ))) atTop (𝓝 (B+T)) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x:=B)).add
      ((tendsto_const_nhds (x:=T)).div (aux (shift d)) one_ne_zero)).div
        (aux (shift d+freq d)) one_ne_zero
  apply l.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop (shift d)),
    hN.eventually (eventually_gt_atTop (shift d+freq d))] with N hn hs ha
  have p : 0 < (N:ℝ)-shift d := by linarith
  have q : 0 < (N:ℝ)-shift d-freq d := by linarith
  have ee : 1-shift d/(N:ℝ) = ((N:ℝ)-shift d)/N := by field_simp
  have ef : 1-(shift d+freq d)/(N:ℝ) = ((N:ℝ)-shift d-freq d)/N := by field_simp; ring
  rw [ee,ef]
  unfold lowerCurve B T
  field_simp
  ring

theorem second_lower (hd : 4 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, nextCoeff d - ε <
      (N:ℝ)*((N:ℝ)*supInf (dataFamily d N) - candidate d) := by
  have pd : 0 < d := by omega
  obtain ⟨n,h⟩ := upper_eventually pd he
  filter_upwards [eventually_ge_atTop n,raw_second_lower hd,
    (curve_limit d).eventually (Ioi_mem_nhds (show nextCoeff d - ε < nextCoeff d by linarith))]
    with N hn mem l
  have hb := (h N hn).1
  rw [data_supInf pd ⟨_,mem⟩ hb]
  exact lt_of_lt_of_le l (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left (le_csSup hb mem) (Nat.cast_nonneg N)) le_rfl) (Nat.cast_nonneg N))


lemma candidate_bounds (hd : 8 ≤ d) :
    27/128*(d:ℝ) ≤ candidate d ∧ candidate d ≤ 219/1000*(d:ℝ) := by
  rcases lt_or_ge d 48 with h|h
  · exact ⟨(band hd h).1,(band hd h).2.1⟩
  obtain ⟨a,b⟩ := Kbounds (show 32 ≤ d by omega)
  exact ⟨a,by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩

lemma candidate_le_freq (hd : 4 ≤ d) : candidate d ≤ freq d := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have a := (freq_lt hd).1
  have h : (index d:ℝ) ≤ 2 * freq d := by
    have t : 3*(index d:ℝ) ≤ 4*freq d := (switch_spec (index_range hd).1).2.2.1
    linarith
  change freq d - 2*(index d:ℝ)^2/d + (index d:ℝ)^3/(d*freq d) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (index d:ℝ))]

theorem uniform_lower_mem (hd : 8 ≤ d) (hn : d ≤ N) :
    candidate d/N + (27/128)^2*((d:ℝ)/N)^2 ∈ rawBounds d N := by
  have h4 : 4 ≤ d := by omega
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨_,_,p,u,f⟩ := frequency_spec h4 hn
  have hq : ∃ q : ℚ, (q:ℝ) = frequency d N :=
    ⟨(ones d:ℚ)/rows d N,by unfold frequency; push_cast; rfl⟩
  apply covered_witness (by omega) p u hq
  intro m k _ sm
  have h := finite_lower h4 hn m k sm
  apply le_of_mul_le_mul_left _ np
  apply le_trans _ h
  apply (le_div_iff₀ (sub_pos.mpr u)).mpr
  have e := (candidate_bounds hd).1
  have e' : 27/128*(d:ℝ) ≤ (N:ℝ)*frequency d N := e.trans ((candidate_le_freq h4).trans_eq f.symm)
  have q := mul_le_mul e e' (by positivity) (by linarith)
  field_simp
  linarith only [q,mul_nonneg (sq_nonneg (d:ℝ)) p.le]

end GroupedSelection
end
