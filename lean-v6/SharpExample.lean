import Witness
import IntegerPlan

/-! Matching second-order upper bound for the family witnessing the lower bound. -/
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
variable {d N : ℕ}
set_option maxHeartbeats 1000000

lemma integer_remainder {H m r a L : ℝ} (hm : 0 < m) (hp : 0 < H)
    (hr : 0 < r) (ha : 0 ≤ a) (he : |r*m-H| ≤ L) (hh : 2*L ≤ H) :
    scaledError a (m/H) 1 ≤ (r-a)^2 +
      slope a r * (1/r-m/H) + 8*r^2*L^2/H^2 := by
  have h1 : H ≤ 2*r*m := by linarith [(abs_le.mp he).1]
  have h2 : H^2 + 2*(r-a)*m*H ≤ 8*r^2*m^2 := by
    linarith only [mul_le_mul_of_nonneg_right h1 hp.le,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ r*m by positivity),
      mul_nonneg ha (show 0 ≤ m*H by positivity)]
  have h3 : (r*m-H)^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg (r*m-H)) he 2
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (r*m-H))
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8*r^2*m^2 by positivity)
  have e := h4.trans h5
  have h6 : ((H/m-a)^2 - ((r-a)^2+slope a r * (1/r-m/H))) * (m^2*H^2) =
      (H^2 + 2*(r-a)*m*H) * (r*m-H)^2 := by
    unfold slope; field_simp; ring
  rw [scaledError,Nat.cast_one,one_div,inv_div]
  apply le_of_mul_le_mul_right _ (show 0 < m^2*H^2 by positivity)
  rw [add_mul,show 8*r^2*L^2/H^2*(m^2*H^2) = 8*r^2*m^2*L^2 by field_simp]
  linarith only [h6,e]

def radius (d : ℕ) := (index d:ℝ) + |(d:ℝ)-index d-shift d|
def remCost (d : ℕ) := (index d:ℝ) * (8*(index d:ℝ)^2*(radius d)^2)

theorem sharp_plan (hd : 4 ≤ d) (hn : d ≤ N)
    (hb : 2*radius d ≤ (N:ℝ)-shift d) :
    ∃ m k : Fin d → ℕ, (∑ i, m i) = N ∧ (∀ i, 0 < m i) ∧ (∀ i, k i ≤ m i) ∧
      ∑ i, scaledError (freq d) ((m i:ℝ)/((N:ℝ)-shift d)) (k i) ≤
        targetSum d N + remCost d / ((N:ℝ)-shift d)^2 := by
  let r : ℝ := index d
  let H := (N:ℝ)-shift d
  let a := freq d
  let z := ((N:ℝ)-((d:ℝ)-r))/r
  obtain ⟨hj,hjd⟩ := index_range hd
  have rp : 0 < r := by unfold r; exact_mod_cast (show 0 < index d by omega)
  have hp : 0 < H := by
    unfold H; unfold radius at hb; unfold r at rp; linarith [abs_nonneg ((d:ℝ)-index d-shift d)]
  have zn : 1 ≤ z := by
    apply (le_div_iff₀ rp).mpr
    linarith [show (d:ℝ) ≤ N by exact_mod_cast hn]
  have zt : r*z = (N:ℝ)-((d:ℝ)-r) := mul_div_cancel₀ _ rp.ne'
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin d))) (n:=index d)
    (by simp; omega)
  obtain ⟨m,sm,hm,out,near⟩ := round_active (N:=N) s (fun _ => z) (fun _ _ => zn)
    (by rw [sum_const,nsmul_eq_mul,hs]; exact zt)
  let k := fun i => if i ∈ s then 1 else (0:ℕ)
  refine ⟨m,k,sm,hm,fun i => by unfold k; split <;> have := hm i <;> omega,?_⟩
  have eq := split_sum s (fun i => (m i:ℝ)) 1 (fun i hi => by simp [out i hi])
  rw [← Nat.cast_sum,sm,hs] at eq
  have tg : ∑ i ∈ s, (m i:ℝ) = (N:ℝ)-((d:ℝ)-r) := by unfold r; linarith
  have hi (i) (h : i ∈ s) : |r*(m i:ℝ)-H| ≤ radius d := by
    have h1 := (abs_le.mp (near i h))
    have h2 := mul_le_mul_of_nonneg_left h1.1 rp.le
    have h3 := mul_le_mul_of_nonneg_left h1.2 rp.le
    change |r*(m i:ℝ)-H| ≤ r+|(d:ℝ)-r-shift d|
    unfold H
    rw [abs_le]
    constructor <;> linarith only [zt,h2,h3,le_abs_self ((d:ℝ)-r-shift d),
      neg_le_abs ((d:ℝ)-r-shift d)]
  rw [split_sum s _ (a^2) (fun i h => by simp [k,scaledError,h,a])]
  have est (i) (h : i ∈ s) : scaledError a ((m i:ℝ)/H) (k i) ≤ (r-a)^2 +
      slope a r*(1/r-(m i:ℝ)/H) + 8*r^2*(radius d)^2/H^2 := by
    rw [show k i = 1 from if_pos h]
    exact integer_remainder (by exact_mod_cast hm i) hp rp (freq_lt hd).1.le (hi i h) hb
  apply (add_le_add le_rfl (sum_le_sum est)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,hs,div_eq_mul_inv,← sum_mul,tg]
  change ((d:ℝ)-r)*a^2 + (r*(r-a)^2 + slope a r*(r*(1*r⁻¹)-((N:ℝ)-(d-r))*H⁻¹) +
    r*(8*r^2*(radius d)^2*(H^2)⁻¹)) ≤ _
  have z0 : (N:ℝ) = H+shift d := by unfold H; ring
  change _ ≤ branch d a r + (((d:ℝ)-r-shift d)*slope a r)/H +
    (r*(8*r^2*(radius d)^2))/H^2
  rw [z0]
  unfold branch
  apply le_of_eq
  field_simp
  ring


def sampleSet (d N : ℕ) : Set ℝ :=
  let p := freq d / ((N:ℝ)-shift d)
  {z | ∃ m k : Fin d → ℕ, (∑ i, m i) = N ∧ (∀ i, 0 < m i) ∧ (∀ i, k i ≤ m i) ∧
    z = (risk p (predict m k)-p*(1-p))/(p*(1-p))}

def sampleValue (d N : ℕ) := sInf (sampleSet d N)
def gapCurve (d N : ℕ) :=
  remCost d / ((N:ℝ)-shift d)^2 / (d * freq d) / ((N:ℝ)-shift d-freq d)

theorem sample_sandwich (hd : 4 ≤ d) :
    ∀ᶠ N : ℕ in atTop, lowerCurve d N ≤ sampleValue d N ∧
      sampleValue d N ≤ lowerCurve d N + gapCurve d N := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [shifted_ratio hd,eventually_ge_atTop d,
    hN.eventually (eventually_gt_atTop (shift d+freq d)),
    hN.eventually (eventually_gt_atTop (2*radius d+shift d))] with N b hn h h'
  have ap := (freq_lt hd).1
  have hp : 0 < (N:ℝ)-shift d := by linarith
  have np : 0 < (N:ℝ)-shift d-freq d := by linarith
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨m,k,sm,hm,hk,hi⟩ := sharp_plan hd hn (by linarith)
  let p := freq d / ((N:ℝ)-shift d)
  let z := (risk p (predict m k)-p*(1-p))/(p*(1-p))
  have mem : z ∈ sampleSet d N := ⟨m,k,sm,hm,hk,rfl⟩
  have lo : ∀ u ∈ sampleSet d N, lowerCurve d N ≤ u := by
    rintro _ ⟨m',k',sm',hm',_,rfl⟩
    exact b m' k' hm' sm'
  refine ⟨le_csInf ⟨_,mem⟩ lo,(csInf_le ⟨_,lo⟩ mem).trans ?_⟩
  have pp : 0 < p := div_pos ap hp
  have pu : p < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have ep : ((N:ℝ)-shift d)*p = freq d := mul_div_cancel₀ _ hp.ne'
  apply le_of_mul_le_mul_left _ hp
  unfold z
  rw [scale_identity dp hp pp pu,ep,uniform_loss dp ap,div_le_iff₀ (sub_pos.mpr pu),
    div_le_iff₀ (mul_pos dp ap)]
  apply hi.trans
  have e : candidate d = branch d (freq d) (index d) / ((d:ℝ)*freq d) := candidate_eq hd
  unfold p lowerCurve targetSum gapCurve
  rw [e]
  apply le_of_eq
  field_simp

lemma ratio_one (c : ℝ) : Tendsto (fun N : ℕ => (N:ℝ)/(N-c)) atTop (𝓝 1) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have l : Tendsto (fun N : ℕ => 1/(1-c/(N:ℝ))) atTop (𝓝 1) := by
    have a : Tendsto (fun N : ℕ => 1-c/(N:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (hN.const_div_atTop c)
    simpa [Pi.div_def] using (tendsto_const_nhds (x:=(1:ℝ))).div a one_ne_zero
  apply l.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  rw [show 1-c/(n:ℝ) = ((n:ℝ)-c)/n by field_simp,one_div,inv_div]

theorem sample_limit (hd : 4 ≤ d) :
    Tendsto (fun N : ℕ => (N:ℝ)*((N:ℝ)*sampleValue d N-candidate d)) atTop
      (𝓝 (nextCoeff d)) := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have g : Tendsto (fun N : ℕ => (N:ℝ)*N*gapCurve d N) atTop (𝓝 0) := by
    have p := ((ratio_one (shift d)).pow 2).mul (ratio_one (shift d+freq d))
    have q := p.mul (hN.const_div_atTop (remCost d / (d * freq d)))
    rw [mul_zero] at q
    apply q.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    change ((n:ℝ)/(n-shift d))^2 * ((n:ℝ)/(n-(shift d+freq d))) *
      (remCost d / (d * freq d) / n) = _
    rw [← sub_sub]
    unfold gapCurve
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  have upper := (curve_limit d).add g
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (curve_limit d) upper
  · filter_upwards [sample_sandwich hd] with n b
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left b.1
      (Nat.cast_nonneg _)) le_rfl) (Nat.cast_nonneg _)
  filter_upwards [sample_sandwich hd] with n b
  have v := mul_le_mul_of_nonneg_left b.2 (sq_nonneg (n:ℝ))
  change (n:ℝ)*((n:ℝ)*sampleValue d n-candidate d) ≤
    (n:ℝ)*((n:ℝ)*lowerCurve d n-candidate d) + (n:ℝ)*n*gapCurve d n
  linarith only [v]

end GroupedSelection
end
