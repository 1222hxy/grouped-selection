import PairLaw
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1200000
variable {m n N : ℕ} {κ : ℝ}

lemma pair_identity {s p u : ℝ} (hs : 0 < s) (su : s ≤ 1)
    (hp : 0 < p) (pu : p < 1) (hu : 0 ≤ u) :
    pairRisk s p u = s/(massRatio s u)^2 * ((u-p)^2/(p*(1-p))) := by
  have a := mr_pos hs su hp.le
  have b := mr_pos hs su hu
  have c := sub_pos.mpr pu
  have f : massRatio s p - p = s*(1-p) := by unfold massRatio; ring
  have e : 1-heavyFrac s p = s*(1-p)/massRatio s p := by
    unfold heavyFrac
    field_simp
    linarith
  have q : heavyFrac s u-heavyFrac s p = s*(u-p)/(massRatio s u*massRatio s p) := by
    unfold heavyFrac
    field_simp
    unfold massRatio
    ring
  rw [pairRisk,e,q,heavyFrac]
  field_simp


lemma grid_witness {p : ℝ} (hp : 0 < p) (pu : p < 1)
    (hn : 0 < n) (hN : 0 < N) :
    ∃ k : ℕ, k ≤ n ∧ (n:ℝ)*p ≤ k+1/2 ∧
      g (N*min p (1-p)) ((n:ℝ)/N) / (1-min p (1-p)) =
        N*(((k:ℝ)/n-p)^2/(p*(1-p))) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have Np : 0 < (N:ℝ) := by exact_mod_cast hN
  let x := min p (1-p)
  have xp : 0 < x := lt_min hp (by linarith)
  have xu : x ≤ 1/2 := by unfold x; exact min_le_iff.mpr (by rcases le_total p (1/2) with h|h <;> [left;right] <;> linarith)
  obtain ⟨j,jl,e⟩ := grid_count xp xu hN hn
  have a := g_cap (mul_pos Np xp) (div_pos np Np)
  rw [e] at a
  have eq : N*((j:ℝ)/n-x)^2/x * (N*x*((n:ℝ)/N)^2) = ((j:ℝ)-n*x)^2 := by
    field_simp
  rw [eq] at a
  have l : -1/2 ≤ (j:ℝ)-n*x ∧ (j:ℝ)-n*x ≤ 1/2 := by constructor <;> nlinarith
  change g (N*x) ((n:ℝ)/N) = _ at e
  change ∃ k : ℕ, k ≤ n ∧ (n:ℝ)*p ≤ k+1/2 ∧ g (N*x) ((n:ℝ)/N)/(1-x) = _
  rcases le_total p (1-p) with h|h
  · refine ⟨j,jl,?_,?_⟩
    · unfold x at l; rw [min_eq_left h] at l; linarith [l.1]
    rw [e,show x=p from min_eq_left h]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  refine ⟨n-j,by omega,?_,?_⟩
  · unfold x at l; rw [min_eq_right h] at l
    rw [Nat.cast_sub jl]; linarith [l.2]
  rw [e,show x=1-p from min_eq_right h,Nat.cast_sub jl,sub_sub_cancel]
  have dp := sub_pos.mpr pu
  field_simp
  ring

lemma pair_multiplier {s p ε H V : ℝ} (hk : 1 ≤ κ) (he : 0 < ε) (eu : ε < 1)
    (hs : 0 < s) (su : s ≤ 1) (hp : 0 < p)
    (cap : H ≤ κ*massRatio s p) (v : V ≤ 1+1/(1-ε)*(H-1))
    {k : ℕ} (hn : (0:ℝ) < n) (big : κ ≤ 2*ε*n)
    (near : (n:ℝ)*p ≤ k+1/2) :
    (1-ε)*V*s ≤ κ*(massRatio s ((k:ℝ)/n))^2 := by
  have kp : 0 < κ := by linarith
  have ep : 0 < 1-ε := by linarith
  have b : (1-ε)*V ≤ H-ε := by
    apply le_trans (mul_le_mul_of_nonneg_left v ep.le)
    exact le_of_eq (by field_simp; ring)
  apply le_trans (mul_le_mul_of_nonneg_right b hs.le)
  rcases Nat.eq_zero_or_pos k with z|z
  · rw [z,Nat.cast_zero,zero_div,massRatio,mul_zero,add_zero]
    rw [z,Nat.cast_zero] at near
    have a : κ*p ≤ ε := by
      apply le_of_mul_le_mul_left _ hn
      linarith only [mul_le_mul_of_nonneg_left near kp.le,big]
    unfold massRatio at cap
    have l : H-ε ≤ κ*s := by linarith only [cap,a,show 0 ≤ κ*s*p by positivity]
    linarith only [mul_le_mul_of_nonneg_right l hs.le]
  have r : p ≤ 2*((k:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ hn]
    linarith [show (1:ℝ) ≤ k by exact_mod_cast z]
  have g : massRatio s p*s ≤ (massRatio s ((k:ℝ)/n))^2 := by
    unfold massRatio
    linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg hs.le (sub_nonneg.mpr su)),
      sq_nonneg ((1-s)*((k:ℝ)/n))]
  linarith only [mul_le_mul_of_nonneg_left g kp.le,mul_le_mul_of_nonneg_right cap hs.le,
    mul_pos he hs]


lemma leverage_pair (R : Rows m κ) (hk : 1 ≤ κ) {ε : ℝ} (he : 0 < ε) (eu : ε < 1) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1/2 ∧ ∀ N n : ℕ, 0 < N → 0 < n → κ ≤ 2*ε*n →
      ∃ v, R.attain n v ∧
        (1-ε)*N*v^2 ≤ κ*(g (N*p) ((n:ℝ)/N)/(1-p)) := by
  have ep : 0 < 1-ε := by linarith
  have kp : 0 < κ := by linarith
  have cp := (one_div_pos.mpr ep).le
  by_cases zero : ∀ n : ℕ, 0 < n → R.attain n 0
  · refine ⟨0,le_rfl,by norm_num,fun N n _ hn _ => ⟨0,zero n hn,?_⟩⟩
    simp [g]
  push Not at zero
  obtain ⟨j,hj,z⟩ := zero
  obtain ⟨T⟩ := (balanced_pair R cp hj).resolve_left z
  obtain ⟨P⟩ := pair_law R cp T
  refine ⟨min P.p (1-P.p),le_min P.pp.le (sub_nonneg.mpr P.pu.le),?_,?_⟩
  · exact min_le_iff.mpr (by rcases le_total P.p (1/2) with h|h <;> [left;right] <;> linarith)
  intro N n hN hn big
  obtain ⟨k,l,near,eq⟩ := grid_witness P.pp P.pu hn hN
  obtain ⟨v,att,vv⟩ := P.usePair n k hn l
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := pair_multiplier hk he eu P.sp P.su P.pp P.cap P.bound np big near
  have b := mr_pos P.sp P.su (show 0 ≤ (k:ℝ)/n by positivity)
  have c : (1-ε)*P.V*(P.s/(massRatio P.s ((k:ℝ)/n))^2) ≤ κ := by
    rwa [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos b)]
  refine ⟨v,att,?_⟩
  rw [eq,vv,pair_identity P.sp P.su P.pp P.pu (by positivity)]
  have nn := div_nonneg (sq_nonneg ((k:ℝ)/n-P.p)) (mul_pos P.pp (sub_pos.mpr P.pu)).le
  linarith only [mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) nn)]

end GroupedSelection
end
