import Models
import ScalarGap

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1200000
variable {m n N d : ℕ} {κ : ℝ}

lemma effective_freq {H p X : ℝ} (hk : 1 ≤ κ) (hh : 0 < H)
    (hp : 0 < p) (ex : X = H*p/(1+(κ-1)*p)) :
    heavyFrac (1/κ) p = κ*X/H := by
  have k : 0 < κ := by linarith
  have d : 0 < 1+(κ-1)*p := by nlinarith
  have l := mr_pos (one_div_pos.mpr k) ((div_le_one k).mpr hk) hp.le
  rw [heavyFrac,ex]
  field_simp
  unfold massRatio
  field_simp

lemma risk_lower {H p X x : ℝ} (hk : 1 ≤ κ) (hh : 0 < H)
    (hp : 0 < p) (pu : p < 1) (ex : X = H*p/(1+(κ-1)*p))
    (xp : 0 < X) (xu : X ≤ x) (hn : 0 < (n:ℝ)) (k : ℕ) :
    ∃ t : ℝ, ∃ j : ℕ, 0 ≤ t ∧ t ≤ ((n:ℝ)+κ)/H ∧
      scaledError x t j / x ≤ H/κ * pairRisk (1/κ) p ((k:ℝ)/n) + (x-X) := by
  have kp : 0 < κ := by linarith
  have sp := one_div_pos.mpr kp
  have su := (div_le_one kp).mpr hk
  have px := xp.trans_le xu
  let u := ((n:ℝ)+κ)/H
  have up : 0 < u := by unfold u; positivity
  let q := heavyFrac (1/κ) p
  let v := heavyFrac (1/κ) ((k:ℝ)/n)
  obtain ⟨qp,qu⟩ := mr_gap sp su hp pu
  have hq : q = κ*X/H := effective_freq hk hh hp ex
  have e : H/κ * ((v-q)^2/q) ≤ H/κ * pairRisk (1/κ) p ((k:ℝ)/n) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos qp (sub_pos.mpr qu)) (by
      change q*(1-q) ≤ q; nlinarith)
  have val : H/κ * ((v-q)^2/q) = (H/κ*v-X)^2/X := by
    rw [hq]; field_simp
  rw [val] at e
  rcases le_total (1/x) u with b|b
  · refine ⟨1/x,1,by positivity,b,?_⟩
    rw [scaledError,Nat.cast_one,one_div,one_div,inv_inv,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div]
    exact add_nonneg ((div_nonneg (sq_nonneg _) xp.le).trans e) (sub_nonneg.mpr xu)
  rcases Nat.eq_zero_or_pos k with z|z
  · refine ⟨0,0,le_rfl,up.le,?_⟩
    have ve : v = 0 := by simp [v,heavyFrac,z]
    rw [ve,mul_zero,zero_sub,neg_sq,sq, mul_div_cancel_right₀ _ xp.ne'] at e
    rw [scaledError,Nat.cast_zero,zero_div,zero_sub,neg_sq,sq,mul_div_cancel_right₀ _ px.ne']
    linarith
  have vl : 1/u ≤ H/κ*v := by
    have a := heavyFrac_mono sp su (one_div_pos.mpr hn).le
      (div_le_div_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast z) hn.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left a (div_pos hh kp).le)
    have d : 0 < (n:ℝ)+κ-1 := by linarith
    rw [effective_freq (H:=H) hk hh (one_div_pos.mpr hn) rfl]
    unfold u
    have dd : 0 < 1+(κ-1)*(1/(n:ℝ)) := by
      have := sub_nonneg.mpr hk
      positivity
    field_simp
    rw [one_le_div (by linarith : 0 < (n:ℝ)+(κ-1))]
    linarith
  refine ⟨u,1,up.le,le_rfl,?_⟩
  have a : x ≤ 1/u := (le_div_iff₀ up).mpr (by
    rw [le_div_iff₀ px] at b; linarith)
  rw [scaledError,Nat.cast_one]
  apply le_trans _ (le_add_of_le_of_nonneg e (sub_nonneg.mpr xu))
  apply le_trans (div_le_div_of_nonneg_left (sq_nonneg _) xp xu)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr a) (by linarith) 2) xp.le

def RealizesLower (m : ℕ) (κ H x η : ℝ) :=
  ∃ R : Rows m κ, (∀ i, 0 < R.h i) ∧ (∑ i, R.h i*R.z i^2) = m ∧
    ∀ n v, 0 < n → R.attain n v → ∃ t : ℝ, ∃ k : ℕ, 0 ≤ t ∧ t ≤ ((n:ℝ)+κ)/H ∧
      scaledError x t k / x ≤ H/κ * v^2 + η

theorem lower_rows {H x η : ℝ} (hm2 : 1 < m) (hk : 1 ≤ κ) (hh : 0 < H)
    (hx : 0 ≤ x) (xu : x < H) (he : 0 < η)
    (dense : H/m < η/2) (small : κ/H*x^2 ≤ η/2) : RealizesLower m κ H x η := by
  have kp : 0 < κ := by linarith
  have hm : 0 < m := by omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  by_cases z : x ≤ η
  · let j : Fin m := ⟨0,hm⟩
    have mu : (1:ℝ) < m := by exact_mod_cast hm2
    obtain ⟨R,pos,en,_⟩ := binary_rows (s:=1) (p:=1/(m:ℝ)) one_pos le_rfl
      (by positivity) ((div_lt_one mp).mpr mu) (κ:=κ) (by simpa [massRatio] using hk)
      hm {j} (by simp [mp.ne'])
    refine ⟨R,pos,en,fun n v _ _ => ⟨0,0,le_rfl,by positivity,?_⟩⟩
    rcases hx.eq_or_lt with e|e
    · rw [← e,div_zero]; positivity
    rw [scaledError,Nat.cast_zero,zero_div,zero_sub,neg_sq,sq,mul_div_cancel_right₀ _ e.ne']
    exact le_add_of_nonneg_of_le (by positivity) z
  let k := ⌊(m:ℝ)*x/H⌋₊
  have l : (k:ℝ) ≤ m*x/H := Nat.floor_le (by positivity)
  have b : m*x/H < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at l
  rw [div_lt_iff₀ hh] at b
  have d := (div_lt_iff₀ mp).mp dense
  have a : 0 < (k:ℝ) := by
    by_contra! c
    linarith [mul_nonpos_of_nonpos_of_nonneg c hh.le,
      mul_lt_mul_of_pos_left (lt_of_not_ge z) mp]
  have u : (k:ℝ) < m := by nlinarith
  obtain ⟨S,_,eq⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin m))) (n:=k)
    (by simpa using (show k ≤ m by exact_mod_cast u.le))
  let p := (k:ℝ)/m
  have pp : 0 < p := div_pos a mp
  have pu : p < 1 := (div_lt_one mp).mpr u
  have cap : 1 ≤ κ*massRatio (1/κ) p := by
    unfold massRatio
    field_simp
    nlinarith
  obtain ⟨R,hR,en,fit⟩ := binary_rows (one_div_pos.mpr kp) ((div_le_one kp).mpr hk)
    pp pu cap hm S (by rw [eq]; exact (mul_div_cancel₀ _ mp.ne').symm)
  have px : H*p ≤ x := by unfold p; rw [← mul_div_assoc,div_le_iff₀ mp]; linarith
  have near : x - H*p ≤ η/2 := by
    apply le_of_mul_le_mul_right _ mp
    rw [sub_mul,mul_assoc,show p*m = k from div_mul_cancel₀ _ mp.ne']
    linarith
  let X := H*p/(1+(κ-1)*p)
  have dp : 1 ≤ 1+(κ-1)*p := by nlinarith
  have xp : 0 < X := div_pos (by positivity) (by linarith)
  have ub : X ≤ H*p := div_le_self (by positivity) dp
  have bnd : x-X ≤ η := by
    have e : X*(1+(κ-1)*p) = H*p := div_mul_cancel₀ _ (by linarith)
    have v : (κ-1)*p ≤ κ/H*x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hh]
      linarith only [mul_le_mul_of_nonneg_left px kp.le,mul_pos hh pp]
    have t := mul_le_mul (ub.trans px) v (mul_nonneg (sub_nonneg.mpr hk) pp.le) hx
    linarith only [t,e,small,near]
  refine ⟨R,hR,en,?_⟩
  rintro n v hn ⟨c,sm,_,rfl⟩
  obtain ⟨j,_,e⟩ := fit c (by omega)
  rw [sm] at e
  obtain ⟨t,l',tp,tl,q⟩ := risk_lower hk hh pp pu (X:=X) rfl xp (ub.trans px)
    (show 0 < (n:ℝ) by exact_mod_cast hn) j
  exact ⟨t,l',tp,tl,by rw [e]; linarith⟩

end GroupedSelection
end
