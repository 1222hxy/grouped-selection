import ScalarGap
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1600000
variable {n m : ℕ} {κ : ℝ}

def scalarFormula (n : ℕ) (κ : ℝ) :=
  2*κ/(2*n-1+Real.sqrt ((2*(n:ℝ)-1)^2+4*κ*(κ-1)))

lemma scalar_param (hn : 0 < n) (hk : 1 ≤ κ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ κ*Ufun ((n:ℝ)-1) a = 1 ∧
      scalarFormula n κ = 1/(1+2*((n:ℝ)-1)*a) := by
  let t := (n:ℝ)-1
  let b := 2*(n:ℝ)-1
  let d := Real.sqrt (b^2+4*κ*(κ-1))
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have bp : 0 < b := by unfold b; linarith
  have tp : 0 ≤ t := by unfold t; linarith
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  have ds : d^2 = b^2+4*κ*(κ-1) := Real.sq_sqrt (by nlinarith)
  have dk : 2*κ-1 ≤ d := by
    have b1 : 1 ≤ b := by unfold b; linarith
    nlinarith [sq_nonneg (b-1)]
  have kp : 0 < κ := by linarith
  let r := 2*κ/(b+d)
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ 1 := (div_le_one (by positivity : 0 < b+d)).mpr
    (by unfold b; linarith)
  have eq : (κ-1)*r^2 + (2*t+1)*r = κ := by
    rw [show 2*t+1=b by unfold t b; ring]
    unfold r
    field_simp
    nlinarith [ds]
  let a := 1/(κ+(κ-1)*r)
  have hkr : 0 < κ+(κ-1)*r := by nlinarith
  have ap : 0 < a := div_pos one_pos hkr
  have au : a ≤ 1 := (div_le_one hkr).mpr (by nlinarith)
  have ra : 1 = r*(1+2*t*a) := by
    unfold a
    rw [mul_one_div,show 1 + 2*t/(κ+(κ-1)*r) = ((κ+(κ-1)*r)+2*t)/(κ+(κ-1)*r)
      by rw [add_div,div_self hkr.ne'],← mul_div_assoc,eq_div_iff hkr.ne']
    linarith only [eq]
  refine ⟨a,ap,au,?_,(eq_div_iff (by positivity : 1+2*t*a ≠ 0)).mpr ra.symm⟩
  change κ*Ufun t a = 1
  unfold Ufun
  rw [← mul_div_assoc,div_eq_iff (by positivity)]
  have e : a*(κ+(κ-1)*r) = 1 := div_mul_cancel₀ _ hkr.ne'
  linarith only [congrArg (fun z => z*(1+2*t*a)) e,ra,
    congrArg (fun z => a*z) ra,congrArg (fun z => κ*a*z) ra]

lemma support_range {t a H κ M : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hk : 0 < κ) (he : κ*Ufun t a = 1) (hc : H ≤ κ*M) (hm : 0 ≤ M) (mu : M ≤ 1) :
    let r := max 0 (a+(H-1)/(κ*Uder t a))
    r ≤ M ∧ Ufun t r ≤ M := by
  have mm : M ≤ Ufun t M := by
    rw [Ufun,le_div_iff₀ (by positivity)]
    nlinarith
  have e := support_U ht ha hk he hc mm hm
  refine ⟨e,?_⟩
  rcases le_total (a+(H-1)/(κ*Uder t a)) 0 with b|b
  · rw [max_eq_left b]; simpa [Ufun] using hm
  rw [max_eq_right b]
  apply (tangent_U ht ha b).trans
  have d : 0 < Uder t a := by unfold Uder; positivity
  apply le_of_mul_le_mul_left _ hk
  rw [add_sub_cancel_left,mul_add,he,
    show κ*(Uder t a*((H-1)/(κ*Uder t a))) = H-1 by field_simp]
  linarith

theorem scalar_upper (hn : 0 < n) (hk : 1 ≤ κ) (R : Rows m κ) :
    ∃ v, R.attain n v ∧ v^2 ≤ scalarFormula n κ := by
  obtain ⟨a,ha,_,he,eq⟩ := scalar_param hn hk
  let t := (n:ℝ)-1
  have ht : 0 ≤ t := by unfold t; linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have kp : 0 < κ := by linarith
  have d : 0 < Uder t a := by unfold Uder; positivity
  let c := 2*t/((1+2*t*a)*(κ*Uder t a))
  have cp : 0 ≤ c := by unfold c; positivity
  rcases balanced_pair R cp hn with h|P
  · refine ⟨0,h,?_⟩
    rw [eq,zero_pow (by decide : 2 ≠ 0)]
    exact (by positivity : 0 ≤ 1/(1+2*t*a))
  let L := Classical.choice (pair_law R cp (Classical.choice P))
  let r := max 0 (a+(L.H-1)/(κ*Uder t a))
  have rp : 0 ≤ r := le_max_left _ _
  have mu : massRatio L.s L.p ≤ 1 := by
    unfold massRatio
    nlinarith [L.su,L.pu]
  obtain ⟨ru,um⟩ := support_range ht ha kp he L.cap (mr_pos L.sp L.su L.pp.le).le mu
  obtain ⟨k,hk',b⟩ := scalar_gap hn L.sp L.su L.pp L.pu rp ru um
  obtain ⟨v,att,vv⟩ := L.usePair n k hn hk'
  have up : L.V*(1+2*t*a) ≤ 1+2*t*r := by
    apply le_trans (mul_le_mul_of_nonneg_right L.bound (by positivity : 0 ≤ 1+2*t*a))
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_max_right 0 (a+(L.H-1)/(κ*Uder t a))) (by positivity : 0 ≤ 2*t)) (1:ℝ))
    unfold c
    apply le_of_eq
    field_simp
    ring
  refine ⟨v,att,?_⟩
  rw [eq,vv,le_div_iff₀ (by positivity : 0 < 1+2*t*a),mul_right_comm]
  have q : 0 ≤ pairRisk L.s L.p ((k:ℝ)/n) :=
    nonneg_of_mul_nonneg_right (vv ▸ sq_nonneg v) L.vp
  exact (mul_le_mul_of_nonneg_right up q).trans b

end GroupedSelection
end
