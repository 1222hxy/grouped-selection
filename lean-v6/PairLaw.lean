import WeightedRows

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1000000
variable {m : ℕ} {κ : ℝ}

lemma pair_avg {a b p z y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) :
    0 < mix a b p ∧ mix a b p = b*massRatio (a/b) p ∧
    mix (a*z) (b*y) p / mix a b p = z + heavyFrac (a/b) p*(y-z) := by
  have hb := ha.trans_le hab
  have h : 0 < mix a b p := by unfold mix; nlinarith
  have e : mix a b p = b*massRatio (a/b) p := by unfold mix massRatio; field_simp; ring
  refine ⟨h,e,?_⟩
  rw [heavyFrac,show massRatio (a/b) p = mix a b p/b from (eq_div_iff hb.ne').mpr (by linarith)]
  field_simp
  unfold mix
  ring

def pairRisk (s p u : ℝ) :=
  (heavyFrac s u - heavyFrac s p)^2 / (heavyFrac s p * (1-heavyFrac s p))

structure PairLaw (R : Rows m κ) (c : ℝ) where
  s : ℝ
  p : ℝ
  H : ℝ
  V : ℝ
  sp : 0 < s
  su : s ≤ 1
  pp : 0 < p
  pu : p < 1
  hp : 0 < H
  cap : H ≤ κ*massRatio s p
  vp : 0 < V
  bound : V ≤ 1+c*(H-1)
  usePair : ∀ n k : ℕ, 0 < n → k ≤ n →
    ∃ v, R.attain n v ∧ v^2 = V * pairRisk s p ((k:ℝ)/n)

lemma pair_law (R : Rows m κ) {c : ℝ} (hc : 0 ≤ c) (T : PairData R c) :
    Nonempty (PairLaw R c) := by
  let i := T.i
  let j := T.j
  let p := T.p
  let s := R.h i / R.h j
  let H := mix (R.h i) (R.h j) p
  let q := heavyFrac s p
  let z := R.z j - R.z i
  let V := q*(1-q)*z^2
  have jp := T.lo.trans_le T.ord
  have sp : 0 < s := div_pos T.lo jp
  have su : s ≤ 1 := (div_le_one jp).mpr T.ord
  obtain ⟨qp,qu⟩ := mr_gap sp su T.pos T.lt
  obtain ⟨hp,eq,bal⟩ := pair_avg T.lo T.ord T.pos.le (z:=R.z i) (y:=R.z j)
  change mix (R.h i*R.z i) (R.h j*R.z j) p / H = R.z i + q*z at bal
  rw [T.bal,zero_div] at bal
  have zp : z ≠ 0 := by intro h; rw [h,mul_zero,add_zero] at bal; exact T.nz bal.symm
  have vp : 0 < V := mul_pos (mul_pos qp (sub_pos.mpr qu)) (sq_pos_of_ne_zero zp)
  have cap : H ≤ κ*massRatio s p := eq.trans_le (mul_le_mul_of_nonneg_right
    (R.cap j) (mr_pos sp su T.pos.le).le)
  have e : V*H = mix (R.h i*R.z i^2) (R.h j*R.z j^2) p := by
    apply (eq_div_iff (show H ≠ 0 from hp.ne')).mp
    rw [(pair_avg T.lo T.ord T.pos.le (z:=R.z i^2) (y:=R.z j^2)).2.2]
    change V = R.z i^2 + q*(R.z j^2-R.z i^2)
    unfold V
    have yi : R.z i = -(q*z) := by linarith only [bal]
    have yj : R.z j = z-q*z := by linarith only [bal,show z = R.z j-R.z i from rfl]
    rw [yi,yj]; ring
  have bound : V ≤ 1+c*(H-1) := by
    apply le_of_mul_le_mul_right _ (show 0 < H from hp)
    have est : V*H ≤ (1+c)*H-c := e.trans_le T.est
    linarith only [est,mul_nonneg hc (sq_nonneg (H-1))]
  refine ⟨⟨s,p,H,V,sp,su,T.pos,T.lt,hp,cap,vp,bound,?_⟩⟩
  intro n k hn hk
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := (k:ℝ)/n
  have up : 0 ≤ u := by unfold u; positivity
  obtain ⟨l,_,a⟩ := pair_avg T.lo T.ord up (z:=R.z i) (y:=R.z j)
  refine ⟨R.z i + heavyFrac s u*z,⟨twoCounts i j n k,two_size i j hk,?_,?_⟩,?_⟩
  · rw [two_dot i j np hk]; exact mul_pos np l
  · unfold Rows.fit
    rw [two_dot i j np hk,two_dot i j np hk,mul_div_mul_left _ _ np.ne']
    exact a
  change (R.z i + heavyFrac s u*z)^2 = (q*(1-q)*z^2) * ((heavyFrac s u-q)^2/(q*(1-q)))
  have q0 : 0 < q := qp
  have q1 : 0 < 1-q := sub_pos.mpr qu
  rw [show R.z i = -(q*z) by linarith only [bal]]
  field_simp
  ring

end GroupedSelection
end
