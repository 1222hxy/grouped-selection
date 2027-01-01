import LeveragePair
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000
variable {d N : ℕ}
theorem floor_transfer {C η σ M L : ℝ} (Lp : 0 ≤ L) (hd : 0 < d) (hn : 0 < (N:ℝ))
    (he : 0 < η) (he' : η ≤ 1/10) (hs : σ = η/(2*d)) (mp : 0 < M)
    (cap : 1 ≤ M*σ^2*η) (size : 2*(d:ℝ)*(1+L) ≤ η*N)
    (lim : M ≤ η*N) (big : 16*M^2*(d+1+L) ≤ η*N)
    (p w : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (cont : ∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i) →
      ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
        (∑ i, w i*g (x i) (t i)) ≤ C) :
    ∃ m : Fin d → ℕ, (∀ i, 0 < m i) ∧ (∀ i, L ≤ m i) ∧ (∑ i, m i) = N ∧
      ∑ i, w i*(g (N*p i) ((m i:ℝ)/N)/(1-p i)) ≤ (1+4*η)*(C+η) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have sp : 0 < σ := by rw [hs]; positivity
  let H := effective d N M σ p - d*L
  have pad (i : Fin d) : 0 ≤ padding N M σ (p i) ∧ padding N M σ (p i) ≤ σ*N := by
    unfold padding; split <;> constructor <;> first | exact le_rfl | positivity
  have lo : (1-η)*N ≤ H := by
    have b := sum_le_sum (s:=univ) (fun i _ => (pad i).2)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
    have e : d*(σ*N) = η*N/2 := by rw [hs]; field_simp
    unfold H effective; linarith
  have hi : H ≤ N := by
    unfold H effective
    linarith [sum_nonneg (s:=univ) (fun i _ => (pad i).1),mul_nonneg dp.le Lp]
  have ph : 0 < H := lt_of_lt_of_le (mul_pos (by linarith) hn) lo
  obtain ⟨t,ht,ts,tc⟩ := cont (fun i => H*p i) (fun i => mul_nonneg ph.le (hp i).1)
  let z := fun i => H*t i + padding N M σ (p i) + L
  have sz : ∑ i, z i = (N:ℝ)-d := by
    unfold z; rw [sum_add_distrib,sum_add_distrib,← mul_sum,ts,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    unfold H effective; ring
  have zl (i) : L ≤ z i := le_add_of_nonneg_left
    (add_nonneg (mul_nonneg ph.le (ht i)) (pad i).1)
  obtain ⟨m,ms,hmaz⟩ := make_counts hd z (fun i => Lp.trans (zl i)) sz
  refine ⟨m,fun i => (hmaz i).1,fun i => (zl i).trans (hmaz i).2.1,ms,?_⟩
  have bd (i : Fin d) : g (N*p i) ((m i:ℝ)/N)/(1-p i) ≤ (1+4*η)*(g (H*p i) (t i)+η) := by
    obtain ⟨_,l,u⟩ := hmaz i
    unfold z padding at l u
    by_cases e : (N:ℝ)*p i ≤ M
    · rw [if_pos e,add_zero] at l u
      exact bounded_price hn ph hi lo he he' (hp i).1 (ht i) (by linarith) (by linarith) e lim big
    · rw [if_neg e] at l
      have a : σ*N ≤ m i := by linarith [mul_nonneg ph.le (ht i)]
      apply le_trans (high_price hn mp (hp i).2 sp he (lt_of_not_ge e) a cap)
      have pg := g_pos (mul_nonneg ph.le (hp i).1) (ht i)
      nlinarith only [pg,he]
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (bd i) (hw i)))
  simp_rw [← mul_assoc, mul_comm (w _) (1+4*η),mul_assoc (1+4*η),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,sum_add_distrib,← sum_mul,sw,one_mul]
  exact add_le_add_left tc _
end GroupedSelection
end
