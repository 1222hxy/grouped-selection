import PairLaw
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1400000
variable {m : ℕ} {κ : ℝ}

lemma count_pair (S : Finset (Fin m)) (a : Fin m → ℕ) (f : Fin m → ℝ) (A B : ℝ)
    (e : ∀ i, f i = if i ∈ S then B else A) :
    dotCount a f = ((∑ i, a i:ℕ) - (∑ i ∈ S, a i : ℕ) : ℝ)*A +
      (∑ i ∈ S, a i : ℕ)*B := by
  have p (i) : (a i:ℝ)*f i = (a i:ℝ)*A + if i ∈ S then (a i:ℝ)*(B-A) else 0 := by
    rw [e]
    split <;> ring
  unfold dotCount
  simp only [p,sum_add_distrib,sum_ite_mem,univ_inter,← sum_mul,Nat.cast_sum]
  ring

lemma sum_pair {p : ℝ} {S : Finset (Fin m)} (hs : (S.card:ℝ) = m*p)
    (f : Fin m → ℝ) (A B : ℝ) (e : ∀ i, f i = if i ∈ S then B else A) :
    ∑ i, f i = (m:ℝ)*mix A B p := by
  have b := count_pair S (fun _ => 1) f A B e
  simp [dotCount,hs] at b
  unfold mix
  linarith only [b]

/-- Binary two-length populations. All counts, including those
restricted to zero or one per index, have the indicated error. -/
theorem binary_rows {s p : ℝ} (hs : 0 < s) (su : s ≤ 1)
    (hp : 0 < p) (pu : p < 1) (cap : 1 ≤ κ*massRatio s p)
    (hm : 0 < m) (S : Finset (Fin m)) (size : (S.card:ℝ) = m*p) :
    ∃ R : Rows m κ, (∀ i, 0 < R.h i) ∧ (∑ i, R.h i*R.z i^2) = m ∧
      ∀ a : Fin m → ℕ, 0 < ∑ i, a i →
        ∃ k : ℕ, k ≤ ∑ i, a i ∧ (R.fit a)^2 = pairRisk s p ((k:ℝ)/(∑ i, a i : ℕ)) := by
  let M := massRatio s p
  let q := heavyFrac s p
  let D := Real.sqrt (q*(1-q))
  have mp : 0 < M := mr_pos hs su hp.le
  have qp : 0 < q := (mr_gap hs su hp pu).1
  have qu : q < 1 := (mr_gap hs su hp pu).2
  have v := mul_pos qp (sub_pos.mpr qu)
  have dp : 0 < D := Real.sqrt_pos.mpr v
  have ds : D^2 = q*(1-q) := Real.sq_sqrt v.le
  let h := fun i => if i ∈ S then 1/M else s/M
  let z := fun i => if i ∈ S then (1-q)/D else -q/D
  have h0 (i) : 0 < h i := by unfold h; split <;> positivity
  have cp (i) : h i ≤ κ := by
    unfold h
    split
    · exact (div_le_iff₀ mp).mpr cap
    exact (div_le_iff₀ mp).mpr (su.trans cap)
  have mass : ∑ i, h i = m := by
    rw [sum_pair size h (s/M) (1/M) (fun _ => rfl)]
    have e : mix (s/M) (1/M) p = 1 := by
      unfold mix
      field_simp
      unfold M massRatio
      ring
    rw [e,mul_one]
  have point (i) (l : ℕ) : h i*(z i)^l =
      if i ∈ S then (1/M)*((1-q)/D)^l else (s/M)*(-q/D)^l := by
    unfold h z
    split <;> rfl
  have avg (l : ℕ) : ∑ i, h i*(z i)^l =
      m*((1-q)*(-q/D)^l + q*((1-q)/D)^l) := by
    rw [sum_pair size _ _ _ (fun i => point i l)]
    have a : (1-p)*(s/M) = 1-q := by
      change _ = 1-p/M
      field_simp
      unfold M massRatio
      ring
    have b : p*(1/M) = q := by unfold q heavyFrac M; ring
    unfold mix
    rw [← mul_assoc,← mul_assoc p,a,b]
  have cent : ∑ i, h i*z i = 0 := by
    have e := avg 1
    simp only [pow_one] at e
    rw [e]; ring
  have energy : ∑ i, h i*(z i)^2 = m := by
    rw [avg]
    have e : (1-q)*(-q/D)^2 + q*((1-q)/D)^2 = 1 := by
      field_simp
      linarith only [ds]
    rw [e,mul_one]
  let R : Rows m κ := ⟨h,z,hm,fun i => (h0 i).le,cp,mass,cent,energy.le⟩
  refine ⟨R,h0,energy,?_⟩
  intro a na
  let k := ∑ i ∈ S, a i
  let n := ∑ i, a i
  let u := (k:ℝ)/n
  have np : 0 < (n:ℝ) := by exact_mod_cast na
  have up : 0 ≤ u := by unfold u; positivity
  have l : 0 < massRatio s u := mr_pos hs su up
  refine ⟨k,sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _),?_⟩
  have e1 : dotCount a h = n * massRatio s u / M := by
    rw [count_pair S a h (s/M) (1/M) (fun _ => rfl)]
    change ((n:ℝ)-k)*(s/M) + k*(1/M) = _
    unfold massRatio u
    field_simp
    ring
  have e2 : dotCount a (fun i => h i*z i) = ((k:ℝ) - n*massRatio s u*q)/(M*D) := by
    rw [count_pair S a _ (s/M*(-q/D)) (1/M*((1-q)/D))
      (by intro i; unfold h z; split <;> rfl)]
    change ((n:ℝ)-k)*(s/M*(-q/D)) + k*(1/M*((1-q)/D)) = _
    unfold massRatio u
    field_simp
    ring
  have e : R.fit a = (heavyFrac s u-q)/D := by
    change dotCount a (fun i => h i*z i) / dotCount a h = _
    rw [e1,e2,heavyFrac]
    change _ = (((k:ℝ)/n)/massRatio s u-q)/D
    field_simp

  rw [e,div_pow,ds]
  rfl

end GroupedSelection
end
