import Minimax
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
variable {d N : ℕ}

/-- Integer targets near a continuous plan. Inactive coordinates cost exactly one
row. All rounding errors stay bounded as N increases. -/
theorem round_active (s : Finset (Fin d))
    (z : Fin d → ℝ) (hz : ∀ i ∈ s, 1 ≤ z i)
    (hsum : ∑ i ∈ s, z i = (N:ℝ) - ((d:ℝ)-s.card)) :
    ∃ m : Fin d → ℕ, (∑ i, m i) = N ∧ (∀ i, 0 < m i) ∧
      (∀ i ∉ s, m i = 1) ∧ (∀ i ∈ s, |(m i:ℝ)-z i| ≤ 1) := by
  let f := fun i => if i ∈ s then ⌊z i⌋₊ else 1
  have eq := split_sum s (fun i => (f i:ℝ)) 1 (by intro i hi; simp [f,hi])
  have hi (i) (h : i ∈ s) : (f i:ℝ) ≤ z i := by
    simp only [f,if_pos h]; exact Nat.floor_le (by linarith [hz i h])
  have lo (i) (h : i ∈ s) : z i ≤ (f i:ℝ) + 1 := by
    simp only [f,if_pos h]; exact (Nat.lt_floor_add_one _).le
  have u := sum_le_sum hi
  have l := sum_le_sum lo
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at l
  have b : (∑ i, f i) ≤ N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_sum]; linarith
  have c : N ≤ (∑ i, f i) + s.card := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_add,Nat.cast_sum]; linarith
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (s:=s) (n:=N-∑ i, f i) (by omega)
  refine ⟨fun i => f i + if i ∈ A then 1 else 0,?_,?_,?_,?_⟩
  · rw [sum_add_distrib]
    simp [size,Nat.add_sub_of_le b]
  · intro i
    have e : 0 < f i := by
      unfold f; split
      · next h => exact Nat.floor_pos.mpr (hz i h)
      · omega
    exact lt_of_lt_of_le e (Nat.le_add_right _ _)
  · intro i h
    simp [f,h,show i ∉ A from fun t => h (sub t)]
  · intro i h
    dsimp only
    split <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith [hi i h,lo i h]

end GroupedSelection
end
