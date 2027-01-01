import Omission
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1400000
variable {d p : ℕ} {m : Fin d → ℕ} {κ : ℝ}

/-- Coordinate definition of linear independence over the reals. -/
def independentDirections (v : Fin d → Fin p → ℝ) :=
  ∀ c : Fin d → ℝ, (∀ j, ∑ i, c i*v i j = 0) → ∀ i, c i = 0

def theta (v : Fin d → Fin p → ℝ) (β : Fin p → ℝ) (i : Fin d) :=
  ∑ j, v i j*β j

lemma independent_separator {v : Fin d → Fin p → ℝ} (hv : independentDirections v)
    {S : Finset (Fin d)} {i : Fin d} (hi : i ∉ S)
    (solve : ∀ y : Fin d → ℝ, ∃ β, ∀ j ∈ S, theta v β j = y j) :
    ∃ β, (∀ j ∈ S, theta v β j = 0) ∧ theta v β i ≠ 0 := by
  by_contra! h
  choose u hu using fun k : Fin d => solve (fun j => if k = j then 1 else 0)
  let r := fun (l j : Fin p) => if j = l then (1:ℝ) else 0
  let z := fun l j => r l j - ∑ k ∈ S, v k l*u k j
  have eval (l t) : theta v (z l) t = v t l - ∑ k ∈ S, v k l*theta v (u k) t := by
    simp only [theta,z,mul_sub,sum_sub_distrib,mul_sum]
    rw [show (∑ j, v t j*r l j) = v t l by simp [r]]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have vanish (l) (t) (ht : t ∈ S) : theta v (z l) t = 0 := by
    rw [eval]
    have e : (∑ k ∈ S, v k l*theta v (u k) t) = v t l := by
      simp only [fun k => hu k t ht]
      simp [ht]
    rw [e,sub_self]
  let c := fun k => (if k = i then (1:ℝ) else 0) -
    (if k ∈ S then theta v (u k) i else 0)
  have eq (l) : ∑ k, c k*v k l = 0 := by
    have e := h (z l) (vanish l)
    rw [eval] at e
    simp only [c,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_mem]
    simp only [sum_ite_eq',mem_univ,if_true]
    simpa only [univ_inter,mul_comm] using e
  simpa [c,hi] using hv c eq i

theorem independent_surjective {v : Fin d → Fin p → ℝ} (hv : independentDirections v) :
    Function.Surjective (theta v) := by
  have solve (S : Finset (Fin d)) : ∀ y : Fin d → ℝ, ∃ β, ∀ j ∈ S, theta v β j = y j := by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨0,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨u,hu,hp⟩ := independent_separator hv hi ih
      intro y
      obtain ⟨β,hβ⟩ := ih y
      let a := (y i-theta v β i)/theta v u i
      refine ⟨fun j => β j+a*u j,?_⟩
      intro j hj
      have e : theta v (fun l => β l+a*u l) j = theta v β j+a*theta v u j := by
        simp only [theta,mul_add,sum_add_distrib,mul_sum,mul_left_comm a]
      rw [e]
      rcases mem_insert.mp hj with h|h
      · subst j; unfold a; rw [div_mul_cancel₀ _ hp]; ring
      rw [hβ j h,hu j h,mul_zero,add_zero]
  intro y
  obtain ⟨β,h⟩ := solve univ y
  exact ⟨β,funext fun i => h i (mem_univ _)⟩

def trainingLoss (B : Blocks m κ) (a : MatrixRows m ℕ) (t : Fin d → ℝ) :=
  ∑ i, dotCount (a i) (fun j => ((B i).y j-(B i).s j*t i)^2)

/-- On each observed direction the normal equations force the same fit.
The empty groups contribute zero training loss for all predictions. -/
lemma training_gap (B : Blocks m κ) (pos : ∀ i j, (B i).s j ≠ 0)
    (a : MatrixRows m ℕ) (T : Tie d) (t : Fin d → ℝ) :
    trainingLoss B a t = trainingLoss B a (linePredict T B a) +
      ∑ i, (B i).M (a i)*(t i-linePredict T B a i)^2 := by
  unfold trainingLoss
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 < counts a i
  · have p : 0 < (B i).M (a i) := counted_positive (a:=a i) (h:=fun j => (B i).s j^2)
      h (fun j => sq_pos_of_ne_zero (pos i j))
    rw [linePredict,if_pos p]
    exact (B i).training _ p _
  have z (j) : a i j = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=a i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (not_lt.mp h))
  simp [Block.M,dotCount,z]

theorem independent_fit {v : Fin d → Fin p → ℝ} (hv : independentDirections v)
    (B : Blocks m κ) (pos : ∀ i j, (B i).s j ≠ 0)
    (a : MatrixRows m ℕ) (T : Tie d) :
    ∃ β, theta v β = linePredict T B a ∧
      ∀ γ, trainingLoss B a (theta v β) ≤ trainingLoss B a (theta v γ) := by
  obtain ⟨β,e⟩ := independent_surjective hv (linePredict T B a)
  refine ⟨β,e,?_⟩
  intro γ
  rw [e,training_gap B pos a T (theta v γ)]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i _
  apply mul_nonneg _ (sq_nonneg _)
  unfold Block.M dotCount
  exact sum_nonneg fun _ _ => by positivity

theorem independent_optimum {v : Fin d → Fin p → ℝ} (hv : independentDirections v)
    (B : Blocks m κ) :
    ∃ β, (∑ i, (B i).loss (theta v β i)) = (∑ i, (B i).E) ∧
      ∀ γ, (∑ i, (B i).E) ≤ (∑ i, (B i).loss (theta v γ i)) := by
  obtain ⟨β,e⟩ := independent_surjective hv (fun i => (B i).μ)
  refine ⟨β,by rw [e]; rfl,?_⟩
  intro γ
  apply sum_le_sum
  intro i _
  rw [Block.excess]
  exact le_add_of_nonneg_right (mul_nonneg (B i).xp.le (sq_nonneg _))

end GroupedSelection
end
