import Realize
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1000000
variable {m n : ℕ} {κ : ℝ}

lemma counted_positive {a : Fin m → ℕ} {h : Fin m → ℝ}
    (ha : 0 < ∑ j, a j) (hp : ∀ j, 0 < h j) : 0 < dotCount a h := by
  obtain ⟨j,p⟩ : ∃ j, 0 < a j := by
    by_contra! h
    exact ha.not_ge (sum_nonpos fun j _ => h j)
  exact lt_of_lt_of_le (mul_pos (by exact_mod_cast p : 0 < (a j:ℝ)) (hp j))
    (single_le_sum (f:=fun i => (a i:ℝ)*h i) (fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (hp i).le) (mem_univ j))

abbrev ScalarTie := ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℕ) → (Fin m → ℝ) → ℝ

def scalarRegression (n : ℕ) (κ : ℝ) (T : ScalarTie) : Set ℝ :=
  {b | ∃ m : ℕ, ∃ B : Block m κ, 0 < B.E ∧ ∀ a : Fin m → ℕ, (∑ j, a j) = n →
    b ≤ (B.loss (if 0 < B.M a then B.coef a else
      T m B.s a (fun j => if a j = 0 then 0 else B.y j))-B.E)/B.E}

theorem scalar_regression_exact (T : ScalarTie) (hn : 0 < n) (hk : 1 ≤ κ) :
    sSup (scalarRegression n κ T) =
      2*κ/(2*n-1+Real.sqrt ((2*(n:ℝ)-1)^2+4*κ*(κ-1))) := by
  apply scalar_sandwich hn hk
  · rintro b ⟨m,B,p,hard⟩
    obtain ⟨R,_,_,fit⟩ := B.normalize
    refine ⟨m,R,?_⟩
    rintro v ⟨a,s,h,rfl⟩
    obtain ⟨pos,e⟩ := fit a h
    have z := hard a s
    rw [if_pos pos,Block.excess,add_sub_cancel_left,e,mul_div_cancel_left₀ _ p.ne'] at z
    exact z
  intro m R pos en b h
  let B := R.raw 0 1
  have e : B.E = 1 := R.raw_energy 0 zero_le_one (Or.inr en)
  refine ⟨m,B,by rw [e]; norm_num,?_⟩
  intro a s
  have p := counted_positive (a:=a) (by omega) pos
  have u : 0 < B.M a := by rw [Rows.raw_mass]; exact p
  rw [if_pos u,Block.excess,add_sub_cancel_left,Rows.raw_fit R 0 zero_le_one a p,e,div_one,one_mul]
  exact h _ ⟨a,s,p,rfl⟩

end GroupedSelection
end
