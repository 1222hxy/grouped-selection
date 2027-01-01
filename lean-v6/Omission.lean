import RawLines
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1600000
variable {d N : ℕ} {κ b : ℝ} {r : Rule}

lemma missing_invariant (D : Design d κ) (L : ℝ) (T : Tie d)
    (a : MatrixRows D.size ℕ) (i : Fin d) (u : counts a i = 0)
    (x y : Fin d → ℝ) (off : ∀ j, j ≠ i → x j = y j) :
    linePredict T (constructed D L x) a i = linePredict T (constructed D L y) a i := by
  have az (k) : a i k = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=a i) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_eq u)
  have e (z : Fin d → ℝ) : (constructed D L z i).M (a i) = 0 := by
    simp [Block.M,dotCount,az]
  have mask : (fun j k => if a j k = 0 then 0 else (constructed D L x j).y k) =
      (fun j k => if a j k = 0 then 0 else (constructed D L y j).y k) := by
    funext j k
    by_cases eq : j = i
    · subst j; simp [az]
    simp only [constructed,off j eq]
  unfold linePredict
  rw [e,e,if_neg (lt_irrefl _),if_neg (lt_irrefl _),mask]
  rfl

lemma missing_close (D : Design d κ) (T : Tie d) (a : MatrixRows D.size ℕ)
    (x : Fin d → ℝ) (i : Fin d) (L : ℝ) (l : L = 2*(|b|+1))
    (h : regret T (constructed D L x) a < b) :
    |linePredict T (constructed D L x) a i-L*x i| < L/2 := by
  rw [constructed_regret] at h
  have size : (1:ℝ) ≤ D.size i := by exact_mod_cast (D.rows i).size
  let u := linePredict T (constructed D L x) a i-L*x i
  have q : u^2 < b := lt_of_le_of_lt
    ((le_mul_of_one_le_left (sq_nonneg u) size).trans
      (single_le_sum (f:=fun j => (D.size j:ℝ)*(linePredict T (constructed D L x) a j-L*x j)^2)
        (fun j _ => by positivity) (mem_univ i))) h
  change |u| < L/2
  rw [abs_lt]
  constructor <;> nlinarith [le_abs_self b,sq_nonneg (u+1/2),sq_nonneg (u-1/2)]

theorem regression_reduction (hd : 0 < d) (T : Tie d)
    (r : Rule) (N : ℕ) (κ : ℝ) (F : (Fin d → ℕ) → Prop) :
    regressionBounds T r N κ F = lineBounds r d N κ F := by
  apply Set.Subset.antisymm (raw_to_lines hd T)
  rintro b ⟨D,hf,hs,h⟩
  let L := 2*(|b|+1)
  have lp : 0 < L := by unfold L; positivity
  let Ω := MatrixRows D.size (Fin (N+1))
  let tally := fun (u : Ω) (i : Fin d) (j : Fin (D.size i)) => (u i j).val
  let bad := fun (u : Ω) (x : Fin d → ℝ) =>
    (∃ i, counts (tally u) i = 0) ∧ regret T (constructed D L x) (tally u) < b
  have thin (u : Ω) (ex : ∃ x, bad u x) : ∃ i, ∀ x, bad u x → ∀ y, bad u y →
      (∀ j, j ≠ i → x j = y j) → |x i-y i| < 1 := by
    obtain ⟨_,⟨i,hi⟩,_⟩ := ex
    refine ⟨i,?_⟩
    intro x hx y hy off
    have p := missing_close D T (tally u) x i L rfl hx.2
    have q := missing_close D T (tally u) y i L rfl hy.2
    rw [missing_invariant D L T _ i hi x y off,abs_lt] at p
    rw [abs_lt] at q ⊢
    constructor <;> apply lt_of_mul_lt_mul_left _ lp.le <;> linarith
  obtain ⟨x,hx⟩ := avoid_bad bad thin
  refine ⟨D.size,constructed D L x,hf,hs,fun i j => (Real.sqrt_pos.mpr (D.pos i j)).ne',
    by rw [constructed_energy]; norm_num,?_⟩
  intro a l
  by_cases p : ∀ i, 0 < counts a i
  · exact constructed_covered D L x T h a l p
  push Not at p
  obtain ⟨i,u⟩ := p
  have bound (j k) : a j k ≤ N :=
    (single_le_sum (f:=a j) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
      ((single_le_sum (f:=counts a) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans l.2.1.1)
  let v : Ω := fun j k => ⟨a j k,Nat.lt_succ_of_le (bound j k)⟩
  exact le_of_not_gt (fun e => hx v ⟨⟨i,Nat.eq_zero_of_le_zero u⟩,e⟩)

end GroupedSelection
end
