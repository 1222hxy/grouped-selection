import ScalarRegression
import Avoid
import Distinct
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1400000
variable {d N : ℕ} {κ b : ℝ} {r : Rule} {m : Fin d → ℕ}

abbrev MatrixRows (m : Fin d → ℕ) (α : Type) := ∀ i, Fin (m i) → α
abbrev Blocks (m : Fin d → ℕ) (κ : ℝ) := ∀ i, Block (m i) κ
abbrev Tie (d : ℕ) := ∀ m : Fin d → ℕ, MatrixRows m ℝ → MatrixRows m ℕ →
  MatrixRows m ℝ → Fin d → ℝ

def counts (a : MatrixRows m ℕ) (i : Fin d) := ∑ j, a i j
def legal (r : Rule) (N : ℕ) (a : MatrixRows m ℕ) :=
  0 < (∑ i, counts a i) ∧ r.budgetOK N (∑ i, counts a i) ∧
  (r ≠ .repeatRows → ∀ i j, a i j ≤ 1)

def linePredict (T : Tie d) (B : Blocks m κ) (a : MatrixRows m ℕ) (i : Fin d) :=
  if 0 < (B i).M (a i) then (B i).coef (a i)
  else T m (fun j => (B j).s) a (fun j k => if a j k = 0 then 0 else (B j).y k) i

def regret (T : Tie d) (B : Blocks m κ) (a : MatrixRows m ℕ) :=
  (∑ i, ((B i).loss (linePredict T B a i)-(B i).E))/(∑ i, (B i).E)

def regressionBounds (T : Tie d) (r : Rule) (N : ℕ) (κ : ℝ)
    (F : (Fin d → ℕ) → Prop := fun _ => True) : Set ℝ :=
  {b | ∃ m, ∃ B : Blocks m κ, F m ∧ (∀ i, r.admitSize N (m i)) ∧
    (∀ i j, (B i).s j ≠ 0) ∧ 0 < (∑ i, (B i).E) ∧
    ∀ a, legal r N a → b ≤ regret T B a}

lemma raw_to_lines (hd : 0 < d) (T : Tie d) {F : (Fin d → ℕ) → Prop} :
    regressionBounds T r N κ F ⊆ lineBounds r d N κ F := by
  rintro b ⟨m,B,hf,hs,p,h,hard⟩
  choose R hr using fun i => (B i).normalize
  let w := fun i => (B i).E / ∑ j, (B j).E
  have sw : ∑ i, w i = 1 := by
    simp only [w,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ h.ne']
  have norm (i) : w i = 0 ∨ (∑ j, (R i).h j*(R i).z j^2) = m i := by
    rcases (hr i).2.1 (p i) with e|e
    · left; simp [w,e]
    exact Or.inr e
  let D : Design d κ := ⟨m,R,fun i j => (hr i).1 j (p i j),w,
    fun i => div_nonneg (B i).ep h.le,sw,norm⟩
  refine ⟨D,hf,hs,?_⟩
  intro n v np budget pick
  choose a size pos fit once using pick
  have cn : counts (m:=m) a = n := funext size
  have l : legal r N (m:=m) a := by
    unfold legal
    rw [cn]
    exact ⟨(np ⟨0,hd⟩).trans_le (single_le_sum (fun j _ => Nat.zero_le (n j)) (mem_univ _)),
      budget,fun ne i => once i ne⟩
  apply (hard a l).trans
  apply le_of_eq
  unfold regret
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  obtain ⟨u,e⟩ := (hr i).2.2 (a i) (pos i)
  rw [linePredict,if_pos u,Block.excess,add_sub_cancel_left,e]
  have eq : (R i).fit (a i) = v i := fit i
  rw [eq]
  change _ = w i*v i^2
  unfold w
  ring

def constructed (D : Design d κ) (L : ℝ) (x : Fin d → ℝ) : Blocks D.size κ :=
  fun i => (D.rows i).raw (L*x i) (D.w i)

lemma constructed_energy (D : Design d κ) (L : ℝ) (x : Fin d → ℝ) :
    (∑ i, (constructed D L x i).E) = 1 := by
  apply Eq.trans _ D.mass
  exact sum_congr rfl fun i _ => (D.rows i).raw_energy _ (D.wp i) (D.norm i)

lemma constructed_regret (D : Design d κ) (L : ℝ) (x : Fin d → ℝ) (T : Tie d)
    (a : MatrixRows D.size ℕ) :
    regret T (constructed D L x) a =
      ∑ i, (D.size i:ℝ)*(linePredict T (constructed D L x) a i-L*x i)^2 := by
  rw [regret,constructed_energy,div_one]
  apply sum_congr rfl
  intro i _
  rw [Block.excess,add_sub_cancel_left]
  rfl

lemma constructed_covered (D : Design d κ) (L : ℝ) (x : Fin d → ℝ) (T : Tie d)
    (h : Hard r N D b) (a : MatrixRows D.size ℕ) (l : legal r N a)
    (p : ∀ i, 0 < counts a i) : b ≤ regret T (constructed D L x) a := by
  have pos (i) := counted_positive (a:=a i) (p i) (D.pos i)
  apply (h (counts a) (fun i => (D.rows i).fit (a i)) p l.2.1
    (fun i => ⟨a i,rfl,pos i,rfl,fun ne => l.2.2 ne i⟩)).trans
  rw [regret,constructed_energy,div_one]
  apply sum_le_sum
  intro i _
  have u : 0 < (constructed D L x i).M (a i) := by
    unfold constructed
    rw [Rows.raw_mass]
    exact pos i
  rw [linePredict,if_pos u,Block.excess,add_sub_cancel_left]
  exact ((D.rows i).raw_fit _ (D.wp i) (a i) (pos i)).ge

end GroupedSelection
end
