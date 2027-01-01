import BinaryRows
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1000000

/-- The three sampling rules. In each one we work with covered
allocations. For nonzero design lengths the selected mass is positive. -/
inductive Rule where
  | repeatRows
  | distinct
  | atMost
deriving DecidableEq

variable {d N : ℕ} {κ : ℝ}

def Rule.admitSize (r : Rule) (N m : ℕ) := r = .distinct → N ≤ m
def Rule.budgetOK (r : Rule) (N t : ℕ) :=
  t ≤ N ∧ (r ≠ .atMost → t = N)

def rowPick (r : Rule) {m : ℕ} (R : Rows m κ) (t : ℕ) (v : ℝ) :=
  ∃ a : Fin m → ℕ, (∑ j, a j) = t ∧ 0 < dotCount a R.h ∧
    R.fit a = v ∧ (r ≠ .repeatRows → ∀ j, a j ≤ 1)

structure Design (d : ℕ) (κ : ℝ) where
  size : Fin d → ℕ
  rows : ∀ i, Rows (size i) κ
  pos : ∀ i j, 0 < (rows i).h j
  w : Fin d → ℝ
  wp : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  norm : ∀ i, w i = 0 ∨ (∑ j, (rows i).h j*(rows i).z j^2) = size i

def Hard (r : Rule) (N : ℕ) (D : Design d κ) (b : ℝ) : Prop :=
  ∀ (m : Fin d → ℕ) (v : Fin d → ℝ), (∀ i, 0 < m i) →
    r.budgetOK N (∑ i, m i) → (∀ i, rowPick r (D.rows i) (m i) (v i)) →
    b ≤ ∑ i, D.w i*(v i)^2

def lineBounds (r : Rule) (d N : ℕ) (κ : ℝ)
    (sizes : (Fin d → ℕ) → Prop := fun _ => True) : Set ℝ :=
  {b | ∃ D : Design d κ, sizes D.size ∧
    (∀ i, r.admitSize N (D.size i)) ∧ Hard r N D b}

def lineValue (r : Rule) (d N : ℕ) (κ : ℝ) := sSup (lineBounds r d N κ)

def fixedValue (d N : ℕ) (κ : ℝ) (size : Fin d → ℕ) :=
  sSup (lineBounds .distinct d N κ (fun m => m = size))

lemma pick_repeat {m n : ℕ} {R : Rows m κ} {v : ℝ} (h : R.attain n v) :
    rowPick .repeatRows R n v := by
  obtain ⟨a,s,p,e⟩ := h
  exact ⟨a,s,p,e,fun ne => (ne rfl).elim⟩

lemma pick_subset {m : ℕ} (R : Rows m κ) (S : Finset (Fin m)) (r : Rule)
    (h : 0 < ∑ i ∈ S, R.h i) :
    rowPick r R S.card ((∑ i ∈ S, R.h i*R.z i)/(∑ i ∈ S, R.h i)) := by
  let a := fun i => if i ∈ S then 1 else (0:ℕ)
  have eq (f : Fin m → ℝ) : dotCount a f = ∑ i ∈ S, f i := by
    simp [dotCount,a,ite_mul,sum_ite_mem]
  exact ⟨a,by simp [a],by rw [eq]; exact h,by rw [Rows.fit,eq,eq],
    fun _ i => by unfold a; split <;> omega⟩

lemma pick_all {m : ℕ} (R : Rows m κ) (r : Rule) : rowPick r R m 0 := by
  have h : 0 < ∑ i, R.h i := by rw [R.mass]; exact_mod_cast R.size
  simpa [R.centered] using pick_subset R univ r h

end GroupedSelection
end
