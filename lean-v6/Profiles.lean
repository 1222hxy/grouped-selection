import CompleteSubset
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1400000
variable {m n N : ℕ} {κ δ η : ℝ} {R : Rows m κ}

inductive Mode where
  | zero | one | any
deriving DecidableEq

def charge (x t : ℝ) : Mode → ℝ
  | .zero => x
  | .one => (1/t-x)^2/x
  | .any => 1/(2*t)

def Offers (D : Stats R N δ) (t y : ℝ) :=
  ∃ A ⊆ D.P, (∑ i ∈ A, D.u i) ≤ 2*t*D.b ∧ ((∑ i ∈ A, D.u i)-t*D.b)^2 ≤ y

lemma Offers.mono {D : Stats R N δ} {t y z : ℝ} (h : Offers D t y)
    (e : y ≤ z) : Offers D t z := by
  obtain ⟨A,s,l,b⟩ := h
  exact ⟨A,s,l,b.trans e⟩

lemma Offers.use {D : Stats R N δ} (r : Rule) {y : ℝ} (h : Offers D ((n:ℝ)/N) y)
    (ts : 4*δ < (n:ℝ)/N) (tu : (n:ℝ)/N ≤ 1) (tc : n ≤ m) :
    ∃ v, rowPick r R n v ∧ (N:ℝ)/κ*v^2 ≤ penalty δ ((n:ℝ)/N) (Real.sqrt y) := by
  obtain ⟨A,s,l,b⟩ := h
  exact D.complete r ts tu tc (Real.sqrt_nonneg _) A s
    (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt b) l

structure Profile (D : Stats R N δ) (η : ℝ) where
  x : ℝ
  xp : 0 ≤ x
  offer : ∀ t : ℝ, 0 < t → t ≤ (m:ℝ)/N → ∀ k : Mode, (k = .one → 0 < x) →
    Offers D t ((1+η)*t^2*charge x t k)
  escape : ∀ t : ℝ, 0 < t → t ≤ (m:ℝ)/N → 2+η < η*t*x →
    Offers D t (2/(η*x))

lemma zero_offer (D : Stats R N δ) {t y : ℝ} (tp : 0 < t)
    (e : (t*D.b)^2 ≤ y) : Offers D t y :=
  ⟨∅,empty_subset _,by rw [sum_empty]; exact mul_nonneg (by positivity) D.bp,
    by rw [sum_empty,zero_sub,neg_sq]; exact e⟩

lemma profile_exists (D : Stats R N δ) (ep : 0 < η) : Nonempty (Profile D η) := by
  rcases D.bp.eq_or_lt with z|bp
  · refine ⟨⟨0,le_rfl,?_,?_⟩⟩
    · intro t tp _ k _
      apply zero_offer D tp
      rw [← z,mul_zero]
      cases k <;> simp [charge]
      positivity
    intro t tp _ e
    linarith
  obtain ⟨A,sub,pos,ub,alt⟩ := tail_atom D.large D.dp bp D.cp D.pl (D.ss_le D.P) ep
  let h := ∑ i ∈ A, D.u i
  let x := D.b/h
  have xp : 0 < x := div_pos bp pos
  have ex : h*x = D.b := mul_div_cancel₀ _ pos.ne'
  have bh : h*D.b ≤ 1+η := (le_div_iff₀ bp).mp ub
  have g (t : ℝ) (tp : 0 < t) (tc : t ≤ (m:ℝ)/N) :=
    tail_nearest D.large D.dp bp D.pl (D.ss_le D.P) tp tc
  refine ⟨⟨x,xp.le,?_,?_⟩⟩
  · intro t tp tc k _
    cases k with
    | zero =>
      apply zero_offer D tp
      rw [charge]
      have b : D.b^2 ≤ (1+η)*x := by
        linarith only [mul_le_mul_of_nonneg_right bh xp.le,congrArg (fun v => v*D.b) ex]
      linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg t)]
    | one =>
      have a : (h-t*D.b)^2 ≤ (1+η)*t^2*charge x t .one := by
        rw [charge,← mul_div_assoc,le_div_iff₀ xp]
        have e : (h-t*D.b)^2*x = h*D.b*t^2*(1/t-x)^2 := by
          rw [← ex]
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bh (sq_nonneg _)) (sq_nonneg _)
      rcases le_total h (2*t*D.b) with e|e
      · exact ⟨A,sub,e,a⟩
      exact zero_offer D tp ((pow_le_pow_left₀ (mul_nonneg tp.le bp.le)
        (show t*D.b ≤ h-t*D.b by linarith) 2).trans a)
    | any =>
      obtain ⟨B,f,b,_,e⟩ := g t tp tc
      refine ⟨B,f,b,e.trans ?_⟩
      rw [charge]
      field_simp
      nlinarith
  intro t tp tc big
  have a : η/(2*D.b) ≤ h := by
    rcases alt with a|a
    · exact a
    have l : η/(2+η)*t*D.b ≤ h :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tc (by positivity))
        bp.le) a
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at l
    have q := mul_le_mul_of_nonneg_right l xp.le
    exfalso
    linarith only [q,mul_lt_mul_of_pos_right big bp,congrArg (fun v => (2+η)*v) ex]
  obtain ⟨B,f,b,e,_⟩ := g t tp tc
  refine ⟨B,f,b,?_⟩
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) e 2).trans
  have l := (div_le_iff₀ (by positivity : 0 < 2*D.b)).mp a
  field_simp
  linarith only [mul_le_mul_of_nonneg_right l xp.le,congrArg (fun v => D.b*v) ex,
    sq_nonneg D.b]

end GroupedSelection
end
