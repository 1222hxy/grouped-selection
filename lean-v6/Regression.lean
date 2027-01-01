import ScalarExact
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1400000
variable {m n : ℕ} {κ : ℝ}

/-- A column of predictors and the original responses. The remaining fields
are the cap and the normal equation for the full-data least-squares fit. -/
structure Block (m : ℕ) (κ : ℝ) where
  s : Fin m → ℝ
  y : Fin m → ℝ
  size : 0 < m
  X : ℝ
  xp : 0 < X
  mass : ∑ j, s j^2 = X
  cap : ∀ j, s j^2 ≤ κ*(X/m)
  μ : ℝ
  center : ∑ j, s j*(y j-s j*μ) = 0

variable (B : Block m κ)

def Block.loss (t : ℝ) := ∑ j, (B.y j-B.s j*t)^2
def Block.E := B.loss B.μ
def Block.M (a : Fin m → ℕ) := dotCount a (fun j => B.s j^2)
def Block.coef (a : Fin m → ℕ) := dotCount a (fun j => B.s j*B.y j) / B.M a

lemma Block.make_block (s y : Fin m → ℝ) (hm : 0 < m) (h : 0 < ∑ j, s j^2)
    (cap : ∀ j, s j^2 ≤ κ*((∑ l, s l^2)/m)) :
    ∃ B : Block m κ, B.s = s ∧ B.y = y := by
  refine ⟨⟨s,y,hm,_,h,rfl,cap,(∑ j, s j*y j)/(∑ j, s j^2),?_⟩,rfl,rfl⟩
  simp only [mul_sub,← mul_assoc,← sq,sum_sub_distrib,← sum_mul,mul_div_cancel₀ _ h.ne',sub_self]

lemma Block.excess (t : ℝ) : B.loss t = B.E+B.X*(t-B.μ)^2 := by
  have e (j) : (B.y j-B.s j*t)^2 = (B.y j-B.s j*B.μ)^2 +
      B.s j^2*(t-B.μ)^2 - B.s j*(B.y j-B.s j*B.μ)*(2*(t-B.μ)) := by ring
  unfold Block.E Block.loss
  simp only [e,sum_sub_distrib,sum_add_distrib,← sum_mul,B.mass,B.center,zero_mul,sub_zero]

lemma Block.training (a : Fin m → ℕ) (p : 0 < B.M a) (t : ℝ) :
    dotCount a (fun j => (B.y j-B.s j*t)^2) =
      dotCount a (fun j => (B.y j-B.s j*B.coef a)^2) + B.M a*(t-B.coef a)^2 := by
  have e : dotCount a (fun j => B.s j*B.y j) = B.M a*B.coef a :=
    (mul_div_cancel₀ _ p.ne').symm
  have f (j) : (a j:ℝ)*(B.y j-B.s j*t)^2 =
      a j*(B.y j-B.s j*B.coef a)^2 + a j*B.s j^2*(t^2-B.coef a^2) -
        a j*(B.s j*B.y j)*(2*(t-B.coef a)) := by ring
  unfold dotCount at e ⊢
  simp only [f,sum_sub_distrib,sum_add_distrib,← sum_mul,e]
  unfold Block.M dotCount
  ring

lemma Block.ep : 0 ≤ B.E := by unfold Block.E Block.loss; exact sum_nonneg fun _ _ => sq_nonneg _

def Block.Encodes (R : Rows m κ) : Prop :=
  (∀ j, B.s j ≠ 0 → 0 < R.h j) ∧
  ((∀ j, B.s j ≠ 0) → B.E = 0 ∨ ∑ j, R.h j*R.z j^2 = m) ∧
  ∀ a, 0 < dotCount a R.h → 0 < B.M a ∧
    B.X*(B.coef a-B.μ)^2 = B.E*(R.fit a)^2

lemma Block.normalize : ∃ R : Rows m κ, B.Encodes R := by
  have sum_div (f : Fin m → ℝ) (c : ℝ) : (∑ i, f i)/c = ∑ i, f i/c := by
    simp only [div_eq_mul_inv,sum_mul]
  let L := B.X/m
  have mp : 0 < (m:ℝ) := by exact_mod_cast B.size
  have xp := B.xp
  have lp : 0 < L := div_pos xp mp
  let r := fun j => B.y j-B.s j*B.μ
  let t := Real.sqrt (B.E/B.X)
  have tt : t^2 = B.E/B.X := Real.sq_sqrt (div_nonneg B.ep xp.le)
  have et : B.E = B.X*t^2 := by rw [tt,mul_div_cancel₀ _ xp.ne']
  let h := fun j => B.s j^2/L
  let z := fun j => r j/(B.s j*t)
  have hsum : ∑ j, h j = m := by
    unfold h
    rw [← sum_div,B.mass]
    unfold L
    field_simp
  have cent : ∑ j, h j*z j = 0 := by
    have e (j) : h j*z j = B.s j*r j/(L*t) := by
      by_cases b : B.s j = 0
      · simp [b,h]
      unfold h z
      by_cases u : t = 0
      · simp [u]
      field_simp
    simp only [e,← sum_div]
    rw [show ∑ j, B.s j*r j = 0 from B.center,zero_div]
  have en (j) : h j*z j^2 ≤ r j^2/(L*t^2) := by
    by_cases b : B.s j = 0
    · simp only [h,b,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,zero_mul]
      positivity
    by_cases u : t = 0
    · simp [z,u]
    exact le_of_eq (by unfold h z; field_simp)
  have en' : (∑ j, r j^2/(L*t^2)) = B.E/(L*t^2) := by rw [← sum_div]; rfl
  have full (u : t ≠ 0) : B.E/(L*t^2) = m := by
    rw [et]
    unfold L
    field_simp
  have bound : (∑ j, h j*z j^2) ≤ m := by
    apply (sum_le_sum (s:=univ) (fun j _ => en j)).trans
    rw [en']
    by_cases u : t = 0
    · simp [u]
    exact (full u).le
  let R : Rows m κ := ⟨h,z,B.size,fun j => div_nonneg (sq_nonneg _) lp.le,
    fun j => (div_le_iff₀ lp).mpr (B.cap j),hsum,cent,bound⟩
  refine ⟨R,fun j b => div_pos (sq_pos_of_ne_zero b) lp,?_,?_⟩
  · intro p
    by_cases u : t = 0
    · exact Or.inl (by rw [et,u]; ring)
    right
    rw [← full u,← en']
    apply sum_congr rfl
    intro j _
    have b := p j
    change h j*z j^2 = _
    unfold h z
    field_simp
  intro a pos
  have ma : dotCount a R.h = B.M a/L := by
    change dotCount a h = _
    simp only [Block.M,dotCount,h,← mul_div_assoc,← sum_div]
  rw [ma] at pos
  have ap : 0 < B.M a := by rw [lt_div_iff₀ lp] at pos; simpa using pos
  refine ⟨ap,?_⟩
  have point (j) : B.s j*B.y j = B.s j^2*B.μ + L*t*(h j*z j) := by
    by_cases b : B.s j = 0
    · simp [b,h]
    by_cases u : t = 0
    · have e : B.E = 0 := by rw [et,u]; ring
      have f : r j^2 ≤ B.E := single_le_sum (f:=fun i => r i^2)
        (fun i _ => sq_nonneg _) (mem_univ j)
      have zero : r j = 0 := by nlinarith
      unfold r at zero
      rw [sub_eq_zero.mp zero,u]
      ring
    unfold h z r
    field_simp
    ring
  have eq : dotCount a (fun j => B.s j*B.y j) =
      B.M a*B.μ + L*t*dotCount a (fun j => R.h j*R.z j) := by
    unfold Block.M dotCount
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only
    rw [point]
    change _ = _ + L*t*((a j:ℝ)*(h j*z j))
    ring
  rw [Block.coef,eq,Rows.fit,ma,et]
  field_simp
  ring

end GroupedSelection
end
