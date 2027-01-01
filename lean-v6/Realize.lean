import Regression
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1200000
variable {m n : ℕ} {κ w : ℝ} (R : Rows m κ)

def Rows.raw (c w : ℝ) : Block m κ where
  s j := Real.sqrt (R.h j)
  y j := Real.sqrt (R.h j)*(c+Real.sqrt (w/m)*R.z j)
  size := R.size
  X := m
  xp := by exact_mod_cast R.size
  mass := by simpa only [Real.sq_sqrt (R.nonneg _)] using R.mass
  cap j := by
    have mp : 0 < (m:ℝ) := by exact_mod_cast R.size
    rw [Real.sq_sqrt (R.nonneg j),div_self mp.ne',mul_one]
    exact R.cap j
  μ := c
  center := by
    have e (j) : Real.sqrt (R.h j)*(Real.sqrt (R.h j)*(c+Real.sqrt (w/m)*R.z j) -
        Real.sqrt (R.h j)*c) = Real.sqrt (w/m)*(R.h j*R.z j) := by
      calc
        _ = Real.sqrt (w/m)*((Real.sqrt (R.h j))^2*R.z j) := by ring
        _ = _ := by rw [Real.sq_sqrt (R.nonneg j)]
    simp only [e,← mul_sum,R.centered,mul_zero]

lemma Rows.raw_energy (c : ℝ) (wp : 0 ≤ w)
    (norm : w = 0 ∨ ∑ j, R.h j*R.z j^2 = m) : (R.raw c w).E = w := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast R.size
  have e (j) : ((R.raw c w).y j-(R.raw c w).s j*c)^2 =
      w/m*(R.h j*R.z j^2) := by
    change (Real.sqrt (R.h j)*(c+Real.sqrt (w/m)*R.z j)-Real.sqrt (R.h j)*c)^2 = _
    rw [← mul_sub,add_sub_cancel_left,mul_pow,mul_pow,Real.sq_sqrt (R.nonneg j),
      Real.sq_sqrt (div_nonneg wp mp.le)]
    ring
  change (∑ j, ((R.raw c w).y j-(R.raw c w).s j*c)^2) = _
  simp only [e,← mul_sum]
  rcases norm with e|e
  · simp [e]
  rw [e,div_mul_cancel₀ _ mp.ne']

lemma Rows.raw_mass (c w : ℝ) (a : Fin m → ℕ) :
    (R.raw c w).M a = dotCount a R.h := by
  unfold Block.M
  congr 1
  funext j
  exact Real.sq_sqrt (R.nonneg j)

lemma Rows.raw_fit (c : ℝ) (wp : 0 ≤ w) (a : Fin m → ℕ) (p : 0 < dotCount a R.h) :
    (R.raw c w).X*((R.raw c w).coef a-(R.raw c w).μ)^2 = w*(R.fit a)^2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast R.size
  let t := Real.sqrt (w/m)
  have eq : (R.raw c w).coef a = c+t*R.fit a := by
    rw [Block.coef,Rows.raw_mass,Rows.fit,← mul_div_assoc,div_eq_iff p.ne',add_mul,div_mul_cancel₀ _ p.ne']
    unfold dotCount
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change (a j:ℝ)*(Real.sqrt (R.h j)*(Real.sqrt (R.h j)*(c+t*R.z j))) = _
    rw [← mul_assoc (Real.sqrt _),← sq,Real.sq_sqrt (R.nonneg j)]
    ring
  rw [eq]
  change (m:ℝ)*(c+t*R.fit a-c)^2 = _
  rw [add_sub_cancel_left,mul_pow,show t^2 = w/m from Real.sq_sqrt (by positivity)]
  field_simp

end GroupedSelection
end
