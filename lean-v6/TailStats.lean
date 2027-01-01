import TailGap
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1250000
variable {m n N : ℕ} {κ δ : ℝ}

/-- Centered numerator and mass in the units of the distinct-row proof. -/
structure Stats (R : Rows m κ) (N : ℕ) (δ : ℝ) where
  u : Fin m → ℝ
  z : Fin m → ℝ
  T : Finset (Fin m)
  np : 0 < (N:ℝ)
  dp : 0 < δ
  du : δ ≤ 1/8
  small : 1/(N:ℝ) ≤ δ^4
  up : ∀ i ∈ T, δ ≤ |u i|
  low : ∀ i ∈ Tᶜ, |u i| ≤ δ
  su : ∑ i, u i = 0
  ss : ∑ i, u i^2 ≤ (m:ℝ)/N
  sign : 0 ≤ ∑ i ∈ T, u i
  zp : ∀ i, 0 ≤ z i
  zu : ∀ i, z i ≤ δ^4
  sz : ∑ i, z i = (m:ℝ)/N
  get : ∀ S : Finset (Fin m), 0 < (∑ i ∈ S, z i) → ∀ r : Rule,
    ∃ v, rowPick r R S.card v ∧ (N:ℝ)/κ*v^2 =
      ((∑ i ∈ S, u i)/(∑ i ∈ S, z i))^2

theorem make_stats (R : Rows m κ) (hk : 1 ≤ κ) (hn : 0 < (N:ℝ))
    (hd : 0 < δ) (du : δ ≤ 1/8) (sm : κ/N ≤ δ^4) :
    Nonempty (Stats R N δ) := by
  have kp : 0 < κ := by linarith
  let D := Real.sqrt (κ*N)
  have dp : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have ds : D^2 = κ*N := Real.sq_sqrt (by positivity)
  let f := fun i => R.h i*R.z i/D
  let T := univ.filter fun i => δ ≤ |f i|
  let s : ℝ := if 0 ≤ ∑ i ∈ T, f i then 1 else -1
  have ss : |s| = 1 := by unfold s; split <;> norm_num
  have sqs : s^2 = 1 := by unfold s; split <;> norm_num
  let u := fun i => s*f i
  let z := fun i => R.h i*(N:ℝ)⁻¹
  have au (i) : |u i| = |f i| := by rw [show u i = s*f i from rfl,abs_mul,ss,one_mul]
  have us (S : Finset (Fin m)) : ∑ i ∈ S, u i = s*((∑ i ∈ S, R.h i*R.z i)/D) := by
    unfold u f; rw [← mul_sum]; simp only [div_eq_mul_inv,← sum_mul]
  have zs (S : Finset (Fin m)) : ∑ i ∈ S, z i = (∑ i ∈ S, R.h i)/N := by
    unfold z; rw [← sum_mul,div_eq_mul_inv]
  refine ⟨⟨u,z,T,hn,hd,du,(div_le_div_of_nonneg_right hk hn.le).trans sm,
    fun i h => by rw [au]; exact (mem_filter.mp h).2,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    rw [au]
    exact le_of_not_ge fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rw [us,R.centered,zero_div,mul_zero]
  · have pt (i) : u i^2 ≤ R.h i*(R.z i)^2/N := by
      unfold u f
      rw [mul_pow,sqs,one_mul,div_pow,ds,mul_pow]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (R.cap i) (R.nonneg i)) (sq_nonneg (R.z i))]
    apply (sum_le_sum (s:=univ) (fun i _ => pt i)).trans
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_le_mul_of_nonneg_right R.energy (by positivity)
  · unfold u
    rw [← mul_sum]
    unfold s; split <;> linarith
  · exact fun i => mul_nonneg (R.nonneg i) (by positivity)
  · exact fun i => (div_le_div_of_nonneg_right (R.cap i) hn.le).trans sm
  · rw [zs,R.mass]
  intro S b r
  rw [zs] at b
  have p : 0 < ∑ i ∈ S, R.h i := by
    rw [lt_div_iff₀ hn,zero_mul] at b; exact b
  refine ⟨_,pick_subset R S r p,?_⟩
  rw [us,zs,div_pow,div_pow,mul_pow,sqs,div_pow,ds,div_pow]
  field_simp

variable {R : Rows m κ}

def Stats.b (D : Stats R N δ) := (∑ i ∈ D.T, D.u i)/((m:ℝ)/N)
def Stats.P (D : Stats R N δ) := D.T.filter fun i => 0 < D.u i
lemma Stats.cp (D : Stats R N δ) : 0 < (m:ℝ)/N :=
  div_pos (by exact_mod_cast R.size) D.np
lemma Stats.bp (D : Stats R N δ) : 0 ≤ D.b := div_nonneg D.sign D.cp.le
lemma Stats.tb (D : Stats R N δ) : ∑ i ∈ D.T, D.u i = (m:ℝ)/N*D.b :=
  (mul_div_cancel₀ _ D.cp.ne').symm
lemma Stats.ss_le (D : Stats R N δ) (S : Finset (Fin m)) : ∑ i ∈ S, D.u i^2 ≤ (m:ℝ)/N :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans D.ss
lemma Stats.pl (D : Stats R N δ) : (m:ℝ)/N*D.b ≤ ∑ i ∈ D.P, D.u i := by
  rw [← D.tb,P,sum_filter]
  exact sum_le_sum fun i _ => by split <;> linarith
lemma Stats.large (D : Stats R N δ) (i) (hi : i ∈ D.P) : δ ≤ D.u i := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  simpa only [abs_of_pos b] using D.up i a
lemma Stats.db (D : Stats R N δ) : δ*D.b ≤ 1 := by
  have q := mul_le_mul_of_nonneg_left D.pl D.dp.le
  rw [mul_sum] at q
  have h : (∑ i ∈ D.P, δ*D.u i) ≤ (m:ℝ)/N := by
    apply le_trans _ (D.ss_le D.P)
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (D.large i hi) (D.dp.trans_le (D.large i hi)).le
  apply le_of_mul_le_mul_left _ D.cp
  linarith only [q,h]
lemma Stats.tail_small (D : Stats R N δ) :
    D.T.card/(N:ℝ) ≤ δ^2*((m:ℝ)/N) ∧ (∑ i ∈ D.T, D.z i) ≤ δ^2*((m:ℝ)/N) := by
  have a : (D.T.card:ℝ)*δ^2 ≤ (m:ℝ)/N := by
    rw [← nsmul_eq_mul,← sum_const (s:=D.T)]
    apply le_trans _ (D.ss_le D.T)
    exact sum_le_sum fun i hi => by simpa using pow_le_pow_left₀ D.dp.le (D.up i hi) 2
  have b : (D.T.card:ℝ)*δ^4 ≤ δ^2*((m:ℝ)/N) := by
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg δ)]
  constructor
  · rw [← mul_one_div]; exact (mul_le_mul_of_nonneg_left D.small (by positivity)).trans b
  apply le_trans (sum_le_sum (s:=D.T) (fun i _ => D.zu i))
  rw [sum_const,nsmul_eq_mul]; exact b

end GroupedSelection
end
