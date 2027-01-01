import Joint

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1200000
variable {m n : ℕ}

/-- Sufficient statistics in units of the population RMS residual.
The mean squared design length is one. A zero-length row can contribute
to the residual but has zero weight in the numerator. -/
structure Rows (m : ℕ) (κ : ℝ) where
  h : Fin m → ℝ
  z : Fin m → ℝ
  size : 0 < m
  nonneg : ∀ i, 0 ≤ h i
  cap : ∀ i, h i ≤ κ
  mass : ∑ i, h i = m
  centered : ∑ i, h i*z i = 0
  energy : ∑ i, h i*z i^2 ≤ m

variable {κ : ℝ}
def dotCount (a : Fin m → ℕ) (f : Fin m → ℝ) := ∑ i, (a i:ℝ)*f i

def Rows.fit (R : Rows m κ) (a : Fin m → ℕ) :=
  dotCount a (fun i => R.h i*R.z i) / dotCount a R.h

def Rows.attain (R : Rows m κ) (n : ℕ) (v : ℝ) : Prop :=
  ∃ a : Fin m → ℕ, (∑ i, a i) = n ∧ 0 < dotCount a R.h ∧ R.fit a = v

def mix (a b p : ℝ) := (1-p)*a+p*b
def massRatio (s p : ℝ) := s + (1-s)*p
def heavyFrac (s p : ℝ) := p / massRatio s p

lemma mr_pos {s p : ℝ} (hs : 0 < s) (su : s ≤ 1) (hp : 0 ≤ p) :
    0 < massRatio s p := add_pos_of_pos_of_nonneg hs (mul_nonneg (sub_nonneg.mpr su) hp)

lemma mr_gap {s p : ℝ} (hs : 0 < s) (su : s ≤ 1) (hp : 0 < p) (pu : p < 1) :
    0 < heavyFrac s p ∧ heavyFrac s p < 1 := by
  have e := mr_pos hs su hp.le
  refine ⟨div_pos hp e,(div_lt_one e).mpr ?_⟩
  unfold massRatio
  nlinarith

def twoCounts (i j : Fin m) (n k : ℕ) : Fin m → ℕ :=
  fun l => (if l = i then n-k else 0) + (if l = j then k else 0)

lemma two_size (i j : Fin m) (hk : k ≤ n) : ∑ l, twoCounts i j n k l = n := by
  simp [twoCounts,sum_add_distrib,Nat.sub_add_cancel hk]

lemma two_dot (i j : Fin m) {k : ℕ} (hn : 0 < (n:ℝ)) (hk : k ≤ n) (f : Fin m → ℝ) :
    dotCount (twoCounts i j n k) f = n * mix (f i) (f j) ((k:ℝ)/n) := by
  simp [dotCount,twoCounts,add_mul,ite_mul,sum_add_distrib,Nat.cast_sub hk,mix]
  field_simp


lemma linear_pair {a f : Fin m → ℝ} (ha : ∑ i, a i = 0) (hf : ∑ i, f i ≤ 0)
    (hz : ∀ i, a i = 0 → 0 ≤ f i) (ne : ∃ i, a i ≠ 0) :
    ∃ i j, a i < 0 ∧ 0 < a j ∧ ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      mix (a i) (a j) p = 0 ∧ mix (f i) (f j) p ≤ 0 := by
  obtain ⟨u,hu⟩ := ne
  have neg : ∃ i, a i < 0 := by
    by_contra! h
    exact hu (le_antisymm ((single_le_sum (f:=a) (fun i _ => h i) (mem_univ u)).trans_eq ha) (h u))
  have pos : ∃ i, 0 < a i := by
    by_contra! h
    have b := single_le_sum (f:=fun i => -a i) (fun i _ => neg_nonneg.mpr (h i)) (mem_univ u)
    rw [sum_neg_distrib,ha] at b
    exact hu (by linarith [h u])
  obtain ⟨v,hv⟩ := neg
  obtain ⟨i,hi,b⟩ := exists_max_image (univ.filter fun i => a i < 0) (fun i => f i/a i)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have ai := (mem_filter.mp hi).2
  let c := f i/a i
  have ex : ∃ j, 0 < a j ∧ f j ≤ c*a j := by
    by_contra! h
    have l (j) : c*a j ≤ f j := by
      rcases lt_trichotomy (a j) 0 with g|g|g
      · exact (div_le_iff_of_neg g).mp (b j (mem_filter.mpr ⟨mem_univ _,g⟩))
      · rw [g,mul_zero]; exact hz j g
      exact (h j g).le
    obtain ⟨j,hj⟩ := pos
    have e := sum_lt_sum (s:=univ) (fun j _ => l j) ⟨j,mem_univ _,h j hj⟩
    rw [← mul_sum,ha,mul_zero] at e
    exact (not_lt_of_ge hf) e
  obtain ⟨j,aj,le⟩ := ex
  have d : 0 < a j-a i := by linarith
  let p := -a i/(a j-a i)
  have pp : 0 < p := div_pos (by linarith) d
  have bal : mix (a i) (a j) p = 0 := by unfold mix p; field_simp; ring
  refine ⟨i,j,ai,aj,p,pp,(div_lt_one d).mpr (by linarith),bal,?_⟩
  have ci : c*a i = f i := div_mul_cancel₀ _ ai.ne
  unfold mix at *
  linarith only [mul_le_mul_of_nonneg_left le pp.le,congrArg (fun x => c*x) bal,
    congrArg (fun x => (1-p)*x) ci]

structure PairData (R : Rows m κ) (c : ℝ) where
  i : Fin m
  j : Fin m
  p : ℝ
  lo : 0 < R.h i
  ord : R.h i ≤ R.h j
  pos : 0 < p
  lt : p < 1
  bal : mix (R.h i*R.z i) (R.h j*R.z j) p = 0
  nz : R.z i ≠ 0
  est : mix (R.h i*R.z i^2) (R.h j*R.z j^2) p ≤ (1+c)*mix (R.h i) (R.h j) p - c

theorem balanced_pair (R : Rows m κ) {c : ℝ} (hc : 0 ≤ c) (hn : 0 < n) :
    R.attain n 0 ∨ Nonempty (PairData R c) := by
  by_cases e : ∃ i, 0 < R.h i ∧ R.z i = 0
  · obtain ⟨i,h,z⟩ := e
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    left
    refine ⟨twoCounts i i n 0,two_size _ _ (Nat.zero_le _),?_,?_⟩
    · simpa [two_dot i i np (Nat.zero_le n),mix] using mul_pos np h
    simp [Rows.fit,two_dot i i np (Nat.zero_le n),mix,z]
  push Not at e
  right
  let a := fun i => R.h i*R.z i
  let f := fun i => R.h i*R.z i^2-(1+c)*R.h i+c
  have fs : ∑ i, f i ≤ 0 := by
    unfold f
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,R.mass,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linarith [R.energy]
  have zp (i) (b : a i = 0) : R.h i = 0 := by
    by_contra no
    exact e i (lt_of_le_of_ne (R.nonneg i) (Ne.symm no)) ((mul_eq_zero.mp b).resolve_left no)
  have ne : ∃ i, a i ≠ 0 := by
    by_contra! h
    have s := R.mass
    simp [fun i => zp i (h i)] at s
    exact (show (0:ℝ) < m by exact_mod_cast R.size).ne s
  obtain ⟨i,j,b,l,p,hp,pu,bal,est⟩ := linear_pair (a:=a) (f:=f) R.centered fs
    (fun i hi => by simpa [f,zp i hi] using hc) ne
  have good (i) (hi : a i ≠ 0) : 0 < R.h i :=
    lt_of_le_of_ne (R.nonneg i) (by intro h; exact hi (by simp [a,← h]))
  have ip := good i b.ne
  have jp := good j l.ne'
  unfold mix a f at *
  rcases le_total (R.h i) (R.h j) with q|q
  · exact ⟨⟨i,j,p,ip,q,hp,pu,bal,e i ip,by unfold mix; linarith only [est]⟩⟩
  exact ⟨⟨j,i,1-p,jp,q,by linarith,by linarith,by unfold mix; linarith only [bal],
    e j jp,by unfold mix; linarith only [est]⟩⟩

end GroupedSelection
end
