import TailStats
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1300000
variable {m n N : ℕ} {κ δ : ℝ} {R : Rows m κ}

lemma stats_center {c r g t a b : ℝ}
    (dp : 0 < δ) (du : δ ≤ 1/8) (cp : 0 < c)
    (ts : 4*δ < t) (tu : t ≤ 1) (ap : 0 ≤ a) (au : a ≤ 2*δ^2)
    (rr : 0 ≤ r) (ru : r ≤ δ^2*c) (gu : g ≤ δ^2*c)
    (tc : t-a ≤ c-r) (bp : 0 ≤ b) (db : δ*b ≤ 1) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ a+β*(c-r) = t ∧
      t-4*δ^2 ≤ β*(c-g) ∧ |t*b-β*(c*b)| ≤ 2*δ := by
  have sq : δ^2 ≤ 1/2 := by nlinarith
  have rp : 0 < c-r := by nlinarith
  let β := (t-a)/(c-r)
  have hp : 0 ≤ β := div_nonneg (by nlinarith) rp.le
  have he : β*(c-r) = t-a := div_mul_cancel₀ _ rp.ne'
  have bl : β*c ≤ 2 := by linarith only [he,tu,ap,mul_le_mul_of_nonneg_left (show r ≤ c/2 by nlinarith) hp]
  have lim (x : ℝ) (h : x ≤ δ^2*c) : β*x ≤ 2*δ^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_left bl (sq_nonneg δ)]
  refine ⟨β,hp,(div_le_one rp).mpr tc,by linarith,by nlinarith [lim g gu],?_⟩
  rw [abs_le]
  have l := lim r ru
  have p := mul_nonneg hp rr
  have d := mul_le_mul_of_nonneg_left db dp.le
  constructor <;> linarith only [d,mul_le_mul_of_nonneg_right (show t-β*c ≤ 2*δ^2 by linarith) bp,
    mul_le_mul_of_nonneg_right (show -(2*δ^2) ≤ t-β*c by linarith) bp]

lemma Stats.prepare (D : Stats R N δ) (A : Finset (Fin m)) (sub : A ⊆ D.P)
    {t E : ℝ} (tp : 0 < t) (tu : t ≤ 1) (tc : t ≤ (m:ℝ)/N) (ep : 0 ≤ E)
    (near : |(∑ i ∈ A, D.u i)-t*D.b| ≤ E) (sm : ∑ i ∈ A, D.u i ≤ 2*t*D.b) :
    ∃ B ⊆ D.T, (B.card:ℝ)/N ≤ 2*δ^2 ∧
      t-(B.card:ℝ)/N ≤ (m:ℝ)/N-D.T.card/(N:ℝ) ∧
      |(∑ i ∈ B, D.u i)-t*D.b| ≤ E+2*δ := by
  have dp := D.dp
  have du := D.du
  have np := D.np
  have bp := D.bp
  have db := D.db
  rcases le_or_gt t ((m:ℝ)/N-D.T.card/(N:ℝ)) with h|h
  · have l : (A.card:ℝ)*δ ≤ 2*t*D.b := by
      rw [← nsmul_eq_mul,← sum_const (s:=A)]
      exact (sum_le_sum fun i hi => D.large i (sub hi)).trans sm
    have q : (A.card:ℝ)*δ^2 ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right l dp.le,
        mul_le_mul_of_nonneg_left db tp.le,tu]
    have b : (A.card:ℝ)/N ≤ 2*δ^2 := by
      rw [← mul_one_div]
      exact (mul_le_mul_of_nonneg_left D.small (by positivity : 0 ≤ (A.card:ℝ))).trans
        (by linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg δ)])
    exact ⟨A,sub.trans (filter_subset _ _),b,
      le_trans (sub_le_self _ (by positivity)) h,by linarith⟩
  have k := D.tail_small.1
  have low : δ^2 ≤ 1/2 := by nlinarith
  have c2 : (m:ℝ)/N ≤ 2 := by nlinarith [D.cp]
  have b : D.T.card/(N:ℝ) ≤ 2*δ^2 := by nlinarith
  refine ⟨D.T,Subset.rfl,b,by linarith,?_⟩
  rw [D.tb,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right tc bp))]
  linarith only [ep,mul_le_mul_of_nonneg_left db dp.le,
    mul_le_mul_of_nonneg_right (show (m:ℝ)/N-t ≤ 2*δ^2 by linarith) bp]

def penalty (δ t E : ℝ) := ((E+6*δ)/(t-4*δ^2))^2

lemma Stats.complete (D : Stats R N δ) (r : Rule) {E : ℝ}
    (ts : 4*δ < (n:ℝ)/N) (tu : (n:ℝ)/N ≤ 1) (tc : n ≤ m) (ep : 0 ≤ E)
    (A : Finset (Fin m)) (sub : A ⊆ D.P)
    (near : |(∑ i ∈ A, D.u i)-(n:ℝ)/N*D.b| ≤ E)
    (sm : ∑ i ∈ A, D.u i ≤ 2*((n:ℝ)/N)*D.b) :
    ∃ v, rowPick r R n v ∧ (N:ℝ)/κ*v^2 ≤ penalty δ ((n:ℝ)/N) E := by
  let t := (n:ℝ)/N
  have dp := D.dp
  have du := D.du
  have np := D.np
  have tp : 0 < t := by unfold t; linarith
  have p : 0 < t-4*δ^2 := by unfold t; nlinarith
  obtain ⟨B,hB,b,c,e⟩ := D.prepare A sub tp tu
    (div_le_div_of_nonneg_right (by exact_mod_cast tc) np.le) ep near sm
  obtain ⟨β,l,u,cnt,z,h⟩ := stats_center dp du D.cp ts tu (by positivity) b
    (by positivity) D.tail_small.1 D.tail_small.2 c D.bp D.db
  have he : (B.card:ℝ)+β*(D.Tᶜ.card:ℝ) = n := by
    have eq : D.T.card + D.Tᶜ.card = m := by simp
    have q : (D.T.card:ℝ)+D.Tᶜ.card = m := by exact_mod_cast eq
    field_simp at cnt
    linarith only [cnt,congrArg (fun x => β*x) q]
  obtain ⟨S,sz,bz,bu⟩ := complete_center (z:=D.z) hB l u dp.le D.low he
  have eq := sum_add_sum_compl D.T D.z
  rw [D.sz] at eq
  have zl : t-4*δ^2 ≤ ∑ i ∈ S, D.z i := by
    change t-4*δ^2 ≤ _ at z
    linarith only [z,congrArg (fun x => β*x) eq,bz,
      sum_nonneg (s:=B) (fun i _ => D.zp i)]
  have eq' := sum_add_sum_compl D.T D.u
  rw [D.su,D.tb] at eq'
  have u1 : |∑ i ∈ S, D.u i| ≤ E+6*δ := by
    rw [abs_le] at bu h e ⊢
    constructor <;> linarith only [bu.1,bu.2,h.1,h.2,e.1,e.2,congrArg (fun x => β*x) eq']
  obtain ⟨v,att,f⟩ := D.get S (p.trans_le zl) r
  rw [sz] at att
  refine ⟨v,att,?_⟩
  rw [f,penalty,← sq_abs,abs_div,abs_of_pos (p.trans_le zl)]
  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (p.trans_le zl).le)
    ((div_le_div_of_nonneg_right u1 (p.trans_le zl).le).trans
      (div_le_div_of_nonneg_left (by positivity) p zl)) 2

end GroupedSelection
end
