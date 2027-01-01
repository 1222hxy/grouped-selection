import Uniqueness
import SharpExample

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 750000
variable {d : ℕ}

/-- Cost of choosing one rare observation per active group, scaling all
active shares by a common factor when the total would exceed one. -/
def loadSum (x : Fin d → ℝ) (S : Finset (Fin d)) := ∑ i ∈ S, 1/x i

def subsetLoss (x w : Fin d → ℝ) (S : Finset (Fin d)) :=
  (∑ i, w i*x i) - (∑ i ∈ S, w i*x i)*(1-(max 1 (loadSum x S)-1)^2)

lemma plain_plan (hd : 8 ≤ d) {v y : Fin d → ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) :
    Plan v y (candidate d) := by
  rcases lt_or_ge d 48 with ht|ht
  · obtain ⟨a,s,b,h,l,g⟩ := middle_plan hd ht hv hy
    have p : remain (candidate d) v ≤ candidate d := sub_le_self _ (by positivity)
    exact ⟨a,s,b,h,l.trans (mul_le_mul_of_nonneg_right p (by linarith)),g⟩
  obtain ⟨a,s,b,h,_,l,g⟩ := selection_plan ht hv hy
  have p : budget (candidate d) (spread v (1/2)) ≤ candidate d := by
    unfold budget
    split
    · exact le_rfl
    rename_i he
    linarith
  exact ⟨a,s,b,h,l.trans (mul_le_mul_of_nonneg_right p (by linarith)),g⟩

theorem subset_plan (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, candidate d ≤ x i ∧ x i ≤ 9*candidate d)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ S, subsetLoss x w S ≤ candidate d := by
  classical
  let K := candidate d
  have kp : 0 < K := by unfold K; linarith [(all_band hd).2.2.1]
  have xp (i) : 0 < x i := kp.trans_le (hx i).1
  let v := fun i => K/x i
  let y := fun i => w i*x i
  have hv (i) : 1/9 ≤ v i ∧ v i ≤ 1 := by
    exact ⟨(le_div_iff₀ (xp i)).mpr (by unfold K; linarith [(hx i).2]),
      (div_le_one (xp i)).mpr (hx i).1⟩
  have hy (i) : 0 ≤ y i := mul_nonneg (hw i) (xp i).le
  obtain ⟨a,s,b,h,l,g⟩ := plain_plan hd hv hy
  let S := univ.filter fun i => a i = 1
  have convertDot (f : Fin d → ℝ) : dot f a = ∑ i ∈ S, f i := by
    unfold S dot
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by rcases b i with e|e <;> simp [e]
  have load : loadSum x S ≤ s := by
    apply le_of_mul_le_mul_left _ kp
    rw [convertDot] at l
    unfold loadSum
    rw [mul_sum]
    simpa only [v,K,← mul_div_assoc,mul_one] using l
  have target_eq : target v y = (∑ i, w i*x i) - K := by
    have a1 (i) : y i*(1-v i) = w i*x i - w i*K := by
      unfold v y
      have := xp i
      field_simp
    unfold target
    simp_rw [a1]
    rw [sum_sub_distrib,← sum_mul,hs,one_mul]
  rw [target_eq,convertDot] at g
  have mono : 1-(s-1)^2 ≤ 1-(max 1 (loadSum x S)-1)^2 :=
    sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _))
      (sub_le_sub_right (max_le h load) _) 2) _
  have t := g.trans (mul_le_mul_of_nonneg_left mono (sum_nonneg fun i _ => hy i))
  refine ⟨S,?_⟩
  change (∑ i, w i*x i) - (∑ i ∈ S, y i)*(1-(max 1 (loadSum x S)-1)^2) ≤ K
  linarith only [t]

theorem symmetric_card (hd : 4 ≤ d) (S : Finset (Fin d))
    (h : subsetLoss (fun _ => freq d) (uniform d) S ≤ candidate d) :
    S.card = index d ∨ S.card = index d + 1 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ap := (freq_lt hd).1
  have e : candidate d = branch d (freq d) (index d) / ((d:ℝ)*freq d) := candidate_eq hd
  simp only [subsetLoss,loadSum,uniform,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one,e] at h
  rcases le_total (S.card:ℝ) (freq d) with q|q
  · rw [max_eq_left ((div_le_one ap).mpr q)] at h
    have f := strict_few hd q
    field_simp at h
    exfalso
    linarith only [f,h]
  rw [max_eq_right ((one_le_div ap).mpr q)] at h
  by_contra! bad
  have f := strict_branch hd bad.1 bad.2
  field_simp at h
  unfold branch at f h
  linarith only [f,h]


lemma freq_interior (hd : 8 ≤ d) :
    candidate d < freq d ∧ freq d < 9 * candidate d := by
  have h : 4 ≤ d := by omega
  have ap := (freq_lt h).1
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ip : 0 < (index d:ℝ) := ap.trans (freq_lt h).2
  have iu : (index d:ℝ) ≤ d := by
    exact_mod_cast (show index d ≤ d by have := (index_range h).2; omega)
  constructor
  · have g : 3*(index d:ℝ) ≤ 4*freq d := (switch_spec (index_range h).1).2.2.1
    have t : (index d:ℝ) < 2 * freq d := by linarith
    change freq d - 2*(index d:ℝ)^2/d + (index d:ℝ)^3/(d*freq d) < _
    field_simp
    linarith only [mul_lt_mul_of_pos_left t (sq_pos_of_pos ip)]
  linarith [(candidate_bounds hd).1,(freq_lt h).2]

theorem stable_choice (hd : 8 ≤ d) {x w : ℕ → Fin d → ℝ}
    (hx : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (freq d)))
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (uniform d i)))
    (hs : ∀ n, ∑ i, w n i = 1) :
    ∀ᶠ n in atTop, ∃ S, subsetLoss (x n) (w n) S ≤ candidate d ∧
      1 < loadSum (x n) S ∧ (S.card = index d ∨ S.card = index d + 1) := by
  have h : 4 ≤ d := by omega
  have ap := (freq_lt h).1
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have good : ∀ᶠ n in atTop, ∀ i, (candidate d ≤ x n i ∧ x n i ≤ 9*candidate d) ∧
      0 ≤ w n i := by
    rw [Filter.eventually_all]
    intro i
    have up : 0 < uniform d i := by unfold uniform; positivity
    filter_upwards [(hx i).eventually (Ioo_mem_nhds (freq_interior hd).1 (freq_interior hd).2),
      (hw i).eventually (Ioi_mem_nhds up)] with n hy hz
    exact ⟨⟨hy.1.le,hy.2.le⟩,le_of_lt hz⟩
  have localize : ∀ᶠ n in atTop, ∀ S, subsetLoss (x n) (w n) S ≤ candidate d →
      1 < loadSum (x n) S ∧ (S.card = index d ∨ S.card = index d + 1) := by
    rw [Filter.eventually_all]
    intro S
    let a := fun _ : Fin d => freq d
    have loads : Tendsto (fun n => loadSum (x n) S) atTop (𝓝 (loadSum a S)) :=
      tendsto_finsetSum S fun i _ => tendsto_const_nhds.div (hx i) ap.ne'
    have sm (U : Finset (Fin d)) : Tendsto (fun n => ∑ i ∈ U, w n i*x n i)
        atTop (𝓝 (∑ i ∈ U, uniform d i*a i)) :=
      tendsto_finsetSum U fun i _ => (hw i).mul (hx i)
    have lim : Tendsto (fun n => subsetLoss (x n) (w n) S) atTop
        (𝓝 (subsetLoss a (uniform d) S)) :=
      (sm univ).sub ((sm S).mul (tendsto_const_nhds.sub
        ((((tendsto_const_nhds (x:=(1:ℝ))).max loads).sub tendsto_const_nhds).pow 2)))
    rcases le_or_gt (subsetLoss a (uniform d) S) (candidate d) with e|e
    · have c := symmetric_card h S e
      have r : (index d:ℝ) ≤ S.card := by
        exact_mod_cast (show index d ≤ S.card by omega)
      have l : 1 < loadSum a S := by
        simp only [loadSum,a,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
        exact (one_lt_div ap).mpr ((freq_lt h).2.trans_le r)
      filter_upwards [loads.eventually (Ioi_mem_nhds l)] with n hn _
      exact ⟨hn,c⟩
    filter_upwards [lim.eventually (Ioi_mem_nhds e)] with n hn he
    exact (not_lt_of_ge he hn).elim
  filter_upwards [good,localize] with n hg hl
  obtain ⟨S,b⟩ := subset_plan hd (fun i => (hg i).1) (fun i => (hg i).2) (hs n)
  exact ⟨S,b,hl S b⟩

end GroupedSelection
end
