import ScalarUpper
import BinaryRows
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1400000

def scalarBounds (n : ℕ) (κ : ℝ) : Set ℝ :=
  {b | ∃ m : ℕ, ∃ R : Rows m κ, ∀ v, R.attain n v → b ≤ v^2}

def scalarValue (n : ℕ) (κ : ℝ) := sSup (scalarBounds n κ)

lemma rational_above {p : ℝ} (hp : 0 < p) (pu : p < 1) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 p) ∧
      ∀ i, p ≤ v i ∧ v i < 1 ∧ ∃ q : ℚ, (q:ℝ) = v i := by
  have h (i : ℕ) : p < min 1 (p+p/(i+1:ℝ)) :=
    lt_min pu (lt_add_of_pos_right _ (by positivity))
  choose q hq qu using fun i => exists_rat_btwn (h i)
  let v := fun i => (q i:ℝ)
  have hn : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have a := (tendsto_const_nhds (x:=p)).add (hn.const_div_atTop p)
  rw [add_zero] at a
  exact ⟨v,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun i => (hq i).le) (fun i => ((lt_min_iff.mp (qu i)).2).le),
    fun i => ⟨(hq i).le,(lt_min_iff.mp (qu i)).1,q i,rfl⟩⟩

lemma risk_cont {s p : ℝ} (hs : 0 < s) (su : s ≤ 1) (hp : 0 < p) (pu : p < 1)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 p)) (u : ℝ) :
    Tendsto (fun i => pairRisk s (v i) u) atTop (𝓝 (pairRisk s p u)) := by
  have l : Tendsto (fun i => heavyFrac s (v i)) atTop (𝓝 (heavyFrac s p)) :=
    hv.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hv)) (mr_pos hs su hp.le).ne'
  obtain ⟨a,b⟩ := mr_gap hs su hp pu
  exact ((tendsto_const_nhds.sub l).pow 2).div
    (l.mul (tendsto_const_nhds.sub l)) (mul_pos a (sub_pos.mpr b)).ne'

lemma first_midpoint {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 < a) (au : a ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p < 1/(n:ℝ) ∧ massRatio a p = Ufun ((n:ℝ)-1) a ∧
      ∀ k : ℕ, 1/(1+2*((n:ℝ)-1)*a) ≤ pairRisk a p ((k:ℝ)/n) := by
  let t := (n:ℝ)-1
  let p := a/(1+(2*t+1)*a)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have tp : 0 ≤ t := by unfold t; linarith
  have pp : 0 < p := by unfold p; positivity
  have pu : p < 1 := (div_lt_one (by positivity : 0 < 1+(2*t+1)*a)).mpr (by nlinarith)
  have mp : massRatio a p = Ufun t a := by
    unfold massRatio Ufun p
    field_simp
    ring
  have q : heavyFrac a p = 1/(2*(1+t*a)) := by
    rw [heavyFrac,mp,Ufun]
    unfold p
    field_simp
  have f : heavyFrac a (1/(n:ℝ)) = 2*heavyFrac a p := by
    rw [q,slot_heavyFrac np,slot]
    rw [show n*a+1*(1-a) = 1+t*a by unfold t; ring]
    field_simp
  have sp : p < 1/(n:ℝ) := by
    unfold p
    rw [div_lt_div_iff₀ (by positivity) np]
    unfold t
    nlinarith
  refine ⟨p,pp,pu,sp,mp,fun k => ?_⟩
  obtain ⟨qp,qu⟩ := mr_gap ha au pp pu
  have gap : (heavyFrac a p)^2 ≤ (heavyFrac a (k/n)-heavyFrac a p)^2 := by
    rcases Nat.eq_zero_or_pos k with h|h
    · rw [h,Nat.cast_zero,zero_div,show heavyFrac a 0 = 0 by simp [heavyFrac],zero_sub,neg_sq]
    have b := heavyFrac_mono ha au (one_div_pos.mpr np).le
      (div_le_div_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast h) np.le)
    rw [f] at b
    exact pow_le_pow_left₀ qp.le (by linarith) 2
  apply le_trans _ (div_le_div_of_nonneg_right gap (mul_pos qp (sub_pos.mpr qu)).le)
  change 1/(1+2*t*a) ≤ _
  have z : 0 < 1-heavyFrac a p := sub_pos.mpr qu
  field_simp
  have e' := (eq_div_iff (by positivity : 2*(1+t*a) ≠ 0)).mp q
  linarith only [e']

theorem scalar_sandwich {n : ℕ} {κ : ℝ} (hn : 0 < n) (hk : 1 ≤ κ)
    {S : Set ℝ} (up : S ⊆ scalarBounds n κ)
    (low_mem : ∀ {m : ℕ} (R : Rows m κ), (∀ i, 0 < R.h i) → (∑ i, R.h i*R.z i^2) = m →
      ∀ b, (∀ v, R.attain n v → b ≤ v^2) → b ∈ S) :
    sSup S =
      2*κ/(2*n-1+Real.sqrt ((2*(n:ℝ)-1)^2+4*κ*(κ-1))) := by
  have upper : scalarFormula n κ ∈ upperBounds S := by
    intro b hb
    obtain ⟨m,R,h⟩ := up hb
    obtain ⟨v,l,u⟩ := scalar_upper hn hk R
    exact (h v l).trans u
  obtain ⟨a,ha,au,eq,formula⟩ := scalar_param hn hk
  obtain ⟨p,hp,pu,sp,em,low⟩ := first_midpoint hn ha au
  obtain ⟨v',hv',hq'⟩ := rational_above hp pu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv'.eventually (Iio_mem_nhds sp))
  let v := fun i => v' (i+N)
  have hv : Tendsto v atTop (𝓝 p) := hv'.comp
    (show Tendsto (fun i => i+N) atTop atTop from tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id)
  have hq := fun i => hq' (i+N)
  let b := fun i => min (pairRisk a (v i) 0) (pairRisk a (v i) (1/(n:ℝ)))
  have mem (i) : b i ∈ S := by
    obtain ⟨l,u,r⟩ := hq i
    have pos := hp.trans_le l
    have cap : 1 ≤ κ*massRatio a (v i) := by
      have e : massRatio a p ≤ massRatio a (v i) := by unfold massRatio; nlinarith
      rw [em] at e
      exact eq.symm.trans_le (mul_le_mul_of_nonneg_left e (by linarith))
    obtain ⟨m,hm,S,hS⟩ := rational_size pos u r
    obtain ⟨R,posR,enR,fit⟩ := binary_rows ha au pos u cap hm S hS
    apply low_mem R posR enR
    rintro _ ⟨c,sm,_,rfl⟩
    obtain ⟨k,_,e⟩ := fit c (by omega)
    rw [e,sm]
    rcases Nat.eq_zero_or_pos k with z|z
    · rw [z,Nat.cast_zero,zero_div]; exact min_le_left _ _
    apply (min_le_right _ _).trans
    obtain ⟨qp,qu⟩ := mr_gap ha au pos u
    have np : (0:ℝ) < n := by exact_mod_cast hn
    have mono := heavyFrac_mono ha au (one_div_pos.mpr np).le
      (div_le_div_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast z) np.le)
    have h : v i ≤ 1/(n:ℝ) := le_of_lt (hN (i+N) (by omega))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀
        (sub_nonneg.mpr (heavyFrac_mono ha au pos.le h)) (sub_le_sub_right mono _) 2)
        (mul_pos qp (sub_pos.mpr qu)).le
  have ub := csSup_le (show S.Nonempty from ⟨_,mem 0⟩) upper
  apply le_antisymm ub
  have lim := (risk_cont ha au hp pu hv 0).min (risk_cont ha au hp pu hv (1/(n:ℝ)))
  apply le_trans _ (le_of_tendsto_of_tendsto' lim tendsto_const_nhds
    (fun i => le_csSup ⟨_,upper⟩ (mem i)))
  change scalarFormula n κ ≤ _
  rw [formula]
  exact le_min (by simpa using low 0) (by simpa using low 1)

theorem scalar_exact {n : ℕ} {κ : ℝ} (hn : 0 < n) (hk : 1 ≤ κ) :
    scalarValue n κ =
      2*κ/(2*n-1+Real.sqrt ((2*(n:ℝ)-1)^2+4*κ*(κ-1))) :=
  scalar_sandwich hn hk (Set.Subset.refl _) (fun R _ _ _ h => ⟨_,R,h⟩)

end GroupedSelection
end
