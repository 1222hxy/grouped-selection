import StrongPlan
import UniquePeak
noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 1200000

def extreme (x w : Fin d → ℝ) :=
  ∀ t k, feasible t → candidate d ≤ generalLoss x w t k

lemma extreme_positive (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (worst : extreme x w) :
    0 < target (cost (candidate d) ∘ x) (fun i => gain (candidate d) (x i) (w i)) := by
  let K := candidate d
  have h : 27/128*(d:ℝ) ≤ K := (candidate_bounds hd).1
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have kp : 0 < K := by linarith
  have K1 : 1 < K := by linarith [(all_band hd).2.2.1,show K = candidate d from rfl]
  by_contra! he
  have hh (i : Fin d) : 0 ≤ gain K (x i) (w i)*(1-cost K (x i)) := by
    apply mul_nonneg _ (sub_nonneg.mpr (costs kp).2)
    unfold gain; split
    · exact mul_nonneg (hw i) (hx i)
    exact le_rfl
  have zero (i : Fin d) : gain K (x i) (w i)*(1-cost K (x i)) ≤ 0 :=
    (single_le_sum (s:=univ) (f:=fun j => gain K (x j) (w j)*(1-cost K (x j)))
      (fun j _ => hh j) (mem_univ i)).trans he
  let t := fun _ : Fin d => 1/(d:ℝ)
  have ft : feasible t := by
    refine ⟨fun _ => by unfold t; positivity,?_⟩
    simp [t,dp.ne']
  choose k hk using fun i => (g_min (hx i) (ft.1 i)).1
  have ub (i : Fin d) (hp : 0 < w i) : g (x i) (t i) ≤ K ∧ (g (x i) (t i) = K → x i = K) := by
    rcases lt_or_ge K (x i) with z|z
    · have xp := kp.trans z
      have rs : K/x i < 1/9 := by
        by_contra! e
        have q := zero i
        rw [gain,if_pos ⟨z,e⟩,cost,if_pos ⟨z,e⟩] at q
        exact not_le.mpr (mul_pos (mul_pos hp xp) (sub_pos.mpr ((div_lt_one xp).mpr z))) q
      have g1 := g_cap xp (show 0 < t i by unfold t; positivity)
      have gl : g (x i) (t i) < K := by
        have xx := (div_lt_iff₀ xp).mp rs
        unfold t at g1 ⊢
        apply lt_of_mul_lt_mul_right _ (show 0 ≤ x i*(1/(d:ℝ))^2 by positivity)
        apply lt_of_le_of_lt g1
        field_simp
        nlinarith only [mul_lt_mul_of_pos_left (show 9*K < x i by linarith) kp,
          mul_self_le_mul_self (show 0 ≤ (27:ℝ)/128*d by positivity) h, sq_pos_of_pos dp]
      exact ⟨gl.le,fun e => (gl.ne e).elim⟩
    have a : g (x i) (t i) ≤ x i := by
      apply (g_min (hx i) (ft.1 i)).2
      refine ⟨0,?_⟩
      rcases (hx i).eq_or_lt with e|e
      · rw [← e]; simp [scaledError]
      simp [scaledError,sq,e.ne']
    exact ⟨a.trans z,fun e => le_antisymm z (e ▸ a)⟩
  have bound (i : Fin d) : w i * g (x i) (t i) ≤ w i*K := by
    rcases (hw i).eq_or_lt with e|e
    · rw [← e]; simp
    exact mul_le_mul_of_nonneg_left (ub i e).1 e.le
  have eq : (∑ i, w i * g (x i) (t i)) = ∑ i, w i*K := by
    apply le_antisymm (sum_le_sum fun i _ => bound i)
    rw [← sum_mul,sw,one_mul]
    apply (worst t k ft).trans
    exact sum_le_sum fun i _ => by rw [hk i,mul_div_assoc]
  have eqi := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ => bound i)).mp eq
  have equal (i : Fin d) (hp : 0 < w i) : x i = K :=
    (ub i hp).2 (mul_left_cancel₀ hp.ne' (eqi i (mem_univ i)))
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! hh
    have q := sum_nonpos (s:=univ) (fun i _ => hh i)
    linarith
  let u := fun i => if i = j then 1/K else 0
  let b := fun i => if i = j then 1 else (0:ℕ)
  have fu : feasible u := by
    refine ⟨fun i => by unfold u; split <;> positivity,?_⟩
    simpa [u] using (div_le_one kp).mpr K1.le
  have est (i : Fin d) : w i*scaledError (x i) (u i) (b i) / x i ≤ w i*K := by
    rcases (hw i).eq_or_lt with e|e
    · simp [← e]
    rw [equal i e]
    by_cases h' : i = j
    · simp [scaledError,u,b,h',mul_nonneg hj.le kp.le]
    simp [scaledError,u,b,h',sq,← mul_assoc,kp.ne']
  apply not_lt_of_ge (worst u b fu)
  calc
    _ < ∑ i, w i*K := by
      refine sum_lt_sum (fun i _ => est i) ⟨j,mem_univ j,?_⟩
      simp [equal j hj,scaledError,u,b,mul_pos hj kp]
    _ = _ := by rw [← sum_mul,sw,one_mul]

theorem extreme_flat (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (worst : extreme x w) :
    ∃ b, spread (cost (candidate d) ∘ x) b ≤ 0 := by
  by_contra! diff
  let K := candidate d
  have hk : 0 < K := by
    unfold K; linarith [(all_band hd).2.2.1]
  let v := cost K ∘ x
  let y := fun i => gain K (x i) (w i)
  have hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1 := fun _ => costs hk
  have hy : ∀ i, 0 ≤ y i := by
    intro i; unfold y gain; split
    · exact mul_nonneg (hw i) (hx i)
    · exact le_rfl
  obtain ⟨a,s,ha,h1,hb,hg⟩ := strict_middle hd hv hy (extreme_positive hd hx hw hsum worst) diff
  choose t k ht ht' hL using fun i => choose_one hk (hx i) (hw i) (ha i) h1
  have ft : feasible t := by
    refine ⟨ht,?_⟩
    have sp : 0 < s := by linarith
    apply le_of_mul_le_mul_left _ (mul_pos hk sp)
    have h := sum_le_sum (s:=univ) (fun i _ => ht' i)
    rw [← mul_sum,sum_add_distrib,← sum_mul] at h
    change K*s*(∑ i, t i) ≤ (∑ i, reserve K (x i))*s + dot v a at h
    change dot v a ≤ remain K v*s at hb
    have hr : (∑ i, reserve K (x i)) + remain K v ≤ K := reserve_bound x
    linarith only [h,hb,mul_le_mul_of_nonneg_right hr sp.le]
  apply not_lt_of_ge (worst t k ft)
  · have h := sum_le_sum (s:=univ) (fun i _ => hL i)
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hsum,← sum_mul] at h
    change generalLoss x w t k ≤ 1*K + target v y - dot y a*(1-(s-1)^2) at h
    change generalLoss x w t k < K
    linarith only [h,hg]



theorem extreme_freq (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (worst : extreme x w) : ∀ i, x i = freq d := by
  let K := candidate d
  have h4 : 4 ≤ d := by omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have kl : 6/5 < K := by unfold K; linarith [(candidate_bounds hd).1]
  have kp : 0 < K := by linarith
  obtain ⟨b,hb⟩ := extreme_flat hd hx hw hs worst
  let v := cost K ∘ x
  have ev (i : Fin d) : v i = b := by
    have z : (v i-b)^2 ≤ 0 := (member_spread v b i).trans hb
    nlinarith
  have bn : b ≠ 1 := by
    intro e
    have h := extreme_positive hd hx hw hs worst
    change 0 < target v _ at h
    simp [target,ev,e] at h
  have good (i : Fin d) : K < x i ∧ K / x i = b := by
    have e : cost K (x i) = b := ev i
    unfold cost at e
    split at e
    · rename_i a; exact ⟨a.1,e⟩
    exact (bn e.symm).elim
  intro i
  have xp := kp.trans (good i).1
  have eq (l : Fin d) : x l = x i := by
    have a := (div_eq_div_iff (kp.trans (good l).1).ne' xp.ne').mp
      ((good l).2.trans (good i).2.symm)
    exact (mul_left_cancel₀ kp.ne' a).symm
  have bound (L : ℝ) (m : L ∈ losses (x i) w) : K ≤ L := by
    obtain ⟨t,k,f,rfl⟩ := m
    rw [div_eq_mul_inv,sum_mul]
    apply (worst t k f).trans
    exact le_of_eq (sum_congr rfl fun l _ => by rw [eq l,div_eq_mul_inv])
  have xu : x i < (d:ℝ) := by
    by_contra! h
    apply kp.not_ge
    apply bound
    refine ⟨fun _ => 1/x i,fun _ => 1, ⟨fun _ => by positivity, ?_⟩,?_⟩
    · rw [sum_const,card_fin,nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_le_one xp).mpr h
    simp [scaledError]
  by_contra ne
  obtain ⟨r,hr,hrd,hgain,hl⟩ := strict_find h4 (kl.trans (good i).1) xu ne
  obtain ⟨L,m,t⟩ := weighted_plan dp hr hrd (x i) xp hgain w hs
  have zz := (le_div_iff₀ (mul_pos dp xp)).mp ((bound L m).trans t)
  rw [← candidate_times h4] at hl
  unfold K at zz
  linarith only [hl,zz]


theorem extreme_unique (hd : 8 ≤ d) {x w : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (worst : extreme x w) : x = (fun _ => freq d) ∧ w = uniform d := by
  have ex := extreme_freq hd hx hw hs worst
  refine ⟨funext ex,?_⟩
  have h4 : 4 ≤ d := by omega
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  let a := freq d
  let r := index d
  have ap : 0 < a := (freq_lt h4).1
  have rp : 0 < (r:ℝ) := ap.trans (freq_lt h4).2
  have each (i : Fin d) : 1/(d:ℝ) ≤ w i := by
    by_contra! low
    let c := (1-w i)/((d:ℝ)-1)
    have dm : 0 < (d:ℝ)-1 := by linarith
    have hc : 1/(d:ℝ) < c := by
      unfold c
      field_simp
      linarith only [(lt_div_iff₀ dp).mp low]
    have card : (univ.erase i).card = d-1 := by simp
    obtain ⟨s,hsr,hsw⟩ := heavy w c r (univ.erase i)
      (by rw [card]; unfold r; have := (index_range h4).2; omega)
      (by rw [card,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,
              sum_erase_eq_sub (mem_univ i),hs]; unfold c; field_simp; exact le_rfl)
    have mass := (mul_lt_mul_of_pos_left hc rp).trans_le hsw
    let t := fun l => if l ∈ s then 1/(r:ℝ) else 0
    let k := fun l => if l ∈ s then (1:ℕ) else 0
    have ht : feasible t := by
      constructor
      · intro l; unfold t; split <;> positivity
      · simp [t, sum_ite_mem, hsr, nsmul_eq_mul, rp.ne']
    have point (l : Fin d) : w l * scaledError (x l) (t l) (k l) / x l =
        (w l*a^2 - (if l ∈ s then w l else 0)*(a^2-((r:ℝ)-a)^2)) * a⁻¹ := by
      rw [ex l,div_eq_mul_inv]
      change w l * scaledError a _ _ * a⁻¹ = _
      by_cases h : l ∈ s
      · simp [scaledError,t,k,h]; ring_nf; simp
      simp [scaledError,t,k,h]
    have g : 3*(r:ℝ) ≤ 4*a := (switch_spec (index_range h4).1).2.2.1
    have pos : 0 < a^2-((r:ℝ)-a)^2 := by
      nlinarith only [mul_pos rp (show 0 < 2*a-r by linarith)]
    have b := worst t k ht
    unfold generalLoss at b
    simp_rw [point] at b
    rw [← sum_mul,sum_sub_distrib,← sum_mul,← sum_mul,hs,sum_ite_mem,univ_inter,
        ← div_eq_mul_inv] at b
    have ub : candidate d < (1*a^2-r*(1/(d:ℝ))*(a^2-((r:ℝ)-a)^2))/a :=
      b.trans_lt (div_lt_div_of_pos_right (sub_lt_sub_left (mul_lt_mul_of_pos_right mass pos) _) ap)
    have e : candidate d = branch d a r / ((d:ℝ)*a) := candidate_eq h4
    rw [e] at ub
    unfold branch at ub
    field_simp at ub
    linarith
  have ee : ∑ _i : Fin d, 1/(d:ℝ) = ∑ i, w i := by simp [hs,dp.ne']
  exact funext fun i => ((sum_eq_sum_iff_of_le (s:=univ)
    (fun j _ => each j)).mp ee i (mem_univ i)).symm

end GroupedSelection
end
