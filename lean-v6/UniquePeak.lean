import Witness
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1000000

theorem strict_step {d k : ℕ} (hk : 2 ≤ k) :
    (k < index d → peak d k < peak d (k+1)) ∧
    (index d ≤ k → peak d (k+1) < peak d k) := by
  let r : ℝ := (k:ℝ)+1
  let x := switch k
  let y := switch (k+1)
  have hr : 3 ≤ r := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold r; linarith
  obtain ⟨hx,_,_,sx⟩ := switch_spec hk
  obtain ⟨hy,_,_,sy⟩ := switch_spec (show 2 ≤ k+1 by omega)
  have h1 : (4*r-2)*x = 3*r^2-3*r+1 := by
    unfold r x; linarith only [sx]
  have h2 : (4*r+2)*y = 3*r^2+3*r+1 := by
    push_cast at sy
    exact sy
  have hc : 0 < (4*r-2)*(4*r+2) := mul_pos (by linarith) (by linarith)
  have hxy : 0 < y-x := by
    apply pos_of_mul_pos_left _ hc.le
    have key : (y-x)*((4*r-2)*(4*r+2)) = 12*r^2-4 := by
      linarith only [congrArg (fun a : ℝ => a*(4*r+2)) h1,
        congrArg (fun a : ℝ => a*(4*r-2)) h2]
    rw [key]; nlinarith
  let P := 9*r^4-3*r^2+1
  let E := 4*r*(3*r^2-4)
  have hp : 0 < E := mul_pos (by linarith) (by nlinarith)
  have hpe : E < P := by
    unfold E P
    have hs := sub_nonneg.mpr hr
    linarith only [pow_nonneg hs 4, pow_nonneg hs 3, sq_nonneg (r-3), hs]
  have hp0 : 0 ≤ P := hp.le.trans hpe.le
  have identity : 9*((4*r-2)*(4*r+2))*((d:ℝ)*x*y-r^3) =
      (9*(d:ℝ)-16*r)*P-E := by
    have hh := congrArg₂ (fun a b : ℝ => 9*d*a*b) h1 h2
    unfold P E
    linarith only [hh]
  have tie : branch d x k = branch d x r := by
    have hh := branch_gap (d:ℝ) hk r
    unfold r at *
    unfold x
    linarith only [hh]
  have delta : peak d (k+1) - peak d k =
      (y-x)*((d:ℝ)*x*y-r^3)/(x*y) := by
    change branch d y ((k+1:ℕ):ℝ)/y - branch d x k/x = _
    rw [Nat.cast_add,Nat.cast_one,tie]
    change branch d y r/y - branch d x r/x = _
    change 0 < x at hx
    change 0 < y at hy
    unfold branch
    field_simp
    ring
  have hdxy : 0 < x*y := mul_pos hx hy
  have hfactor : 0 < 9*((4*r-2)*(4*r+2)) := by positivity
  constructor
  · intro h
    have hh : 16*(k+1)+1 ≤ 9*d := by unfold index at h; omega
    have hh' : 16*r+1 ≤ 9*(d:ℝ) := by unfold r; exact_mod_cast hh
    have hdiff : 0 < (d:ℝ)*x*y-r^3 := by
      apply pos_of_mul_pos_right _ hfactor.le
      rw [identity]
      nlinarith only [hpe, mul_nonneg (sub_nonneg.mpr hh') hp0]
    apply sub_pos.mp
    rw [delta]
    exact div_pos (mul_pos hxy hdiff) hdxy
  · intro h
    have hh : 9*d ≤ 16*(k+1) := by unfold index at h; omega
    have hh' : 9*(d:ℝ) ≤ 16*r := by unfold r; exact_mod_cast hh
    have hdiff : (d:ℝ)*x*y-r^3 < 0 := by
      apply neg_of_mul_neg_right _ hfactor.le
      rw [identity]
      linarith only [hp,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') hp0]
    apply sub_neg.mp
    rw [delta]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hxy hdiff) hdxy

theorem strict_interp {d r u v x b : ℝ} (hd : 0 < d) (hux : u < x) (hxv : x < v)
    (hu : branch d u r ≤ u*b) (hv : branch d v r ≤ v*b) :
    branch d x r < x*b := by
  have hvu : 0 < v-u := by linarith
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ hvu.le
  have f := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hxv.le)
  have g := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hux.le)
  have l := mul_pos (mul_pos hd (sub_pos.mpr hux)) (mul_pos (sub_pos.mpr hxv) hvu)
  unfold branch at *
  linarith only [f,g,l]

theorem strict_find {d : ℕ} (hd : 4 ≤ d) {x : ℝ} (hx : 6/5 < x) (hxd : x < (d:ℝ)) (ne : x ≠ freq d) :
    ∃ r : ℕ, 0 < r ∧ r ≤ d ∧ (r:ℝ) ≤ 2*x ∧ branch d x r < x * peak d (index d) := by
  classical
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  let p := fun r : ℕ => 2 ≤ r ∧ (x ≤ switch r ∨ r = d)
  have pd : p d := ⟨by omega, Or.inr rfl⟩
  have ex : ∃ r, p r := ⟨d,pd⟩
  let r := Nat.find ex
  have hr : p r := Nat.find_spec ex
  have hrd : r ≤ d := Nat.find_min' ex pd
  obtain ⟨hr2,hend⟩ := hr
  let u := if r = 2 then (6:ℝ)/5 else switch (r-1)
  have left : u < x ∧ (r:ℝ) ≤ 2*u ∧ branch d u r ≤ u*peak d (index d) := by
    by_cases h : r = 2
    · unfold u
      rw [if_pos h,h]
      refine ⟨hx,by norm_num,?_⟩
      have hb := peak_two_bound hd
      norm_num [branch]
      linarith
    · have hk : 2 ≤ r-1 := by omega
      have hn : ¬ p (r-1) := Nat.find_min ex (show r-1 < r by omega)
      have hu : u = switch (r-1) := if_neg h
      rw [hu]
      have he : ((r-1:ℕ):ℝ) + 1 = r := by
        exact_mod_cast (show r-1+1=r by omega)
      have hl : (2:ℝ) ≤ ((r-1:ℕ):ℝ) := by exact_mod_cast hk
      have tie := branch_gap (d:ℝ) hk (r:ℝ)
      have ht : (r:ℝ)-((r-1:ℕ):ℝ)-1 = 0 := by linarith
      rw [ht, mul_zero, zero_mul] at tie
      rw [sub_eq_zero.mp tie]
      exact ⟨lt_of_not_ge (fun h' => hn ⟨hk,Or.inl h'⟩),
        by linarith only [he,hl,(switch_spec hk).2.2.1],endpoint hd hk⟩
  refine ⟨r,by omega,hrd,by linarith [left.1,left.2.1],?_⟩
  rcases hend with hh | hh
  · rcases hh.eq_or_lt with e|e
    · rw [e,mul_comm (switch r)]
      apply (div_lt_iff₀ (switch_spec hr2).1).mp
      have a : r ≠ index d := by intro t; apply ne; rw [e,t]; rfl
      rcases lt_or_gt_of_ne a with h|h
      · exact ((strict_step hr2).1 h).trans_le (peak_max hd _ (by omega))
      have hh1 : 2 ≤ r-1 := by have := (index_range hd).1; omega
      have l := ((strict_step (d:=d) hh1).2 (by omega)).trans_le (peak_max hd _ hh1)
      rwa [Nat.sub_add_cancel (by omega)] at l
    exact strict_interp (by linarith) left.1 e left.2.2 (endpoint hd hr2)
  · apply strict_interp (by linarith) left.1 hxd left.2.2
    rw [hh]
    have hb : 0 ≤ peak d (index d) := by linarith [peak_two_bound hd]
    simpa [branch] using (mul_nonneg (show (0:ℝ) ≤ d by positivity) hb)

end GroupedSelection
end
