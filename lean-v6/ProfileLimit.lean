import Modes
noncomputable section
namespace GroupedSelection
open Filter Topology Finset
set_option maxHeartbeats 1200000

lemma nonneg_charge {x t : ℝ} (xp : 0 ≤ x) (tp : 0 < t) (k : Mode) :
    0 ≤ charge x t k := by cases k <;> simp only [charge] <;> positivity

lemma penalty_limit {δ t y : ℕ → ℝ} {T Y : ℝ} (tp : 0 < T) (yp : 0 ≤ Y)
    (dl : Tendsto δ atTop (𝓝 0)) (tl : Tendsto t atTop (𝓝 T))
    (yl : Tendsto y atTop (𝓝 (T^2*Y))) :
    Tendsto (fun n => penalty (δ n) (t n) (Real.sqrt (y n))) atTop (𝓝 Y) := by
  have a := yl.sqrt.add ((tendsto_const_nhds (x:=(6:ℝ))).mul dl)
  have b := tl.sub ((tendsto_const_nhds (x:=(4:ℝ))).mul (dl.pow 2))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] at a b
  have l := (a.div b tp.ne').pow 2
  rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel_left₀ _ (by positivity)] at l
  exact l

def cappedPick {m : ℕ} {κ : ℝ} (r : Rule) (R : Rows m κ) (n : ℕ) (v : ℝ) :=
  rowPick r R (min n m) v

lemma offer_capped {N m n : ℕ} {κ δ E : ℝ} {R : Rows m κ} (D : Stats R N δ)
    (r : Rule) (ts : 4*δ < (n:ℝ)/N) (tu : (n:ℝ)/N ≤ 1)
    (l : n ≤ m → Offers D ((n:ℝ)/N) E) :
    ∃ v, cappedPick r R n v ∧ (N:ℝ)/κ*v^2 ≤ penalty δ ((n:ℝ)/N) (Real.sqrt E) := by
  unfold cappedPick
  rcases le_total n m with h|h
  · rw [min_eq_left h]
    exact (l h).use r ts tu h
  rw [min_eq_right h]
  exact ⟨0,pick_all R r,by simp [penalty,sq_nonneg]⟩

lemma scalar_profile_limit {m N n : ℕ → ℕ} {κ δ : ℕ → ℝ} {η x t : ℝ}
    {R : ∀ j, Rows (m j) (κ j)} {D : ∀ j, Stats (R j) (N j) (δ j)}
    (P : ∀ j, Profile (D j) η) (r : Rule) (ep : 0 < η)
    (dl : Tendsto δ atTop (𝓝 0))
    (tp : 0 < t) (tl : Tendsto (fun j => (n j:ℝ)/N j) atTop (𝓝 t))
    (tu : ∀ᶠ j in atTop, (n j:ℝ)/N j ≤ 1)
    (xp : 0 ≤ x)
    (xl : Tendsto (fun j => (P j).x) atTop (𝓝 x) ∨
      Tendsto (fun j => (P j).x) atTop atTop)
    (k : Mode) (ok : k = .one → 0 < x) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 ((1+η)*charge x t k)) ∧
      ∀ᶠ j in atTop, ∃ v, cappedPick r (R j) (n j) v ∧ (N j:ℝ)/κ j*v^2 ≤ f j := by
  let T := fun j => (n j:ℝ)/N j
  have ts : ∀ᶠ j in atTop, 4*δ j < T j := by
    have l := (tendsto_const_nhds (x:=(4:ℝ))).mul dl
    rw [mul_zero] at l
    exact l.eventually_lt tl tp
  have yp := mul_nonneg (by positivity : 0 ≤ 1+η) (nonneg_charge xp tp k)
  have tc (j) (h : n j ≤ m j) : T j ≤ (m j:ℝ)/N j :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) (D j).np.le
  rcases xl with l|l
  · have a := charge_limit l tl (k:=k) (fun _ => tp) ok
    let E := fun j => (1+η)*T j^2*charge (P j).x (T j) k
    have e : Tendsto E atTop (𝓝 (t^2*((1+η)*charge x t k))) := by
      rw [mul_left_comm,← mul_assoc]
      exact ((tendsto_const_nhds.mul (tl.pow 2)).mul a)
    refine ⟨_,penalty_limit tp yp dl tl e,?_⟩
    have act : ∀ᶠ j in atTop, k = .one → 0 < (P j).x := by
      by_cases h : k = .one
      · exact (l.eventually (Ioi_mem_nhds (ok h))).mono fun _ b _ => b
      exact Eventually.of_forall fun _ b => (h b).elim
    filter_upwards [ts,tu,act,tl.eventually (Ioi_mem_nhds tp)] with j b u a p
    exact offer_capped (D j) r b u fun h => (P j).offer _ p (tc j h) k a
  have et := (tendsto_const_nhds (x:=η)).mul tl
  have big := (l.atTop_mul_pos (mul_pos ep tp) et).eventually (eventually_gt_atTop (2+η))
  let E := fun j => 2/(η*(P j).x)
  have e : Tendsto E atTop (𝓝 (t^2*0)) := by
    rw [mul_zero]
    apply ((l.atTop_mul_const ep).const_div_atTop 2).congr
    intro j; simp [E,mul_comm]
  have z := (penalty_limit tp le_rfl dl tl e).add
    (tendsto_const_nhds (x:=(1+η)*charge x t k))
  rw [zero_add] at z
  refine ⟨_,z,?_⟩
  filter_upwards [ts,tu,big,tl.eventually (Ioi_mem_nhds tp)] with j b u a p
  obtain ⟨v,av,l⟩ := offer_capped (D j) r b u (E:=E j) fun h =>
    (P j).escape _ p (tc j h) (by rw [mul_comm (η*_)]; exact a)
  exact ⟨v,av,l.trans (le_add_of_nonneg_right yp)⟩

end GroupedSelection
end
