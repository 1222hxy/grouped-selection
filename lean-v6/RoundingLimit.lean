import Localization

noncomputable section
namespace GroupedSelection
open Finset Filter Topology
set_option maxHeartbeats 1500000
variable {d : ℕ}

/-- The two scalar corrections in the exact finite-grid identity.
Here H = N - δ, y = H p, L = ∑ 1/y, and R = y L. -/
def drift (N δ y p : ℝ) := (δ+y)/(1-p) * (N/(N-δ))
def marginal (w y R p u v : ℝ) := w * (u+R-2*y)*R*v/y/(1-p)

/-- Active row. Factor the difference of two squares rather than invoking
a Taylor expansion. The signed error is H/R - m. -/
lemma active_estimate {N δ p w m y L : ℝ}
    (hn : 0 < N) (hh : 0 < N-δ) (hp : 0 ≤ p) (hu : p < 1)
    (hw : 0 ≤ w) (hm : 0 < m) (hy : 0 < y) (ey : (N-δ)*p = y) (hl : 0 < L) :
    N * (w * (g (N*p) (m/N)/(1-p))) ≤
      (N+drift N δ y p) * (w*y*(L-1)^2) +
      marginal w y (y*L) p ((N-δ)/m) (N/m) * (N/(N-δ)) * ((N-δ)/(y*L)-m) := by
  rw [scale_grid hn hh hp hm.le,ey]
  have q := (g_min hy.le (div_pos hm hh).le).2 ⟨1,rfl⟩
  have dp : 0 < 1-p := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (div_pos hn hh).le)
      dp.le) hw) hn.le)
  have eq : N+drift N δ y p = N*(N/(N-δ))/(1-p) := by
    unfold drift
    rw [← ey]
    field_simp
    ring
  rw [eq,scaledError,Nat.cast_one,one_div,inv_div]
  apply le_of_eq
  unfold marginal
  field_simp
  ring

lemma passive_estimate {N δ p w m y : ℝ}
    (hn : 0 < N) (hh : 0 < N-δ) (hp : 0 ≤ p) (hu : p < 1)
    (hw : 0 ≤ w) (hm : 0 < m) (ey : (N-δ)*p = y) :
    N * (w * (g (N*p) (m/N)/(1-p))) ≤ (N+drift N δ y p) * (w*y) := by
  have dp : 0 < 1-p := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (zero_test (mul_nonneg hn.le hp) (div_pos hm hn).le)
      dp.le) hw) hn.le)
  rw [← ey]
  unfold drift
  apply le_of_eq
  field_simp
  ring

lemma small_times_bounded {a b : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, |b n| ≤ L) :
    Tendsto (fun n => a n * b n) atTop (𝓝 0) := by
  have h := ha.abs.mul (tendsto_const_nhds (x:=L))
  rw [abs_zero,zero_mul] at h
  have l := h.neg
  rw [neg_zero] at l
  have v := hb.mono fun n e => abs_le.mp (show |a n*b n| ≤ |a n| *L by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left e (abs_nonneg _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l h
    (v.mono fun _ e => e.1) (v.mono fun _ e => e.2)

def baseTerm (y w : Fin d → ℝ) (s : Finset (Fin d)) (i : Fin d) :=
  if i ∈ s then w i*y i*(loadSum y s-1)^2 else w i*y i

def rowOffset (H : ℝ) (y : Fin d → ℝ) (s : Finset (Fin d)) (m : Fin d → ℕ) (i : Fin d) :=
  if i ∈ s then H/(y i * loadSum y s)-(m i:ℝ) else 0

lemma base_sum {y w : Fin d → ℝ} {s : Finset (Fin d)} (h : 1 < loadSum y s) :
    ∑ i, baseTerm y w s i = subsetLoss y w s := by
  unfold subsetLoss
  rw [max_eq_right h.le,sum_mul]
  have eq (f : Fin d → ℝ) : (∑ i ∈ s, f i) = ∑ i, if i ∈ s then f i else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [eq (fun i => w i*y i*(1-(loadSum y s-1)^2)),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold baseTerm
  split <;> ring

lemma share_sum {y : Fin d → ℝ} {s : Finset (Fin d)} (hl : 0 < loadSum y s) (B : ℝ) :
    ∑ i ∈ s, B/(y i * loadSum y s) = B := by
  calc
    _ = ∑ i ∈ s, B * (1/y i) / loadSum y s :=
      sum_congr rfl fun i _ => by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ = _ := by
      simp only [div_eq_mul_inv]; rw [← sum_mul,← mul_sum]; simp only [← div_eq_mul_inv]
      exact mul_div_cancel_right₀ _ hl.ne'

lemma offset_sum {N : ℕ} {s : Finset (Fin d)} {y : Fin d → ℝ} {m : Fin d → ℕ}
    (hl : 0 < loadSum y s) (hs : ∑ i, m i = N) (ho : ∀ i ∉ s, m i = 1) (δ : ℝ) :
    ∑ i, rowOffset ((N:ℝ)-δ) y s m i = (d:ℝ)-s.card-δ := by
  have e := split_sum s (fun i => (m i:ℝ)) 1 (fun i h => by simp [ho i h])
  rw [← Nat.cast_sum,hs] at e
  unfold rowOffset
  rw [sum_ite_mem,univ_inter,sum_sub_distrib,share_sum hl]
  linarith

lemma round_local {N : ℕ → ℕ} {y : ℕ → Fin d → ℝ} {s : Finset (Fin d)}
    {a δ : ℝ} (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (ha : 0 < a) (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 a))
    (hr : 0 < (s.card:ℝ))
    (hl : Tendsto (fun n => loadSum (y n) s) atTop (𝓝 ((s.card:ℝ)/a))) :
    ∃ m : ℕ → Fin d → ℕ, (∀ᶠ n in atTop,
      (∑ i, m n i) = N n ∧ (∀ i, 0 < m n i) ∧ (∀ i ∉ s, m n i = 1) ∧
      ∀ i, |rowOffset ((N n:ℝ)-δ) (y n) s (m n) i| ≤ 1 + |(d:ℝ)-s.card-δ| *2/s.card) ∧
      ∀ i ∈ s, Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (1/(s.card:ℝ))) := by
  let B := fun n => (N n:ℝ) - ((d:ℝ)-s.card)
  let R := fun n i => y n i * loadSum (y n) s
  have rl (i) : Tendsto (fun n => R n i) atTop (𝓝 (s.card:ℝ)) := by
    simpa only [mul_div_cancel₀ _ ha.ne'] using (hy i).mul hl
  have ok : ∀ᶠ n in atTop, ∀ i, (s.card:ℝ)/2 < R n i ∧ R n i < 2*s.card :=
    eventually_all.mpr fun i => (rl i).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have ex : ∀ᶠ n in atTop, ∃ m : Fin d → ℕ, (∑ i, m i) = N n ∧
      (∀ i, 0 < m i) ∧ (∀ i ∉ s, m i = 1) ∧
      (∀ i ∈ s, |(m i:ℝ)-B n/R n i| ≤ 1) := by
    filter_upwards [ok,hl.eventually (Ioi_mem_nhds (div_pos hr ha)),
      hn.eventually (eventually_gt_atTop ((d:ℝ)+s.card))] with n b l u
    exact round_active s (fun i => B n / R n i) (fun i _ =>
      (one_le_div (by linarith [(b i).1] : 0 < R n i)).mpr (by unfold B; linarith [(b i).2]))
      (share_sum (show 0 < loadSum (y n) s from l) (B n))
  obtain ⟨m,hm⟩ := choose_late ex
  refine ⟨m,?_,?_⟩
  · filter_upwards [hm,ok] with n e b
    refine ⟨e.1,e.2.1,e.2.2.1,fun i => ?_⟩
    unfold rowOffset
    split
    · next hi =>
      have rp : 0 < R n i := by linarith [(b i).1]
      have eq : ((N n:ℝ)-δ)/R n i-m n i =
          -((m n i:ℝ)-B n/R n i) + ((d:ℝ)-s.card-δ)/R n i := by
        unfold B; ring
      change |((N n:ℝ)-δ)/R n i-m n i| ≤ _
      rw [eq]
      apply (abs_add_le _ _).trans
      rw [abs_neg,abs_div,abs_of_pos rp]
      apply add_le_add (e.2.2.2 i hi)
      rw [div_le_div_iff₀ rp hr]
      linarith only [mul_le_mul_of_nonneg_left (b i).1.le (abs_nonneg ((d:ℝ)-s.card-δ))]
    rw [abs_zero]
    positivity
  intro i hi
  have z := bounded_over_large (f:=fun n => (m n i:ℝ)-B n/R n i) (L:=1)
    (hm.mono fun _ e => e.2.2.2 i hi) hn
  have bl := (tendsto_const_nhds (x:=(1:ℝ))).sub (hn.const_div_atTop ((d:ℝ)-s.card))
  rw [sub_zero] at bl
  have lim := z.add (bl.div (rl i) hr.ne')
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0),ok] with n h b
  have rp : 0 < R n i := by linarith [(b i).1]
  change ((m n i:ℝ)-B n/R n i)/N n + (1-((d:ℝ)-s.card)/N n)/R n i = _
  unfold B
  field_simp
  ring



/-- The discrepancy between the discrete sum and its continuous upper
bound, after subtracting the common first-order price of each rowOffset. -/
def residual (N δ a μ : ℝ) (p y w : Fin d → ℝ) (s : Finset (Fin d))
    (m : Fin d → ℕ) (i : Fin d) :=
  (drift N δ (y i) (p i) - (a+δ)) * baseTerm y w s i +
  (marginal (w i) (y i) (y i*loadSum y s) (p i) ((N-δ)/m i) (N/m i) * (N/(N-δ)) - μ) *
    rowOffset (N-δ) y s m i

lemma residual_limit {N : ℕ → ℕ} {p y w : ℕ → Fin d → ℝ} {s : Finset (Fin d)}
    {a δ D : ℝ} {m : ℕ → Fin d → ℕ} (hd : (0:ℝ) < d)
    (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (ha : 0 < a) (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 a))
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 0))
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (uniform d i)))
    (hr : 0 < (s.card:ℝ))
    (hl : Tendsto (fun n => loadSum (y n) s) atTop (𝓝 ((s.card:ℝ)/a)))
    (hm : ∀ i ∈ s, Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (1/(s.card:ℝ))))
    (hb : ∀ᶠ n in atTop, ∀ i, |rowOffset ((N n:ℝ)-δ) (y n) s (m n) i| ≤ D) :
    Tendsto (fun n => ∑ i, residual (N n) δ a (slope a s.card / (d*a))
      (p n) (y n) (w n) s (m n) i) atTop (𝓝 0) := by
  have point (i) : Tendsto (fun n => residual (N n) δ a (slope a s.card / (d*a))
      (p n) (y n) (w n) s (m n) i) atTop (𝓝 0) := by
    have den := (tendsto_const_nhds (x:=(1:ℝ))).sub (hp i)
    rw [sub_zero] at den
    have rat : Tendsto (fun n => (N n:ℝ)/(N n-δ)) atTop (𝓝 1) := by
      have h : Tendsto N atTop atTop := by
        apply tendsto_atTop.2
        intro k
        filter_upwards [hn.eventually (eventually_ge_atTop (k:ℝ))] with n a
        exact_mod_cast a
      exact (ratio_one δ).comp h
    have dl := ((((tendsto_const_nhds (x:=δ)).add (hy i)).div den one_ne_zero).mul rat).sub
      (tendsto_const_nhds (x:=a+δ))
    rw [div_one,mul_one,add_comm δ,sub_self] at dl
    have first := dl.mul ((hw i).mul (hy i))
    rw [zero_mul] at first
    by_cases h : i ∈ s
    · have rl := (hy i).mul hl
      rw [mul_div_cancel₀ _ ha.ne'] at rl
      have v : Tendsto (fun n => (N n:ℝ)/m n i) atTop (𝓝 (s.card:ℝ)) := by
        simpa only [one_div,inv_inv,inv_div] using (hm i h).inv₀ (by positivity)
      have f := (tendsto_const_nhds (x:=(1:ℝ))).sub (hn.const_div_atTop δ)
      rw [sub_zero] at f
      have u : Tendsto (fun n => ((N n:ℝ)-δ)/m n i) atTop (𝓝 (s.card:ℝ)) := by
        have e := f.mul v
        rw [one_mul] at e
        apply e.congr'
        filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n np
        change (1-δ/N n)*((N n:ℝ)/m n i) = _
        rw [← mul_div_assoc]
        congr 1
        field_simp
      have ml := (((((hw i).mul ((u.add rl).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul
        (hy i)))).mul rl).mul v).div (hy i) ha.ne').div den one_ne_zero
      have eq : uniform d i * ((s.card:ℝ)+s.card-2*a) * s.card * s.card / a / 1 =
          slope a s.card / (d*a) := by
        unfold uniform slope
        field_simp
        ring
      rw [eq] at ml
      have mr := ml.mul rat
      rw [mul_one] at mr
      have ml' := mr.sub (tendsto_const_nhds (x:=slope a s.card / (d*a)))
      rw [sub_self] at ml'
      have z := small_times_bounded ml' (b:=fun n => rowOffset ((N n:ℝ)-δ) (y n) s (m n) i)
        (L:=D) (hb.mono fun _ b => b i)
      have l := (first.mul ((hl.sub (tendsto_const_nhds (x:=(1:ℝ)))).pow 2)).add z
      rw [zero_mul,zero_add] at l
      simp only [residual,baseTerm,if_pos h]
      simp only [drift,marginal,mul_assoc]
      simp only [mul_assoc] at l
      exact l
    simp only [residual,baseTerm,rowOffset,if_neg h,mul_zero,add_zero]
    exact first
  simpa using tendsto_finsetSum univ (fun i _ => point i)

lemma aggregate_estimate {N : ℕ} {p w y : Fin d → ℝ} {δ a μ : ℝ} {s : Finset (Fin d)}
    {m : Fin d → ℕ} (hn : 0 < (N:ℝ)) (hh : 0 < (N:ℝ)-δ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i, 0 < y i) (ey : ∀ i, ((N:ℝ)-δ)*p i = y i) (hl : 1 < loadSum y s)
    (hs : ∑ i, m i = N) (hm : ∀ i, 0 < m i) (ho : ∀ i ∉ s, m i = 1) :
    (N:ℝ) * (∑ i, w i * (g (N*p i) ((m i:ℝ)/N)/(1-p i))) ≤
      ((N:ℝ)+(a+δ))*subsetLoss y w s + μ*((d:ℝ)-s.card-δ) +
        ∑ i, residual N δ a μ p y w s m i := by
  have lp : 0 < loadSum y s := by linarith
  rw [← base_sum hl,← offset_sum lp hs ho δ,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have mp : (0:ℝ) < m i := by exact_mod_cast hm i
  have pu : p i < 1 := by linarith [(hp i).2]
  unfold residual baseTerm rowOffset
  split
  · apply (active_estimate hn hh (hp i).1 pu (hw i) mp (hy i) (ey i) lp).trans
    exact le_of_eq (by ring)
  apply (passive_estimate hn hh (hp i).1 pu (hw i) mp (ey i)).trans
  exact le_of_eq (by ring)

end GroupedSelection
end
