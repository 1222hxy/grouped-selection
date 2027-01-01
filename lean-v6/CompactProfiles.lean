import ProfileLimit
noncomputable section
namespace GroupedSelection
open Filter Topology Finset
variable {d : ℕ}

lemma round_proportions {N : ℕ → ℕ} {t : Fin d → ℝ}
    (hn : Tendsto (fun n => (N n:ℝ)) atTop atTop)
    (ht : ∀ i, 0 < t i) (ts : ∑ i, t i = 1) :
    ∃ m : ℕ → Fin d → ℕ, (∀ᶠ n in atTop, (∑ i, m n i) = N n ∧ ∀ i, 0 < m n i) ∧
      ∀ i, Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (t i)) := by
  have big : ∀ᶠ n in atTop, ∀ i, 1 ≤ (N n:ℝ)*t i :=
    eventually_all.mpr fun i => (hn.atTop_mul_const (ht i)).eventually (eventually_ge_atTop _)
  have ex : ∀ᶠ n in atTop, ∃ m : Fin d → ℕ, (∑ i, m i) = N n ∧
      (∀ i, 0 < m i) ∧ ∀ i, |(m i:ℝ)-(N n:ℝ)*t i| ≤ 1 := by
    filter_upwards [big] with n b
    obtain ⟨m,s,a,_,l⟩ := round_active (N:=N n) univ (fun i => (N n:ℝ)*t i)
      (fun i _ => b i) (by rw [← mul_sum,ts]; simp)
    exact ⟨m,s,a,fun i => l i (mem_univ _)⟩
  obtain ⟨m,hm⟩ := choose_late ex
  have tl (i) : Tendsto (fun n => (m n i:ℝ)/N n) atTop (𝓝 (t i)) := by
    have z := bounded_over_large (f:=fun n => (m n i:ℝ)-(N n:ℝ)*t i) (L:=1)
      (hm.mono fun _ h => h.2.2 i) hn
    have a := z.add (tendsto_const_nhds (x:=t i))
    rw [zero_add] at a
    apply a.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n b
    field_simp
    ring
  exact ⟨m,hm.mono fun _ h => ⟨h.1,h.2.1⟩,tl⟩

lemma compact_profiles (X w : ℕ → Fin d → ℝ)
    (yp : ∀ n i, 0 ≤ X n i) (wp : ∀ n i, 0 ≤ w n i) (ws : ∀ n, ∑ i, w n i = 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x v : Fin d → ℝ,
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      (∀ i, Tendsto (fun n => w (σ n) i) atTop (𝓝 (v i))) ∧
      ∀ i, Tendsto (fun n => X (σ n) i) atTop (𝓝 (x i)) ∨
        Tendsto (fun n => X (σ n) i) atTop atTop := by
  let y := fun n i => (1+X n i)⁻¹
  have yc (n) : y n ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor
    · intro i
      exact inv_nonneg.mpr (by linarith [yp n i] : 0 ≤ 1+X n i)
    intro i
    change (1+X n i)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by linarith [yp n i])
  have wc (n) : w n ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    refine ⟨wp n,?_⟩
    intro i
    exact (single_le_sum (f:=w n) (fun j _ => wp n j) (mem_univ i)).trans_eq
      (ws n)
  obtain ⟨b,hb,φ,hφ,lφ⟩ := isCompact_Icc.tendsto_subseq yc
  obtain ⟨v,hv,ψ,hψ,lψ⟩ := isCompact_Icc.tendsto_subseq (x:=w ∘ φ) (fun n => wc (φ n))
  let σ := φ ∘ ψ
  have sl : StrictMono σ := hφ.comp hψ
  have wl (i) : Tendsto (fun n => w (σ n) i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp lψ i
  have sw : ∑ i, v i = 1 := tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => wl i)
    (tendsto_const_nhds.congr (fun n => (ws (σ n)).symm))
  let x := fun i => if b i = 0 then 0 else (b i)⁻¹ - 1
  have conv (i) : Tendsto (fun n => X (σ n) i) atTop (𝓝 (x i)) ∨
      (x i = 0 ∧ Tendsto (fun n => (1+X (σ n) i)⁻¹) atTop (𝓝 0)) := by
    have l : Tendsto (fun n => y (σ n) i) atTop (𝓝 (b i)) :=
      (tendsto_pi_nhds.mp lφ i).comp hψ.tendsto_atTop
    by_cases e : b i = 0
    · exact Or.inr ⟨if_pos e,e ▸ l⟩
    left
    simp only [x,if_neg e]
    apply ((l.inv₀ e).sub (tendsto_const_nhds (x:=(1:ℝ)))).congr
    intro n
    simp [y]
  have xp (i) : 0 ≤ x i := by
    rcases conv i with h|h
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n => yp (σ n) i)
    exact h.1.ge
  refine ⟨σ,sl,x,v,xp,hv.1,sw,wl,?_⟩
  intro i
  rcases conv i with h|h
  · exact Or.inl h
  right
  apply tendsto_atTop.2
  intro B
  filter_upwards [h.2.eventually (Iio_mem_nhds (one_div_pos.mpr
    (show 0 < 1+|B| by positivity)))] with n u
  change (1+X (σ n) i)⁻¹ < 1/(1+|B|) at u
  rw [← one_div,div_lt_div_iff₀ (by linarith [yp (σ n) i]) (by positivity)] at u
  linarith [le_abs_self B]

end GroupedSelection
end
