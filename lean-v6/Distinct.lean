import Barrier
noncomputable section
namespace GroupedSelection
open Filter Topology Finset
set_option maxHeartbeats 1500000
variable {d : ℕ}

theorem subset_upper (hd : 0 < d) {r : Rule} (ne : r ≠ .repeatRows)
    {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n) (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    EventuallyUpper κ (fun n => lineBounds r d n (κ n)) (continuum d) := by
  intro a ha
  obtain ⟨C,hc,ca⟩ := exists_between ha
  have cp := (continuum_pos hd).trans hc
  let η := (a-C)/C
  have ep : 0 < η := div_pos (sub_pos.mpr ca) cp
  let δ := fun n : ℕ => Real.sqrt (Real.sqrt (κ n/n))
  have dl : Tendsto δ atTop (𝓝 0) := by simpa [δ] using kl.sqrt.sqrt
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (dl.eventually (Iio_mem_nhds
    (by norm_num : (0:ℝ) < 1/8)))
  rw [eventually_atTop]
  by_contra! bad
  have ex (j : ℕ) : ∃ n ≥ j, ∃ R : Ready d n (κ n) (δ n) η, Barrier r n R.pop a := by
    obtain ⟨n,hn,b,⟨D,_,size,h⟩,l⟩ := bad (max (max j J) 1)
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have kp : 0 < κ n := by linarith [hk n]
    have dp : 0 < δ n := by unfold δ; positivity
    have eq : κ n/n ≤ δ n^4 := by
      unfold δ
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    let F := fun i => Classical.choice (make_stats (D.rows i) (hk n) np dp
      (le_of_lt (hJ n (by omega))) eq)
    let P := fun i => Classical.choice (profile_exists (F i) ep)
    exact ⟨n,by omega,⟨D,F,P⟩,size,b,l,h⟩
  choose N ge R bar using ex
  have nl : Tendsto N atTop atTop := tendsto_atTop_mono ge tendsto_id
  obtain ⟨σ,sl,x,w,xp,wp,ws,wl,xl⟩ := compact_profiles
    (fun j i => ((R j).prof i).x) (fun j => (R j).pop.w)
    (fun j i => ((R j).prof i).xp) (fun j => (R j).pop.wp) (fun j => (R j).pop.mass)
  have t := nl.comp sl.tendsto_atTop
  have z := barrier_limit hd ne (N:=N ∘ σ) (κ:=κ ∘ N ∘ σ) (δ:=δ ∘ N ∘ σ)
    (η:=η) (fun j => R (σ j)) (fun j => hk _) (tendsto_natCast_atTop_atTop.comp t)
    ep (dl.comp t) (fun j => bar (σ j)) xp wp ws wl xl hc
  rw [show (1+η)*C = a by unfold η; field_simp; ring] at z
  exact (lt_irrefl _) z

theorem distinct_limit (hd : 0 < d) {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n)
    (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * lineValue .distinct d n (κ n))
      atTop (𝓝 (continuum d)) :=
  asymptotic_join hk (free_lower hd .distinct hk kl) (subset_upper hd (by decide) hk kl)

theorem at_most_limit (hd : 0 < d) {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n)
    (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * lineValue .atMost d n (κ n))
      atTop (𝓝 (continuum d)) :=
  asymptotic_join hk (free_lower hd .atMost hk kl) (subset_upper hd (by decide) hk kl)

theorem prescribed_limit (hd : 0 < d) {κ : ℕ → ℝ} (hk : ∀ n, 1 ≤ κ n)
    (kl : Tendsto (fun n => κ n/n) atTop (𝓝 0))
    {m : ℕ → Fin d → ℕ} (dense : DenseSizes d m) :
    Tendsto (fun n : ℕ => (n:ℝ)/κ n * fixedValue d n (κ n) (m n))
      atTop (𝓝 (continuum d)) := by
  refine asymptotic_join hk (common_lower hd .distinct hk kl dense
    (fun n s => s = m n) (fun _ => rfl)) ?_
  intro a ha
  filter_upwards [subset_upper hd (r:=.distinct) (by decide) hk kl a ha] with n u
  rintro b ⟨D,_,size,h⟩
  exact u b ⟨D,trivial,size,h⟩

end GroupedSelection
end
