import Uniform

noncomputable section
namespace GroupedSelection
open Filter Topology
set_option maxHeartbeats 1000000

lemma candidate_envelope {d : ℕ} (hd : 8 ≤ d) :
    candidate d ≤ 27/128*(d:ℝ) + 1 := by
  let m := (index d:ℝ)+1/2
  have dl : (8:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have mp : 1/2 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α:=ℝ) (index d)]
  have mm : 0 < m := by linarith
  have hi : (d:ℝ)/(16*m) ≤ d/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right mp dp.le]
  have eq := period_formula (d:=d) (by omega)
  change candidate d*d = 27/128*(d:ℝ)^2 + 7/18 - 2/3*(m-9*(d:ℝ)/16)^2
    + (d:ℝ)/(16*m) - 8/(9*(12*m^2+1)) at eq
  apply le_of_mul_le_mul_right _ dp
  linarith only [eq,hi,dl,sq_nonneg (m-9*(d:ℝ)/16),
    show 0 ≤ 8/(9*(12*m^2+1)) by positivity]

lemma joint_bounds {N d : ℕ} (hd : 8 ≤ d) (hn : 100*d ≤ N) :
    27/128 ≤ (N:ℝ)/d * supInf (dataFamily d N) ∧
    (N:ℝ)/d * supInf (dataFamily d N) ≤ 27/128 + 1/(d:ℝ) + 6*((d:ℝ)/N) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨l,u⟩ := uniform_remainder hd hn
  have nn : (0:ℝ) ≤ (27/128)^2*((d:ℝ)/N)^2 := by positivity
  constructor
  · calc
      (27:ℝ)/128 = (N:ℝ)/d * (27/128*d/N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        linarith only [nn,l,div_le_div_of_nonneg_right (candidate_bounds hd).1 np.le])
        (div_pos np dp).le
  calc
    _ ≤ (N:ℝ)/d * ((27/128*d+1)/N+6*((d:ℝ)/N)^2) :=
      mul_le_mul_of_nonneg_left (by
        linarith only [u,div_le_div_of_nonneg_right (candidate_envelope hd) np.le])
        (div_pos np dp).le
    _ = _ := by field_simp

theorem joint_limit {D N : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    (hn : ∀ᶠ n in atTop, 0 < N n)
    (hq : Tendsto (fun n => (D n:ℝ)/N n) atTop (𝓝 0)) :
    Tendsto (fun n => (N n:ℝ)/D n * supInf (dataFamily (D n) (N n))) atTop (𝓝 (27/128)) := by
  have hD : Tendsto (fun n => (D n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have l := ((tendsto_const_nhds (x:=(27:ℝ)/128)).add (hD.const_div_atTop 1)).add
    ((tendsto_const_nhds (x:=(6:ℝ))).mul hq)
  rw [add_zero,mul_zero,add_zero] at l
  have size : ∀ᶠ n in atTop, 8 ≤ D n ∧ 100 * D n ≤ N n := by
    filter_upwards [hd.eventually (eventually_ge_atTop 8),hn,
      hq.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with n a b c
    have np : 0 < (N n:ℝ) := by exact_mod_cast b
    have e := (div_lt_iff₀ np).mp (show (D n:ℝ)/N n < 1/100 from c)
    exact ⟨a,by exact_mod_cast (show (100:ℝ)*D n ≤ N n by linarith)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (size.mono fun _ h => (joint_bounds h.1 h.2).1)
    (size.mono fun _ h => (joint_bounds h.1 h.2).2)

/-- The exact scaled correction is not 16-periodic. Only the leading
coefficient in its asymptotic expansion is periodic. -/
theorem correction_not_periodic :
    (8:ℝ)*(candidate 8 - 27/128*8) ≠ 24*(candidate 24 - 27/128*24) := by
  norm_num [candidate,index,switch]

end GroupedSelection
end
