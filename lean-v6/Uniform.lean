import Price

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1200000
variable {d N : ℕ}

lemma safe_round {x t u : ℝ} (k : ℕ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : 0 < u)
    (h : t ≤ u) : g x u ≤ safeCost x t k + x^3*(u-t)^2 := by
  have nn : 0 ≤ x^3*(u-t)^2 := by positivity
  unfold safeCost
  split
  · next e =>
    have tp : 0 < t := lt_of_le_of_ne ht (by
      intro z; have b := e.1; rw [← z,mul_zero] at b; linarith)
    exact (uniform_g hx hu).trans ((one_div_le_one_div_of_le tp h).trans
      (le_add_of_nonneg_right nn))
  next e =>
    rcases hx.eq_or_lt with z|xp
    · exact (zero_test hx hu.le).trans (by simp [← z])
    by_cases a : t = 0 ∨ k = 0
    · have eq : scaledError x t k / x = x := by
        rcases a with a|a <;> simp [scaledError,a] <;> field_simp
      rw [eq]
      exact (zero_test hx hu.le).trans (le_add_of_nonneg_right nn)
    push Not at a
    have tp := lt_of_le_of_ne ht (Ne.symm a.1)
    have kp : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero a.2
    have xt : x*t ≤ 1 := le_of_not_gt (fun b => e ⟨b,a.2⟩)
    apply le_trans ((g_min hx hu.le).2 ⟨1,rfl⟩)
    rw [scaledError,Nat.cast_one,scaledError]
    rcases le_total x (1/u) with l|l
    · have m : 1/u ≤ (k:ℝ)/t := (one_div_le_one_div_of_le tp h).trans
        (div_le_div_of_nonneg_right kp tp.le)
      exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) hx) nn
    have c : x-1/u ≤ x^2*(u-t) := by
      have b : x*u-1 ≤ x*(u-t) := by linarith
      have p := mul_le_mul_of_nonneg_right b (one_div_pos.mpr hu).le
      have q := mul_le_mul_of_nonneg_left l (mul_nonneg hx (sub_nonneg.mpr h))
      rw [show (x*u-1)*(1/u) = x-1/u by field_simp] at p
      linarith only [p,q]
    have sq := pow_le_pow_left₀ (sub_nonneg.mpr l) c 2
    apply le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) hx)
    rw [div_le_iff₀ xp]
    linarith only [sq]

lemma low_round {B p P m t : ℝ} (k : ℕ) (hb : 0 < B) (hp : 0 ≤ p) (hl : p ≤ P)
    (hu : P < 1) (ht : 0 ≤ t) (hm : 0 < m) (lo : B*t ≤ m) (hi : m ≤ B*t+2) :
    g (B*p) (m/B)/(1-p) ≤ (safeCost (B*p) t k + 4*B*P^3)/(1-P) := by
  have l : t ≤ m/B := by rw [le_div_iff₀ hb]; linarith
  have e := safe_round k (mul_nonneg hb.le hp) ht (div_pos hm hb) l
  apply le_trans (div_le_div_of_nonneg_left (g_pos (mul_nonneg hb.le hp) (div_pos hm hb).le)
    (sub_pos.mpr hu) (sub_le_sub_left hl _))
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply e.trans
  apply add_le_add_right
  have b : m/B-t ≤ 2/B := by
    rw [sub_le_iff_le_add,div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne']
    linarith
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (mul_nonneg hb.le hp)
      (mul_le_mul_of_nonneg_left hl hb.le) 3)
    (pow_le_pow_left₀ (sub_nonneg.mpr l) b 2) (sq_nonneg _) (by have := hp.trans hl; positivity))
  apply le_of_eq
  field_simp
  ring


lemma high_round {B p P m K : ℝ} (hb : 0 < B) (hk : 0 < K) (hp : 0 < P)
    (hl : P ≤ p) (hu : p ≤ 1/2) (hm : 1/(9*K) ≤ m/B) (hd : 81*K ≤ 4*B*P) :
    g (B*p) (m/B)/(1-p) ≤ (K + 4*B*P^3)/(1-P) := by
  have pp := hp.trans_le hl
  have mp := lt_of_lt_of_le (by positivity : 0 < 1/(9*K)) hm
  have x := mul_pos hb pp
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ 1/(9*K)) hm 2) x.le)
  have e := (mul_le_mul_of_nonneg_left h (g_pos x.le mp.le)).trans (g_cap x mp)
  have l : g (B*p) (m/B) ≤ 81*K^2/(4*B*p) := by
    field_simp at e ⊢
    linarith only [e]
  apply le_trans (div_le_div_of_nonneg_right l (by linarith : 0 ≤ 1-p))
  apply le_trans _ (div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (by positivity : 0 ≤ 4*B*P^3)) (by linarith : 0 ≤ 1-P))
  have a : P*(1-P) ≤ p*(1-p) := by nlinarith
  have lp : 0 < 1-p := by linarith
  have lP : 0 < 1-P := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ 1-P by linarith),
    mul_le_mul_of_nonneg_left a hb.le]


lemma uniform_grid (hd : 8 ≤ d) {B P : ℝ} (eb : B = (N:ℝ)-d)
    (hb : 0 < B) (hp : 0 < P) (hu : P < 1) (cut : 81*candidate d ≤ 4*B*P)
    {p w : Fin d → ℝ} (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) :
    ∃ m : Fin d → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i) = N ∧
      ∑ i, w i*(g (N*p i) ((m i:ℝ)/N)/(1-p i)) ≤
        ((N:ℝ)/B)*((candidate d + 4*B*P^3)/(1-P)) := by
  have np : 0 < (N:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have kp : 0 < candidate d := by linarith [(all_band hd).2.2.1]
  let S := univ.filter (fun i => P ≤ p i)
  obtain ⟨t,k,ht,st,res,c⟩ := safe_reserved hd S
    (fun i => mul_nonneg hb.le (h i).1) hw hs
  obtain ⟨m,sm,mp,b⟩ := round_full (N:=N) ht st (by linarith)
  rw [← eb] at b
  let f := fun i => if i ∈ S then candidate d else safeCost (B*p i) (t i) (k i)
  have tot : ∑ i, w i*f i ≤ candidate d := by
    have a : ∑ i ∈ S, w i*f i = (∑ i ∈ S, w i)*candidate d := by
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by simp [f,hi]
    have l : ∑ i ∈ Sᶜ, w i*f i ≤ (∑ i ∈ Sᶜ, w i)*candidate d := by
      apply le_trans _ c
      exact le_of_eq (sum_congr rfl fun i hi => by simp [f,mem_compl.mp hi])
    rw [← sum_add_sum_compl S,a]
    apply le_trans (add_le_add le_rfl l)
    rw [← add_mul,sum_add_sum_compl,hs,one_mul]
  have point (i) : w i*(g (N*p i) ((m i:ℝ)/N)/(1-p i)) ≤
      ((N:ℝ)/B)*(w i*(f i+4*B*P^3)*(1-P)⁻¹) := by
    have mi : 0 < (m i:ℝ) := by exact_mod_cast mp i
    have g1 : g (B*p i) ((m i:ℝ)/B)/(1-p i) ≤ (f i+4*B*P^3)/(1-P) := by
      unfold f
      split
      · next hi =>
        exact high_round hb kp hp (mem_filter.mp hi).2 (h i).2
          ((res i hi).trans ((le_div_iff₀ hb).mpr (by linarith [(b i).1]))) cut
      next hi =>
        have l : p i ≤ P := le_of_not_ge (fun a => hi (mem_filter.mpr ⟨mem_univ _,a⟩))
        exact low_round (k i) hb (h i).1 l hu (ht i) mi (b i).1 (b i).2
    rw [scale_grid np hb (h i).1 mi.le,mul_div_assoc,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (div_pos np hb).le
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left g1 (hw i)
  refine ⟨m,mp,sm,(sum_le_sum (fun i _ => point i)).trans ?_⟩
  rw [← mul_sum,← sum_mul]
  apply mul_le_mul_of_nonneg_left _ (div_pos np hb).le
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu.le)
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  exact add_le_add_left tot _


lemma rate_arithmetic {n r K : ℝ} (hr : 0 < r) (hn : 100*r ≤ n)
    (hk : K ≤ 219/1000*r) :
    let B := n-r
    let P := 9/2*(r/n)
    0 < B ∧ 0 < P ∧ P < 1 ∧ 81*K ≤ 4*B*P ∧
      n/B*((K + 4*B*P^3)/(1-P)) ≤ n*(K/n + 6*(r/n)^2) := by
  have np : 0 < n := by linarith
  let q := r/n
  let u := K/(n-r)
  have bp : 0 < n-r := by linarith
  have qp : 0 < q := div_pos hr np
  have ql : q ≤ 1/100 := (div_le_iff₀ np).mpr (by linarith)
  have kp : K/n ≤ 219/1000*q := by
    unfold q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk np.le
  have a : u ≤ 2/9*q := by
    unfold u q
    rw [← mul_div_assoc,div_le_div_iff₀ bp np]
    linarith only [mul_le_mul_of_nonneg_right hk np.le,mul_le_mul_of_nonneg_left hn hr.le,
      sq_nonneg r]
  have e : K/n = u*(1-q) := by
    unfold u q
    field_simp
  dsimp only
  have pp : 0 < 9/2*q := by positivity
  have pu : 9/2*q < 1 := by linarith
  refine ⟨bp,pp,pu,?_,?_⟩
  · have b := (div_le_iff₀ bp).mp a
    change 81*K ≤ 4*(n-r)*(9/2*q)
    linarith only [b]
  change n/(n-r)*((K + 4*(n-r)*(9/2*q)^3)/(1-9/2*q)) ≤ n*(K/n + 6*q^2)
  rw [show n/(n-r)*((K + 4*(n-r)*(9/2*q)^3)/(1-9/2*q)) =
      n*((u+4*(9/2*q)^3)/(1-9/2*q)) by unfold u; have := sub_pos.mpr pu; field_simp]
  apply mul_le_mul_of_nonneg_left _ np.le
  rw [div_le_iff₀ (sub_pos.mpr pu)]
  linarith only [e,mul_le_mul_of_nonneg_right kp qp.le,
    mul_le_mul_of_nonneg_right a qp.le,mul_le_mul_of_nonneg_right ql (sq_nonneg q),sq_nonneg q]

theorem uniform_upper (hd : 8 ≤ d) (hn : 100*d ≤ N) :
    candidate d/N + 6*((d:ℝ)/N)^2 ∈ upperBounds (rawBounds d N) := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hb,hp,hu,cut,fin⟩ := rate_arithmetic (n:=(N:ℝ)) dp (by exact_mod_cast hn)
    (candidate_bounds hd).2
  rintro z ⟨n,y,u,hsz,hm,hpos,lower⟩
  obtain ⟨p,w,ph,hw,sw,e⟩ := raw_grid_upper hsz y u hm hpos
  obtain ⟨m,hm',sm,b⟩ := uniform_grid (N:=N) hd rfl hb hp hu cut ph hw sw
  obtain ⟨a,a',k,hk,hh⟩ := e N m (by exact_mod_cast np) hm' sm
  have v := lower m (fun i => y i (a i)+(y i (a' i)-y i (a i))*((k i:ℝ)/m i)) sm
    (fun i => realize_two (y i) (a i) (a' i) (hm' i) (hk i))
  rw [mul_div_assoc] at hh
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left v np.le).trans
    (hh.trans (b.trans fin))) np

/-- Uniform two-sided error, with both dimension and sample size quantified. -/
theorem uniform_remainder (hd : 8 ≤ d) (hn : 100*d ≤ N) :
    (27/128)^2*((d:ℝ)/N)^2 ≤ supInf (dataFamily d N) - candidate d/N ∧
    supInf (dataFamily d N) - candidate d/N ≤ 6*((d:ℝ)/N)^2 := by
  have mem := uniform_lower_mem hd (N:=N) (by omega)
  have ub := uniform_upper hd hn
  have ne : (rawBounds d N).Nonempty := ⟨_,mem⟩
  rw [data_supInf (by omega) ne ⟨_,ub⟩,worst]
  constructor <;> linarith only [le_csSup ⟨_,ub⟩ mem,csSup_le ne ub]

end GroupedSelection
end
