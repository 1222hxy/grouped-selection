import EightGroups
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 650000

lemma g_pos {x t : ℝ} (hx : 0 ≤ x) (_ht : 0 ≤ t) : 0 ≤ g x t := by
  unfold g; split
  · exact hx
  · positivity

lemma g_cap {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    g x t * (x*t^2) ≤ 1/4 := by
  unfold g
  split
  · next h =>
    have a := mul_nonneg hx.le ht.le
    nlinarith only [mul_le_mul h h a (by norm_num)]
  · obtain ⟨a,b⟩ := near_spec (mul_nonneg hx.le ht.le)
    rw [div_mul_cancel₀ _ (by positivity)]
    nlinarith only [a,b]

-- 把连续解向上舍入。靠近零份额时直接用常见标签。
lemma g_increase {x t u : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : t ≤ u) :
    g x u ≤ g x t + 8*x^2*(u-t) := by
  have up := ht.trans hu
  by_cases h : x*t ≤ 1/2
  · rw [show g x t = x from if_pos h]
    have e := (g_min hx up).2 (show scaledError x u 0/x ∈
      {e : ℝ | ∃ k : ℕ, e = scaledError x u k/x} from ⟨0,rfl⟩)
    apply e.trans
    have eq : scaledError x u 0/x = x := by
      rcases hx.eq_or_lt with e|e
      · subst x; simp
      simp only [scaledError,Nat.cast_zero,zero_div]
      field_simp; ring
    rw [eq]; linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu)]
  have xp : 0 < x := lt_of_le_of_ne hx (by intro e; subst x; norm_num at h)
  have tp : 0 < t := lt_of_le_of_ne ht (by intro e; subst t; norm_num at h)
  have pu := tp.trans_le hu
  let k := nearest (x*t)
  let a := (k:ℝ)/t
  let b := (k:ℝ)/u
  have p : 0 ≤ b := by unfold b; positivity
  have ab : b ≤ a := by
    unfold b a; rw [div_le_div_iff₀ pu tp]; exact mul_le_mul_of_nonneg_left hu (by positivity)
  have ub : a ≤ 2*x := by
    have e := (near_spec (mul_nonneg hx ht)).2
    unfold a k; rw [div_le_iff₀ tp]; linarith
  have ta : (a-b)*u = a*(u-t) := by unfold a b; field_simp
  have diff : a-b ≤ 4*x^2*(u-t) := by
    have lo : 1/2 ≤ x*u := by linarith [mul_le_mul_of_nonneg_left hu hx]
    linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ab),
      congrArg (fun z => x*z) ta,mul_le_mul_of_nonneg_right ub (mul_nonneg hx (sub_nonneg.mpr hu))]
  have eq : g x t = (a-x)^2/x := by
    unfold g a k; rw [if_neg h]; field_simp
  apply le_trans ((g_min hx up).2 ⟨k,rfl⟩)
  change (b-x)^2/x ≤ _
  rw [eq]
  apply le_of_mul_le_mul_right _ xp
  rw [add_mul,div_mul_cancel₀ _ xp.ne',div_mul_cancel₀ _ xp.ne']
  linarith only [mul_le_mul_of_nonneg_left diff hx,
    mul_nonneg (sub_nonneg.mpr ab) (add_nonneg (p.trans ab) p)]

lemma scale_grid {N H p m : ℝ} (hn : 0 < N) (hh : 0 < H) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    g (N*p) (m/N) = (N/H)*g (H*p) (m/H) := by
  unfold g
  rw [show N*p*(m/N) = p*m by field_simp,show H*p*(m/H) = p*m by field_simp]
  split
  · field_simp
  · next h =>
    have pp : 0 < p := lt_of_le_of_ne hp (by intro e; subst p; norm_num at h)
    have mp : 0 < m := lt_of_le_of_ne hm (by intro e; subst m; norm_num at h)
    field_simp

lemma bounded_price {N H M p t m D η : ℝ}
    (hn : 0 < N) (hh : 0 < H) (hu : H ≤ N) (hs : (1-η)*N ≤ H)
    (he : 0 < η) (he' : η ≤ 1/10) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hm : H*t ≤ m) (hm' : m ≤ H*t+D)
    (low : N*p ≤ M) (lim : M ≤ η*N) (big : 16*M^2*D ≤ η*N) :
    g (N*p) (m/N)/(1-p) ≤ (1+4*η)*(g (H*p) t + η) := by
  have p0 : p ≤ η := by apply le_of_mul_le_mul_left _ hn; linarith
  have pp : 0 < 1-p := by linarith
  have hp' := mul_nonneg hh.le hp
  have tu : t ≤ m/H := (le_div_iff₀ hh).mpr (by linarith)
  have high := g_increase hp' ht tu
  have mp : 0 ≤ m := (mul_nonneg hh.le ht).trans hm
  have cap : (H*p)^2 ≤ M^2 := by nlinarith only [hp',low,mul_le_mul_of_nonneg_right hu hp]
  have a : 8*(H*p)^2*(m/H-t) ≤ η := by
    apply le_of_mul_le_mul_right _ hh
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hh.ne']
    have t1 : 0 ≤ m-t*H := by linarith
    have t2 : N/2 ≤ H := by nlinarith only [hs,he',hn]
    linarith only [mul_le_mul_of_nonneg_right cap t1,
      mul_le_mul_of_nonneg_left (show m-t*H ≤ D by linarith) (sq_nonneg M),
      big,mul_le_mul_of_nonneg_left t2 he.le]
  have price : N/H/(1-p) ≤ 1+4*η := by
    rw [div_le_iff₀ pp,div_le_iff₀ hh]
    have e : 1 ≤ (1+4*η)*(1-η)*(1-η) := by
      linarith only [mul_nonneg (sub_nonneg.mpr he') he.le,he,pow_pos he 3]
    have pa : 0 ≤ (1+4*η)*(1-η) := mul_nonneg (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right e hn.le,mul_le_mul_of_nonneg_left hs pa,
      mul_le_mul_of_nonneg_right (show 1-η ≤ 1-p by linarith) (show 0 ≤ (1+4*η)*H by positivity)]
  rw [scale_grid hn hh hp mp, show N/H*g (H*p) (m/H)/(1-p) =
    N/H/(1-p)*g (H*p) (m/H) by ring]
  exact mul_le_mul price (by linarith only [high,a]) (g_pos hp' (ht.trans tu)) (by positivity)

lemma high_price {N M p m σ η : ℝ} (hn : 0 < N) (mp : 0 < M)
    (hp : p ≤ 1/2) (sp : 0 < σ) (he : 0 < η) (hi : M < N*p)
    (hm : σ*N ≤ m) (lim : 1 ≤ M*σ^2*η) :
    g (N*p) (m/N)/(1-p) ≤ η := by
  have tu := (le_div_iff₀ hn).2 hm
  have xp := mp.trans hi
  have gt := g_cap xp (sp.trans_le tu)
  have a := g_pos xp.le (sp.le.trans tu)
  have b : M*σ^2 ≤ N*p*(m/N)^2 :=
    mul_le_mul hi.le (by nlinarith only [sp,tu]) (sq_nonneg _) xp.le
  rw [div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < M*σ^2 by positivity)
  linarith only [gt,mul_le_mul_of_nonneg_left b a,lim,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ M*σ^2*η by positivity)]
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 700000
variable {d N : ℕ}

lemma make_counts (hd : 0 < d) (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : (∑ i, z i) = (N:ℝ)-d) :
    ∃ m : Fin d → ℕ, (∑ i, m i) = N ∧ ∀ i, 0 < m i ∧ z i ≤ m i ∧
      (m i:ℝ) ≤ z i + (d+1) := by
  let f := fun i => ⌊z i⌋₊+1
  have a (i : Fin d) : z i ≤ (f i:ℝ) := by
    unfold f; push_cast; exact (Nat.lt_floor_add_one _).le
  have b (i : Fin d) : (f i:ℝ) ≤ z i+1 := by
    unfold f; push_cast; linarith [Nat.floor_le (hz i)]
  have lo := sum_le_sum (s:=univ) (fun i _ => a i)
  have hi := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [hs,← Nat.cast_sum] at lo
  conv at hi => rhs; rw [sum_add_distrib,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Nat.cast_sum] at hi
  have e : (∑ i, f i) ≤ N := by apply (Nat.cast_le (α:=ℝ)).mp; linarith
  have g : N ≤ (∑ i, f i)+d := by exact_mod_cast (show (N:ℝ) ≤ (∑ i, f i)+(d:ℝ) by linarith)
  let j : Fin d := ⟨0,hd⟩
  let r := N-∑ i, f i
  have rr : (r:ℝ) ≤ d := by exact_mod_cast (show r ≤ d by unfold r; omega)
  refine ⟨fun i => f i + if i = j then r else 0,?_,?_⟩
  · rw [sum_add_distrib]; simp [r,Nat.add_sub_of_le e]
  · intro i
    have h : 0 < f i := by unfold f; omega
    dsimp only
    split <;> rw [Nat.cast_add] <;> exact ⟨by omega,by norm_num; linarith [a i,show 0 ≤ (r:ℝ) by positivity],by norm_num; linarith [b i,show 0 ≤ (d:ℝ) by positivity]⟩

def padding (N M σ p : ℝ) := if N*p ≤ M then 0 else σ*N
def effective (d N : ℕ) (M σ : ℝ) (p : Fin d → ℝ) :=
  (N:ℝ)-d-∑ i, padding N M σ (p i)

lemma effective_bound {η M σ : ℝ} {p : Fin d → ℝ}
    (hd : 0 < d) (hn : 0 < (N:ℝ)) (he : 0 < η) (hs : σ = η/(2*d))
    (h : 2*(d:ℝ) ≤ η*N) :
    (1-η)*N ≤ effective d N M σ p ∧ effective d N M σ p ≤ N := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have sp : 0 < σ := by rw [hs]; positivity
  have a (i : Fin d) : 0 ≤ padding N M σ (p i) ∧ padding N M σ (p i) ≤ σ*N := by
    unfold padding; split <;> constructor <;> first | exact le_rfl | positivity
  have b := sum_le_sum (s:=univ) (fun i _ => (a i).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have c := sum_nonneg (s:=univ) (fun i _ => (a i).1)
  have e : d*(σ*N) = η*N/2 := by rw [hs]; field_simp
  unfold effective; constructor <;> linarith
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {N d : ℕ}
set_option maxHeartbeats 800000

-- 只用连续问题的上界；误差对所有频率与权重一致。
theorem grid_transfer {C η σ M : ℝ} (hd : 0 < d) (hn : 0 < (N:ℝ))
    (he : 0 < η) (he' : η ≤ 1/10) (hs : σ = η/(2*d)) (mp : 0 < M)
    (cap : 1 ≤ M*σ^2*η) (size : 2*(d:ℝ) ≤ η*N)
    (lim : M ≤ η*N) (big : 16*M^2*(d+1) ≤ η*N)
    (p w : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1/2)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (cont : ∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i) →
      ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
        (∑ i, w i*g (x i) (t i)) ≤ C) :
    ∃ m : Fin d → ℕ, (∀ i, 0 < m i) ∧ (∑ i, m i) = N ∧
      ∑ i, w i*(g (N*p i) ((m i:ℝ)/N)/(1-p i)) ≤ (1+4*η)*(C+η) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have sp : 0 < σ := by rw [hs]; positivity
  let H := effective d N M σ p
  obtain ⟨lo,hi⟩ := effective_bound (p:=p) (M:=M) hd hn he hs size
  have ph : 0 < H := lt_of_lt_of_le (mul_pos (by linarith) hn) lo
  obtain ⟨t,ht,ts,tc⟩ := cont (fun i => H*p i) (fun i => mul_nonneg ph.le (hp i).1)
  let z := fun i => H*t i + padding N M σ (p i)
  have pad (i : Fin d) : 0 ≤ padding N M σ (p i) := by unfold padding; split <;> positivity
  have sz : ∑ i, z i = (N:ℝ)-d := by
    unfold z; rw [sum_add_distrib,← mul_sum,ts]
    unfold H effective; ring
  obtain ⟨m,ms,hmaz⟩ := make_counts hd z (fun i =>
    add_nonneg (mul_nonneg ph.le (ht i)) (pad i)) sz
  refine ⟨m,fun i => (hmaz i).1,ms,?_⟩
  have bd (i : Fin d) : g (N*p i) ((m i:ℝ)/N)/(1-p i) ≤ (1+4*η)*(g (H*p i) (t i)+η) := by
    obtain ⟨_,l,u⟩ := hmaz i
    unfold z padding at l u
    by_cases e : (N:ℝ)*p i ≤ M
    · rw [if_pos e,add_zero] at l u
      exact bounded_price hn ph hi lo he he' (hp i).1 (ht i) l u e lim big
    · rw [if_neg e] at l
      have a : σ*N ≤ m i := le_trans (le_add_of_nonneg_left (mul_nonneg ph.le (ht i))) l
      apply le_trans (high_price hn mp (hp i).2 sp he (lt_of_not_ge e) a cap)
      have pg := g_pos (mul_nonneg ph.le (hp i).1) (ht i)
      nlinarith only [pg,he]
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (bd i) (hw i)))
  simp_rw [← mul_assoc, mul_comm (w _) (1+4*η),mul_assoc (1+4*η),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_add,sum_add_distrib,← sum_mul,sw,one_mul]
  exact add_le_add_left tc _
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {N d : ℕ}
set_option maxHeartbeats 800000

def selected {s : ℕ} (y : Fin s → ℝ) (m : ℕ) (z : ℝ) :=
  ∃ f : Fin m → Fin s, z = (∑ j, y (f j))/m

-- 每个组的每一次选择均可重复。m=0 时预测为零。
def rawBounds (d N : ℕ) : Set ℝ :=
  {c | ∃ (size : Fin d → ℕ) (y : ∀ i, Fin (size i) → ℝ) (u : Fin d → ℝ),
    (∀ i, 0 < size i) ∧ (∀ i, (∑ j, y i j) = size i*u i) ∧
    0 < (∑ i, SSE (y i) (u i)) ∧
    ∀ (m : Fin d → ℕ) (z : Fin d → ℝ), (∑ i, m i) = N →
      (∀ i, selected (y i) (m i) (z i)) →
      c ≤ ((∑ i, SSE (y i) (z i))-(∑ i, SSE (y i) (u i))) /
        (∑ i, SSE (y i) (u i))}

def worst (d N : ℕ) := sSup (rawBounds d N)

theorem best_predictor {size : Fin d → ℕ} (y : ∀ i, Fin (size i) → ℝ) (u : Fin d → ℝ)
    (hm : ∀ i, (∑ j, y i j) = size i*u i) (z : Fin d → ℝ) :
    (∑ i, SSE (y i) (u i)) ≤ ∑ i, SSE (y i) (z i) := by
  apply sum_le_sum
  intro i _
  rw [sse_identity (y i) (hm i) (z i)]
  exact le_add_of_nonneg_right (by positivity)

lemma realize_two {n m k : ℕ} (y : Fin n → ℝ) (i j : Fin n) (hm : 0 < m) (hk : k ≤ m) :
    selected y m (y i+(y j-y i)*((k:ℝ)/m)) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin m))) (n:=k) (by simpa using hk)
  refine ⟨fun l => if l ∈ S then j else i,?_⟩
  have t (l : Fin m) : y (if l ∈ S then j else i) =
      y i + if l ∈ S then y j-y i else 0 := by split <;> ring
  simp only [t,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,hs,card_univ,Fintype.card_fin]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp

lemma binary_risk {n : ℕ} (S : Finset (Fin n)) {p : ℝ} (hp : (S.card:ℝ) = n*p) (z : ℝ) :
    SSE (fun j => if j ∈ S then 1 else 0) z =
      n*((1-p)*z^2+p*(1-z)^2) := by
  have e (i : Fin n) : ((if i ∈ S then 1 else 0)-z)^2 =
      z^2+(if i ∈ S then 1-2*z else 0) := by split <;> ring
  simp only [SSE,e,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,card_univ,Fintype.card_fin,hp]
  ring

theorem raw_lower (hd : 4 ≤ d) (hn : d ≤ N) : candidate d / N ∈ rawBounds d N := by
  let n := rows d N
  let p := frequency d N
  obtain ⟨ho,hr,hp,hp',_⟩ := frequency_spec hd hn
  have nn : 0 < n := lt_trans ho hr
  have nr : (0:ℝ) < n := by exact_mod_cast nn
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=ones d) (by simpa using hr.le)
  let y := fun j => if j ∈ S then (1:ℝ) else 0
  have eq : (S.card:ℝ) = n*p := by
    rw [hs]; unfold p frequency; exact (mul_div_cancel₀ _ nr.ne').symm
  have sum (z : Fin d → ℝ) : (∑ i, SSE y (z i)) = (n:ℝ)*d*risk p z := by
    simp only [y,binary_risk S eq,← mul_sum,risk]
    field_simp
  have base : (∑ _i : Fin d, SSE y p) = (n:ℝ)*d*(p*(1-p)) := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    unfold y; rw [binary_risk S eq]; ring
  have pc : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  refine ⟨fun _ => n,fun _ => y,fun _ => p,fun _ => nn,?_,?_,?_⟩
  · intro i; simpa [y,sum_boole] using eq
  · rw [base]; positivity
  intro m z he hz
  have counts (i : Fin d) : ∃ k : ℕ, z i = (k:ℝ)/m i := by
    obtain ⟨f,hf⟩ := hz i
    exact ⟨(univ.filter fun j => f j ∈ S).card,by simpa [y,sum_boole] using hf⟩
  choose k hk using counts
  have pred : z = predict m k := funext hk
  rw [sum,base,pred]
  have h := finite_strict hd hn m k he
  change candidate d < N*((risk p (predict m k)-p*(1-p))/(p*(1-p))) at h
  rw [div_le_iff₀ np]
  have et : ((n:ℝ)*d*risk p (predict m k)-n*d*(p*(1-p)))/(n*d*(p*(1-p))) =
      (risk p (predict m k)-p*(1-p))/(p*(1-p)) := by
    rw [← mul_sub,mul_div_mul_left _ _ (mul_pos nr dp).ne']
  rw [et,mul_comm]; exact h.le
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {N d : ℕ}
set_option maxHeartbeats 800000

-- 以实例的共同下界取上确界，等价于逐实例先取所有分配的下确界。
def continuum (d : ℕ) := sSup (paperBounds d)

lemma uniform_g {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : g x t ≤ 1/t := by
  by_cases h : x*t ≤ 1/2
  · rw [g,if_pos h,le_div_iff₀ ht]; linarith
  have xp : 0 < x := lt_of_le_of_ne hx (by intro e; subst x; norm_num at h)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (mul_pos xp ht)
  linarith only [g_cap xp ht,h]

lemma paper_bdd (hd : 0 < d) : BddAbove (paperBounds d) := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨(d:ℝ),?_⟩
  rintro b ⟨x,w,hx,hw,sw,h⟩
  have es : ∑ _i : Fin d, (1:ℝ)/d = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  apply le_trans (h (fun _ => 1/d) (fun _ => by positivity) es)
  have r := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (uniform_g (hx i) (by positivity : (0:ℝ) < 1/d)) (hw i)
  simpa [← sum_mul,sw] using r

lemma half_mem (hd : 0 < d) : 1/2 ∈ paperBounds d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have es : ∑ _i : Fin d, (1:ℝ)/d = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  refine ⟨fun _ => 1/2,fun _ => 1/d,fun _ => by norm_num,fun _ => by positivity,es,?_⟩
  intro t ht st
  have a (i : Fin d) : g (1/2) (t i) = 1/2 := by
    have ti : t i ≤ ∑ j, t j := single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)
    exact if_pos (by linarith)
  simp_rw [a,← sum_mul,es,one_mul]; exact le_rfl

lemma approach_upper (hd : 0 < d) {C : ℝ} (hc : continuum d < C)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
       (∑ i, w i*g (x i) (t i)) ≤ C := by
  by_contra! e
  exact (not_le_of_gt hc) (le_csSup (paper_bdd hd)
    ⟨x,w,hx,hw,sw,fun t a b => (e t a b).le⟩)

theorem raw_estimate {C η σ M : ℝ} (hd : 0 < d) (hn : 0 < (N:ℝ))
    (hc : continuum d < C) (he : 0 < η) (he' : η ≤ 1/10) (hs : σ = η/(2*d))
    (mp : 0 < M) (cap : 1 ≤ M*σ^2*η) (size : 2*(d:ℝ) ≤ η*N)
    (lim : M ≤ η*N) (big : 16*M^2*(d+1) ≤ η*N) :
    (1+4*η)*(C+η)/N ∈ upperBounds (rawBounds d N) := by
  rintro z ⟨n,y,u,hsz,hm,hpos,h⟩
  obtain ⟨p,w,hp,hw,sw,e⟩ := raw_grid_upper hsz y u hm hpos
  obtain ⟨m,hm',sm,b⟩ := grid_transfer hd hn he he' hs mp cap size lim big p w hp hw sw
    (approach_upper hd hc w hw sw)
  obtain ⟨a,a',k,hk,hh⟩ := e N m (by exact_mod_cast hn) hm' sm
  have v := h m (fun i => y i (a i)+(y i (a' i)-y i (a i))*((k i:ℝ)/m i)) sm
    (fun i => realize_two (y i) (a i) (a' i) (hm' i) (hk i))
  rw [le_div_iff₀ hn,mul_comm]
  rw [mul_div_assoc] at hh
  exact (mul_le_mul_of_nonneg_left v hn.le).trans (hh.trans b)

theorem upper_eventually (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, BddAbove (rawBounds d N) ∧
      ∀ z ∈ rawBounds d N, (N:ℝ)*z ≤ continuum d + ε/2 := by
  let C := continuum d
  have cp : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_csSup (paper_bdd hd) (half_mem hd))
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let η := min (1/10) (ε/(2*(4*C+3)))
  have ep : 0 < η := by unfold η; positivity
  have eu : η ≤ 1/10 := min_le_left _ _
  have ev : η*(2*(4*C+3)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have finalb : (1+4*η)*(C+η+η) ≤ C+ε/2 := by
    linarith only [ev,mul_le_mul_of_nonneg_right eu ep.le,ep]
  let σ := η/(2*d)
  have sp : 0 < σ := by unfold σ; positivity
  let M := 1/(σ^2*η)
  have mp : 0 < M := by unfold M; positivity
  have cap : 1 ≤ M*σ^2*η := by apply le_of_eq; unfold M; field_simp
  obtain ⟨n,nn⟩ := exists_nat_gt ((2*d+M+16*M^2*(d+1))/η)
  refine ⟨n,?_⟩
  intro N hN
  have f := (div_lt_iff₀ ep).mp nn
  have e := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ N by exact_mod_cast hN) ep.le
  have m0 : 0 < 16*M^2*(d+1) := by positivity
  have n0 : 0 < (N:ℝ) := by
    by_contra! r
    linarith [mul_nonpos_of_nonneg_of_nonpos ep.le r]
  have h := raw_estimate (C:=C+η) (σ:=σ) hd n0 (by unfold C; linarith) ep eu rfl mp cap
    (by linarith) (by linarith) (by linarith)
  refine ⟨⟨_,h⟩,?_⟩
  intro z hz
  exact (show (N:ℝ)*z ≤ (1+4*η)*(C+η+η) by
    rw [mul_comm]; exact (le_div_iff₀ n0).mp (h hz)).trans finalb
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d N R : ℕ}
set_option maxHeartbeats 900000

-- 按比例调节非零标签的高度，保留权重。频率向下取整产生的损失至多 2w/R。
lemma price_lower {x w X a r t : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (rp : 0 < r)
    (_hX : 0 ≤ X) (le : X ≤ x) (gap : x-X ≤ 1/r)
    (ha : a^2 = w/x) (ht : 0 ≤ t) (k : ℕ) :
    w*g x t ≤ (a*((k:ℝ)/t-X))^2 + 2*w/r := by
  rcases hx.eq_or_lt with e|xp
  · subst x; simp [g]; positivity
  have eq : a^2*x = w := by rw [ha,div_mul_cancel₀ _ xp.ne']
  have b := (g_min hx ht).2 (show scaledError x t k/x ∈
      {e : ℝ | ∃ k : ℕ, e = scaledError x t k/x} from ⟨k,rfl⟩)
  have h : ((k:ℝ)/t-x)^2 ≤ ((k:ℝ)/t-X)^2+2*x/r := by
    have q : 0 ≤ (k:ℝ)/t := by positivity
    rw [div_eq_mul_inv] at gap
    rw [div_eq_mul_inv (2*x)]
    linarith only [mul_le_mul_of_nonneg_left gap hx,mul_nonneg q (sub_nonneg.mpr le),
      sq_nonneg (x-X)]
  apply le_trans (mul_le_mul_of_nonneg_left b hw)
  rw [← eq,mul_pow]
  unfold scaledError
  have f := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  rw [show a^2*x*(((k:ℝ)/t-x)^2/x) = a^2*((k:ℝ)/t-x)^2 by field_simp]
  apply f.trans; exact le_of_eq (by ring)

lemma raw_row {N R : ℕ} (np : 0 < (N:ℝ)) (rp : 0 < (R:ℝ))
    {x w : ℝ} (hx : 0 ≤ x) (xn : x < N) (hw : 0 ≤ w) :
    ∃ (y : Fin (R*N) → ℝ) (u : ℝ), (∑ i, y i) = (R*N:ℕ)*u ∧
      SSE y u ≤ R*w ∧ (SSE y u = 0 → w*x ≤ w/R) ∧
      ∀ (m : ℕ) (z : ℝ), selected y m z →
        w*g x ((m:ℝ)/N) ≤ ((N:ℝ)/R)*(SSE y z-SSE y u) + 2*w/R := by
  let k := ⌊(R:ℝ)*x⌋₊
  have kl : (k:ℝ) ≤ R*x := Nat.floor_le (by positivity)
  have ku : (R:ℝ)*x < k+1 := Nat.lt_floor_add_one _
  have kn : k ≤ R*N := by
    exact_mod_cast (show (k:ℝ) ≤ R*(N:ℝ) from kl.trans (mul_le_mul_of_nonneg_left xn.le rp.le))
  obtain ⟨S,_,es⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin (R*N)))) (n:=k) (by simpa using kn)
  let X := (k:ℝ)/R
  let a := Real.sqrt (w/x)
  let u := a*X/N
  let y := fun i => if i ∈ S then a else 0
  have ha : a^2 = w/x := Real.sq_sqrt (by positivity)
  have ex : (R:ℝ)*X = k := mul_div_cancel₀ _ rp.ne'
  have Xp : 0 ≤ X := by unfold X; positivity
  have le : X ≤ x := by unfold X; rw [div_le_iff₀ rp]; linarith
  have gap : x-X ≤ 1/(R:ℝ) := by rw [le_div_iff₀ rp]; linarith
  have xw : a^2*x ≤ w := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,mul_zero]; exact hw
    · rw [ha,div_mul_cancel₀ _ h.ne']
  have sum : (∑ i, y i) = (R*N:ℕ)*u := by
    simp only [y,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,es,Nat.cast_mul]
    unfold u; rw [← ex]; field_simp
  have s0 : SSE y 0 = (k:ℝ)*a^2 := by
    have e (i : Fin (R*N)) : (y i-0)^2 = if i ∈ S then a^2 else 0 := by
      unfold y; split <;> simp
    simp only [SSE,e,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,es]
  have se : SSE y u = R*(a^2*X)*(1-X/N) := by
    have a0 := sse_identity y sum 0
    rw [s0,← ex,Nat.cast_mul] at a0
    have eq : (R:ℝ)*X*a^2 = R*(a^2*X)*(1-X/N)+R*N*(0-u)^2 := by
      unfold u; field_simp; ring
    linarith only [a0,eq]
  refine ⟨y,u,sum,?_,?_,?_⟩
  · rw [se]
    have f := (mul_le_mul_of_nonneg_left le (sq_nonneg a)).trans xw
    exact le_trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
      (mul_le_mul_of_nonneg_left f rp.le)
  · intro zero
    have f : a^2*X = 0 := by
      have h : 0 < 1-X/N := sub_pos.mpr ((div_lt_one np).mpr (le.trans_lt xn))
      rw [se] at zero
      exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right h.ne')).resolve_left rp.ne'
    rcases hx.eq_or_lt with e|e
    · rw [← e,mul_zero]; positivity
    have g' : w*X = 0 := by
      rw [ha,div_mul_eq_mul_div] at f
      exact (div_eq_zero_iff.mp f).resolve_right e.ne'
    rw [div_eq_mul_inv] at gap ⊢
    linarith only [mul_le_mul_of_nonneg_left gap hw,g']
  intro m z hz
  obtain ⟨s,hs⟩ := hz
  let c := (univ.filter fun j => s j ∈ S).card
  have zc : z = (c:ℝ)*a/m := by
    simpa [y,← sum_filter,c] using hs
  have t : ((N:ℝ)/R)*(SSE y z-SSE y u) = (a*((c:ℝ)/((m:ℝ)/N)-X))^2 := by
    rw [sse_identity y sum z,add_sub_cancel_left,zc,Nat.cast_mul]
    unfold u
    by_cases e : m = 0
    · subst m; simp only [Nat.cast_zero,zero_div,div_zero]; field_simp; ring
    · have pm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
      field_simp
  rw [t]
  exact price_lower hx hw rp Xp le gap ha (by positivity) c
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d N R : ℕ}
set_option maxHeartbeats 900000

lemma scale_sum {x w : Fin d → ℝ} (hd : 0 < d)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (h : ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 →
      c ≤ ∑ i, w i*g (x i) (t i)) : c ≤ ∑ i, w i*x i := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have es : ∑ _i : Fin d, (1:ℝ)/d = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  apply le_trans (h (fun _ => 1/d) (fun _ => by positivity) es)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply le_trans ((g_min (hx i) (by positivity : (0:ℝ) ≤ 1/d)).2 ⟨0,rfl⟩)
  simp only [scaledError,Nat.cast_zero,zero_div]
  rcases (hx i).eq_or_lt with e|e
  · rw [← e]; norm_num
  apply le_of_eq; field_simp; ring

theorem raw_approx (hd : 0 < d) {x w : Fin d → ℝ} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (sw : (∑ i, w i) = 1)
    (h : ∀ t : Fin d → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 →
      c ≤ ∑ i, w i*g (x i) (t i))
    (np : 0 < (N:ℝ)) (xn : ∀ i, x i < N)
    (rp : 0 < (R:ℝ)) (cp : 2/(R:ℝ) < c) :
    (c-2/(R:ℝ))/N ∈ rawBounds d N := by
  choose y u hsum hvar hz hrow using fun i => raw_row np rp (hx i) (xn i) (hw i)
  let V := ∑ i, SSE (y i) (u i)
  have vupper : V ≤ R := by
    have tt := sum_le_sum (s:=univ) (fun i _ => hvar i)
    rwa [← mul_sum,sw,mul_one] at tt
  have vp : 0 < V := by
    by_contra! e
    have z (i : Fin d) : SSE (y i) (u i) = 0 := by
      have p (j : Fin d) : 0 ≤ SSE (y j) (u j) := sum_nonneg fun _ _ => sq_nonneg _
      exact le_antisymm ((single_le_sum (f:=fun j => SSE (y j) (u j))
        (fun j _ => p j) (mem_univ i)).trans e) (p i)
    have lo := (scale_sum hd hx hw h).trans (sum_le_sum (s:=univ) fun i _ => hz i (z i))
    simp only [div_eq_mul_inv,← sum_mul,sw,one_mul] at lo
    rw [div_eq_mul_inv] at cp
    linarith [inv_pos.mpr rp]
  have nr : 0 < R*N := Nat.mul_pos (by exact_mod_cast rp) (by exact_mod_cast np)
  refine ⟨fun _ => R*N,y,u,fun _ => nr,hsum,vp,?_⟩
  intro m z sm sel
  let U := ∑ i, SSE (y i) (z i)
  have st : ∑ i, (m i:ℝ)/N = 1 := by
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,sm,mul_inv_cancel₀ np.ne']
  have cost := (h (fun i => (m i:ℝ)/N) (fun _ => by positivity) st).trans
    (sum_le_sum (s:=univ) (fun i _ => hrow i (m i) (z i) (sel i)))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at cost
  have zz : ∑ i, 2*w i/R = 2/(R:ℝ) := by
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sw,mul_one]
  rw [zz] at cost
  change c ≤ (N:ℝ)/R*(U-V)+2/R at cost
  change (c-2/(R:ℝ))/N ≤ (U-V)/V
  rw [div_le_div_iff₀ np vp]
  have aux : (c-2/(R:ℝ))*R ≤ N*(U-V) := by
    rw [← le_div_iff₀ rp]
    rw [div_mul_eq_mul_div] at cost
    linarith
  linarith only [aux,mul_le_mul_of_nonneg_left vupper (sub_nonneg.mpr cp.le)]

theorem lower_eventually (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∃ z ∈ rawBounds d N, continuum d - ε < (N:ℝ)*z := by
  have hc : 1/2 ≤ continuum d := le_csSup (paper_bdd hd) (half_mem hd)
  let b := max (1/4) (continuum d - ε)
  have hb : b < continuum d := max_lt (by linarith) (by linarith)
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ex : ∃ c ∈ paperBounds d, b < c := by
    by_contra! e
    exact (not_le_of_gt hb) (csSup_le ⟨_,half_mem hd⟩ e)
  obtain ⟨c,⟨x,w,hx,hw,sw,h⟩,cb⟩ := ex
  obtain ⟨R,hr⟩ := exists_nat_gt (2/(c-b))
  have rp : 0 < (R:ℝ) := lt_trans (div_pos (by norm_num) (sub_pos.mpr cb)) hr
  have gap : 2/(R:ℝ) < c-b := by
    rw [div_lt_iff₀ rp]
    rw [div_lt_iff₀ (sub_pos.mpr cb)] at hr
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ i, x i)
  refine ⟨n,?_⟩
  intro N hN
  have nn : (n:ℝ) ≤ N := by exact_mod_cast hN
  have np : (0:ℝ) < N := lt_of_lt_of_le (lt_of_le_of_lt (sum_nonneg fun i _ => hx i) hn) nn
  have xn (i : Fin d) : x i < N :=
    lt_of_le_of_lt (single_le_sum (f:=x) (fun j _ => hx j) (mem_univ i)) (hn.trans_le nn)
  refine ⟨_,raw_approx hd hx hw sw h np xn rp (by linarith),?_⟩
  rw [mul_div_cancel₀ _ np.ne']
  have l : continuum d - ε ≤ b := le_max_right _ _
  linarith
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset Filter Topology

-- 对每个固定的正整数 d，原始数据问题有极限。
theorem limit_all {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N : ℕ => (N:ℝ)*worst d N) atTop (𝓝 (continuum d)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨n,hn⟩ := upper_eventually hd he
  obtain ⟨m,hm⟩ := lower_eventually hd he
  refine ⟨max 1 (max n m),?_⟩
  intro N hN
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨ub,hi⟩ := hn N (by omega)
  obtain ⟨z,hz,lo⟩ := hm N (by omega)
  have lower : continuum d - ε < (N:ℝ)*worst d N :=
    lo.trans_le (mul_le_mul_of_nonneg_left (le_csSup ub hz) np.le)
  have upper : (N:ℝ)*worst d N ≤ continuum d + ε/2 := by
    rw [mul_comm,← le_div_iff₀ np]
    apply csSup_le ⟨z,hz⟩
    intro b hb
    rw [le_div_iff₀ np,mul_comm]
    exact hi b hb
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem limit_eight {d : ℕ} (hd : 8 ≤ d) :
    Tendsto (fun N : ℕ => (N:ℝ)*worst d N) atTop (𝓝 (candidate d)) := by
  have h : continuum d = candidate d := (paper_max_eight hd).csSup_eq
  rw [← h]
  exact limit_all (by omega)

theorem limit_one :
    Tendsto (fun N : ℕ => (N:ℝ)*worst 1 N) atTop (𝓝 (1/2)) := by
  have h : continuum 1 = 1/2 := one_maximum.csSup_eq
  rw [← h]
  exact limit_all (by decide)
end GroupedSelection
end
#print axioms GroupedSelection.g_increase
#print axioms GroupedSelection.bounded_price
#print axioms GroupedSelection.high_price
#print axioms GroupedSelection.make_counts
#print axioms GroupedSelection.grid_transfer
#print axioms GroupedSelection.best_predictor
#print axioms GroupedSelection.raw_lower
#print axioms GroupedSelection.raw_estimate
#print axioms GroupedSelection.upper_eventually
#print axioms GroupedSelection.raw_row
#print axioms GroupedSelection.raw_approx
#print axioms GroupedSelection.lower_eventually
#print axioms GroupedSelection.limit_all
#print axioms GroupedSelection.limit_eight
#print axioms GroupedSelection.limit_one
