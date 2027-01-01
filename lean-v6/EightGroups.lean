import Base

noncomputable section
namespace GroupedSelection
set_option maxHeartbeats 900000

def cubic (q L y : ℝ) :=
  L*q*(1-q^2) - y*(1-y)*(2*q^2+y*(1-q^2))
def slopeC (q z : ℝ) :=
  (2*z-1)*(2*q^2+z*(1-q^2))-z*(1-z)*(1-q^2)
def certified (q L : ℝ) :=
  62/100 ≤ 4*L*q*(1-q^2)^2 ∧ ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ cubic q L y

lemma check_curve {q L z : ℝ} (hp : 0 ≤ 1-q^2)
    (ha : 1/4 ≤ (2*z-1)*(1-q^2)+2*q^2)
    (hb : (slopeC q z)^2 ≤ cubic q L z)
    (hc : 62/100 ≤ 4*L*q*(1-q^2)^2) : certified q L := by
  refine ⟨hc,?_⟩
  intro y hy _
  have t := mul_le_mul_of_nonneg_right ha (sq_nonneg (y-z))
  have u := mul_nonneg (mul_nonneg hy hp) (sq_nonneg (y-z))
  have v := sq_nonneg ((y-z)/2+slopeC q z)
  unfold cubic slopeC at *
  linarith only [t,u,v,hb]

lemma curve13 : certified (1/3) (5/8) := by
  apply check_curve (z:=63/100) <;> norm_num [slopeC,cubic]
lemma curve47 : certified (47/100) (5/8) := by
  apply check_curve (z:=60/100) <;> norm_num [slopeC,cubic]
lemma curve18 : certified (18/100) (93/100) := by
  apply check_curve (z:=655/1000) <;> norm_num [slopeC,cubic]
lemma curve185 : certified (185/1000) (9/10) := by
  apply check_curve (z:=655/1000) <;> norm_num [slopeC,cubic]
lemma curve52 (L : ℝ) (h : L = 9/10 ∨ L = 93/100) : certified (52/100) L := by
  rcases h with rfl|rfl <;> apply check_curve (z:=59/100) <;> norm_num [slopeC,cubic]

-- 两个判据关于参数 q 都在端点最难。
lemma curve_between {a b q L : ℝ} (ha : 0 < a) (hb : b ≤ 52/100) (hl : 0 < L)
    (lo : a ≤ q) (hi : q ≤ b) (h₁ : certified a L) (h₂ : certified b L) : certified q L := by
  rcases lo.eq_or_lt with e|e
  · rwa [← e]
  rcases hi.eq_or_lt with f|f
  · rwa [f]
  have qp := ha.trans e
  have bp := qp.trans f
  have c : 0 < (q-a)*(b-q)*(b-a) := by
    exact mul_pos (mul_pos (sub_pos.mpr e) (sub_pos.mpr f)) (sub_pos.mpr (e.trans f))
  constructor
  · have g : 0 ≤ 2*(a+b+q) - (a^3+b^3+q^3+a^2*b+a^2*q+b^2*a+b^2*q+q^2*a+q^2*b+a*b*q) := by
      have aa : a^2 ≤ 3/10 := by nlinarith
      have bb : b^2 ≤ 3/10 := by nlinarith
      have qq : q^2 ≤ 3/10 := by nlinarith
      have ab : a*b ≤ 3/10 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right aa ha.le,mul_le_mul_of_nonneg_right aa bp.le,
        mul_le_mul_of_nonneg_right aa qp.le,mul_le_mul_of_nonneg_right bb ha.le,
        mul_le_mul_of_nonneg_right bb bp.le,mul_le_mul_of_nonneg_right bb qp.le,
        mul_le_mul_of_nonneg_right qq ha.le,mul_le_mul_of_nonneg_right qq bp.le,
        mul_le_mul_of_nonneg_right qq qp.le,mul_le_mul_of_nonneg_right ab qp.le,ha,bp,qp]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (e.trans f))
    linarith only [mul_le_mul_of_nonneg_left h₁.1 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left h₂.1 (sub_nonneg.mpr lo),mul_nonneg (mul_pos hl c).le g]
  · intro y hy hy'
    have l := mul_nonneg (sub_nonneg.mpr hi) (h₁.2 y hy hy')
    have r := mul_nonneg (sub_nonneg.mpr lo) (h₂.2 y hy hy')
    have t : 0 ≤ L*(a+b+q)+y*(1-y)*(2-y) := by
      have : 0 ≤ 1-y := by linarith
      have : 0 ≤ 2-y := by linarith
      positivity
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (e.trans f))
    unfold cubic at *
    linarith only [l,r,mul_nonneg c.le t]

-- 低点已经落入无需缩小份额的区间。
lemma quartic_cap {z : ℝ} (_hz : 0 ≤ z) :
    z*(1-z)*(1+z)^2 ≤ 62/100 := by
  linarith only [sq_nonneg (z^2+z/2-73/100),sq_nonneg (z-9/14)]

def estimate (q L : ℝ) : Prop :=
  certified q L ∨ (18/100 ≤ q ∧ q ≤ 185/1000 ∧ L = 9/10)

lemma inner_bound {q L h g : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hh : 0 < h) (hg : 0 < g) (ht : h ≤ q) (hc : estimate q L)
    (short : ¬certified q L → h+g ≤ 18/100) :
    (h/(h+g))*(1-h/(h+g))*(1-q^2+2*q*(2*q+g-h)-h*g) ≤
      L*(1-q^2)*(2*q+g-h) := by
  let y := h/(h+g)
  let D := 1-q^2
  let A := 2*q+g-h
  have dp : 0 < D := by unfold D; nlinarith
  have ap : 0 < A := by unfold A; linarith
  have yp : 0 < y := by unfold y; positivity
  have yl : y ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have eq : y*(h+g) = h := div_mul_cancel₀ _ (by positivity)
  let r := y*(1-y)
  have rp : 0 ≤ r := mul_nonneg yp.le (sub_nonneg.mpr yl)
  have ru : r ≤ 1/4 := by unfold r; nlinarith [sq_nonneg (y-1/2)]
  change r*(D+2*q*A-h*g) ≤ L*D*A
  have save := mul_nonneg rp (mul_nonneg hh.le hg.le)
  by_cases c : certified q L
  · let z := max (1/2) y
    have zp : 0 ≤ z := le_trans yp.le (le_max_right _ _)
    have zl : z ≤ 1 := max_le (by norm_num) yl
    have rz : r ≤ z*(1-z) := by
      rcases le_total (1/2) y with e|e
      · unfold z; rw [max_eq_right e]
      · unfold z; rw [max_eq_left e]; linarith
    have za : q ≤ z*A := by
      rcases le_total (1/2) y with e|e
      · unfold z A; rw [max_eq_right e]
        linarith only [eq,mul_nonneg (show 0 ≤ 2*y-1 by linarith) (sub_nonneg.mpr ht)]
      · unfold z A; rw [max_eq_left e]; nlinarith only [eq,mul_le_mul_of_nonneg_right e (add_pos hh hg).le]
    have s := c.2 z zp zl
    unfold cubic at s
    have t : r*(2*q^2+z*D) ≤ L*q*D := by
      apply le_trans (mul_le_mul_of_nonneg_right rz (by positivity))
      unfold D; linarith only [s]
    apply le_of_mul_le_mul_left _ hq
    linarith only [mul_le_mul_of_nonneg_right t ap.le,
      mul_le_mul_of_nonneg_left za (mul_nonneg rp dp.le),mul_nonneg hq.le save]
  · obtain ⟨l,u,rfl⟩ := hc.resolve_left c
    have a1 : r ≤ 3/4*A := by
      unfold A
      rcases le_total y (1/2) with e|e
      · linarith only [l,ru,eq,mul_le_mul_of_nonneg_right e (add_pos hh hg).le]
      · have a : 54/100-36/100*y ≤ 2*q+g-h := by
          linarith only [l,eq,mul_le_mul_of_nonneg_left (short c) (show 0 ≤ 2*y-1 by linarith)]
        unfold r; nlinarith only [a,sq_nonneg (y-127/200)]
    have a2 : r*2*q ≤ 3/20*D := by unfold D; nlinarith only [u,l,mul_le_mul_of_nonneg_right ru hq.le]
    linarith only [mul_le_mul_of_nonneg_right a1 dp.le,mul_le_mul_of_nonneg_right a2 ap.le,save]

lemma cap_bound {q L h g : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hg : 0 < g) (hc : certified q L) :
    (h+g)*((q+g)^2-q^2) - g*(1-q^2)*(q+g)^2 ≤ L*(1-q^2)*(h+g)^2*(q+g)^2 := by
  let u := q+g
  let z := q/u
  have up : 0 < u := by unfold u; positivity
  have dp : 0 < 1-q^2 := by nlinarith
  have zp : 0 < z := by unfold z; positivity
  have e : z*u = q := div_mul_cancel₀ _ up.ne'
  have f := (quartic_cap zp.le).trans hc.1
  have b : (1-z^2)^2 ≤ 4*L*g*(1-q^2)^2 := by
    have eq : z*g = q*(1-z) := by unfold u at e; linarith
    apply le_of_mul_le_mul_left _ zp
    have hp : 0 ≤ 1-z := sub_nonneg.mpr ((div_le_one up).mpr (by unfold u; linarith))
    linarith only [mul_le_mul_of_nonneg_right f hp,congrArg (fun x => x*L*(1-q^2)^2) eq]
  have h1 : (h+g)*(1-z^2) - g*(1-q^2) ≤ L*(1-q^2)*(h+g)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hg dp)
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (h+g)),
      sq_nonneg ((h+g)*(1-z^2)-2*g*(1-q^2))]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  have t : (1-z^2)*u^2 = u^2-q^2 := by rw [sub_mul,one_mul,← mul_pow,e]
  change (h+g)*(u^2-q^2)-g*(1-q^2)*u^2 ≤ L*(1-q^2)*(h+g)^2*u^2
  rw [← t]; linarith only [h2]

def saving (s : ℝ) := 1-(max 0 (s-1))^2

lemma crossing {q L h g : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hh : 0 < h) (hg : 0 < g) (hc : estimate q L)
    (short : ¬certified q L → h+g ≤ 18/100) :
    (h-L*(h+g)^2)*(1-q^2)*(saving (1+q-h)-saving (1+q+g)) ≤
      (h+g)*(saving (1+q-h)-(1-q^2))*saving (1+q+g) := by
  unfold saving
  rw [max_eq_right (show 0 ≤ 1+q+g-1 by linarith)]
  by_cases a : h ≤ q
  · rw [max_eq_right (show 0 ≤ 1+q-h-1 by linarith)]
    have t := inner_bound hq hq' hh hg a hc short
    have eq : h/(h+g)*(1-h/(h+g))*(h+g)^2 = h*g := by field_simp; ring
    have b := mul_le_mul_of_nonneg_right t (sq_nonneg (h+g))
    rw [mul_right_comm _ _ ((h+g)^2),eq] at b
    linarith only [mul_le_mul_of_nonneg_right b (add_pos hh hg).le]
  · rw [max_eq_left (show 1+q-h-1 ≤ 0 by linarith)]
    have c : certified q L := by
      by_contra hn
      obtain ⟨l,_,_⟩ := hc.resolve_left hn
      linarith [short hn]
    linarith only [cap_bound (h:=h) hq hq' hg c]

lemma saving_lower {s q : ℝ} (hq : 0 < q) (hs : s ≤ 1+q) :
    1-q^2 ≤ saving s := by
  unfold saving
  have b : max 0 (s-1) ≤ q := max_le hq.le (by linarith)
  nlinarith [le_max_left (0:ℝ) (s-1)]

lemma secant {q L l r p : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (ord : l ≤ r) (budget : (1-p)*l+p*r+L*(r-l)^2 ≤ 1+q)
    (short : ¬certified q L → r-l ≤ 18/100) :
    0 < saving l ∧ 0 < saving r ∧
     (1-q^2)*((1-p)*saving r+p*saving l) ≤ saving l*saving r := by
  have lp : 0 ≤ L := by linarith
  have ls : l ≤ 1+q := by nlinarith [mul_nonneg lp (sq_nonneg (r-l))]
  have rs : r < 2 := by
    linarith only [budget,hq',mul_nonneg a (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_right hl (sq_nonneg (r-l)),sq_nonneg (r-l-4/5)]
  have dp : 0 < 1-q^2 := by nlinarith
  have low := saving_lower hq ls
  have high : 0 < saving r := by
    unfold saving
    rcases le_total 0 (r-1) with h|h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; norm_num
  refine ⟨by linarith,high,?_⟩
  by_cases hr : r ≤ 1+q
  · have v := saving_lower hq hr
    linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg a (dp.le.trans low)),
      mul_le_mul_of_nonneg_left low (mul_nonneg (sub_nonneg.mpr b) high.le)]
  have sl : l < 1+q := by
    have lt : 0 < r-l := by linarith
    linarith only [budget,mul_nonneg a lt.le,mul_pos (show 0 < L by linarith) (pow_pos lt 2)]
  have h : saving r ≤ 1-q^2 := by
    unfold saving
    rw [max_eq_right (show 0 ≤ r-1 by linarith)]
    nlinarith
  have ck := crossing (h:=1+q-l) (g:=r-(1+q)) hq (by linarith)
    (by linarith) (by linarith) hc (fun h => by linarith [short h])
  rw [show 1+q-(1+q-l) = l by ring,show 1+q+(r-(1+q)) = r by ring] at ck
  apply le_of_mul_le_mul_left _ (show 0 < r-l by linarith)
  linarith only [ck,mul_le_mul_of_nonneg_right budget (mul_nonneg dp.le (sub_nonneg.mpr (h.trans low)))]

lemma pick_order {q L l r p A B T : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (ord : l ≤ r) (budget : (1-p)*l+p*r+L*(r-l)^2 ≤ 1+q)
    (short : ¬certified q L → r-l ≤ 18/100)
    (ht : 0 ≤ T) (hy : T ≤ ((1-p)*A+p*B)*(1-q^2)) :
    T ≤ A*saving l ∨ T ≤ B*saving r := by
  obtain ⟨sl,sr,s⟩ := secant hq hq' hl hc a b ord budget short
  have d : 0 < 1-q^2 := by nlinarith
  by_contra! e
  have v : (1-p)*(A*saving l)*saving r+p*(B*saving r)*saving l <
      T*((1-p)*saving r+p*saving l) := by
    rcases a.eq_or_lt with g|g
    · rw [← g]; simpa using mul_lt_mul_of_pos_right e.1 sr
    linarith only [mul_lt_mul_of_pos_right e.2 (mul_pos g sl),
      mul_le_mul_of_nonneg_right e.1.le (mul_nonneg (sub_nonneg.mpr b) sr.le)]
  linarith only [mul_lt_mul_of_pos_left v d,mul_le_mul_of_nonneg_left s ht,
    mul_le_mul_of_nonneg_right hy (mul_pos sl sr).le]

lemma pick {q L l r p A B T : ℝ} (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L) (a : 0 ≤ p) (b : p ≤ 1)
    (budget : (1-p)*l+p*r+L*(r-l)^2 ≤ 1+q)
    (short : ¬certified q L → (r-l)^2 ≤ (18/100)^2)
    (ht : 0 ≤ T) (hy : T ≤ ((1-p)*A+p*B)*(1-q^2)) :
    T ≤ A*saving l ∨ T ≤ B*saving r := by
  rcases le_total l r with h|h
  · exact pick_order hq hq' hl hc a b h budget (fun n => by nlinarith only [short n]) ht hy
  exact (pick_order (p:=1-p) hq hq' hl hc (by linarith) (by linarith) h
    (by linarith only [budget]) (fun n => by nlinarith only [short n]) ht
    (A:=B) (B:=A) (by linarith only [hy])).symm
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}

def Twin (p u z : Fin d → ℝ) (D : ℝ) :=
  ∃ (a b : Fin d → ℝ) (t : ℝ), bit a ∧ bit b ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (1-t)*dot u a+t*dot u b = dot u p ∧
    dot z p ≤ (1-t)*dot z a+t*dot z b ∧ (dot u b-dot u a)^2 ≤ D

lemma twin_end {p u z r : Fin d → ℝ} {D : ℝ} (hb : box p)
    (hr : (dot u r)^2 ≤ D) (hs : ∀ i, r i ≠ 0 → i ∈ frac p)
    (i : Fin d) (hi : r i = 1)
    (last : ∀ q, box q → frac q ⊂ frac p → (mass r = 0 → mass q = mass p) → bit q) :
    Twin p u z D := by
  have hn : ∃ j, r j ≠ 0 := ⟨i,by simp [hi]⟩
  obtain ⟨x,hx,bx,fx⟩ := push hb hs hn
  obtain ⟨y,hy,by',fy⟩ := push (r:=-r) hb (by simpa using hs) (by simpa using hn)
  have tx := last _ bx fx (by unfold mass; intro h; rw [dot_move,h]; ring)
  have ty := last _ by' fy (by unfold mass; intro h; rw [dot_move,dot_neg,h]; ring)
  have a := bx i
  have b := by' i
  simp only [Pi.neg_apply,hi,mul_one,mul_neg] at a b
  have c : (x+y)^2 ≤ 1 := by nlinarith [show x+y ≤ 1 by linarith]
  refine ⟨_,_,x/(x+y),tx,ty,by positivity,(div_le_one (by positivity)).mpr (by linarith),?_,?_,?_⟩
  · rw [dot_move,dot_move,dot_neg]; field_simp; ring
  · rw [dot_move,dot_move,dot_neg]; apply le_of_eq; field_simp; ring
  · rw [dot_move,dot_move,dot_neg]
    linarith only [(mul_le_of_le_one_left (sq_nonneg (dot u r)) c).trans hr]

theorem round_two {p u z : Fin d → ℝ} {D : ℝ} (hp : box p)
    (hu : ∀ i, 0 < u i) (hd : 0 ≤ D) (fixed : Prop)
    (hm : fixed → ∃ k : ℕ, mass p = k)
    (free : ¬fixed → ∀ i ∈ frac p, (u i)^2 ≤ D)
    (pair : fixed → ∀ i j, (u i-u j)^2 ≤ D) :
    Twin p u z D := by
  suffices aux : ∀ n : ℕ, ∀ p : Fin d → ℝ, (frac p).card ≤ n → box p →
      (fixed → ∃ k : ℕ, mass p = k) →
      (¬fixed → ∀ i ∈ frac p, (u i)^2 ≤ D) → Twin p u z D from
    aux _ p le_rfl hp hm free
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hc hb hk fr
    have done : bit p → Twin p u z D :=
      fun h => ⟨p,p,0,h,h,le_rfl,zero_le_one,by simp,by simp,by simpa using hd⟩
    by_cases empty : (frac p).card = 0
    · apply done
      intro i
      have h : i ∉ frac p := by simp [card_eq_zero.mp empty]
      rw [partial_iff] at h
      have := hb i
      grind
    have step : ∀ r : Fin d → ℝ, (∀ i, r i ≠ 0 → i ∈ frac p) → (∃ i, r i ≠ 0) →
        (fixed → mass r = 0) → dot u r = 0 →
        Twin p u z D := by
      intro r hs hn hr he
      obtain ⟨a,ha,hf,hl,hm',he',_⟩ := improve hb u z hs hn
      obtain ⟨q,w,t,hq,hw,ht,ht',hu',hz,hD⟩ := ih _ (lt_of_lt_of_le (card_lt_card hf) hc) a le_rfl ha
        (fun h => by rw [hm' (hr h)]; exact hk h)
        (fun h i hi => fr h i (hf.1 hi))
      rw [he' he] at hu'
      exact ⟨q,w,t,hq,hw,ht,ht',hu',hl.trans hz,hD⟩
    by_cases one : (frac p).card ≤ 1
    · by_cases h : fixed
      · exact done (lone hb one (hk h))
      obtain ⟨i,hi⟩ := card_eq_one.mp (show (frac p).card = 1 by omega)
      apply twin_end (r:=unitAt i 1) hb
        (by simpa [dot_unit] using fr h i (by simp [hi])) (by simp [hi,unitAt]) i (by simp [unitAt])
      intro q hq hf _
      have hf' := card_eq_zero.mp (show (frac q).card = 0 by have := card_lt_card hf; omega)
      intro j
      have t : j ∉ frac q := by simp [hf']
      rw [partial_iff] at t
      have := hq j
      grind
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (lt_of_not_ge one)
    by_cases h : fixed
    · by_cases two : (frac p).card = 2 ∨ u i = u j
      · let r := unitAt i 1 + unitAt j (-1)
        have hs : ∀ l, r l ≠ 0 → l ∈ frac p := by
          intro l; simp [r,unitAt]; grind
        have hi' : r i = 1 := by simp [r,unitAt,Ne.symm hij]
        have hz : mass r = 0 := by simp [mass,r,dot_add,dot_unit]
        have he : dot u r = u i - u j := by simp [r,dot_add,dot_unit,sub_eq_add_neg]
        rcases two with t|t
        · apply twin_end (r:=r) hb (by rw [he]; exact pair h i j) hs i hi'
          intro q hq hf hm'
          have hf' := card_lt_card hf
          exact lone hq (by omega) (by rw [hm' hz]; exact hk h)
        · exact step r hs ⟨i,by simp [hi']⟩ (fun _ => hz) (by rw [he,t,sub_self])
      obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
        (s:={i,j}) (t:=frac p) (by rw [card_insert_of_notMem (by simp [hij]),card_singleton]; omega)
      simp at hl'
      apply step (unitAt i (u j-u l) + unitAt j (u l-u i) + unitAt l (u i-u j))
      · intro a; simp [unitAt]; grind
      · exact ⟨l,by simp [unitAt,Ne.symm hl'.1,Ne.symm hl'.2,sub_ne_zero.mpr (not_or.mp two).2]⟩
      · intro; simp only [mass,dot_add,dot_unit]; ring
      · simp only [dot_add,dot_unit]; ring
    · apply step (unitAt i (u j) + unitAt j (-u i))
      · intro a; simp [unitAt]; grind
      · exact ⟨i,by simp [unitAt,Ne.symm hij,ne_of_gt (hu j)]⟩
      · intro f; exact (h f).elim
      · simp only [dot_add,dot_unit]; ring
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 600000

def Plan (v y : Fin d → ℝ) (B : ℝ) :=
   ∃ (a : Fin d → ℝ) (s : ℝ), bit a ∧ 1 ≤ s ∧
     dot v a ≤ B*s ∧ target v y ≤ dot y a*(1-(s-1)^2)

theorem lottery {v y : Fin d → ℝ} {q L B D l : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hb : 0 < B) (hq : 0 < q) (hq' : q ≤ 52/100)
    (hl : 5/8 ≤ L) (hc : estimate q L)
    (hp : box (demand v l)) (he : 1 ≤ l*(1-q^2)) (hd : 0 ≤ D)
    (fixed : Prop) (hm : fixed → ∃ k : ℕ, mass (demand v l) = k)
    (free : ¬fixed → ∀ i ∈ frac (demand v l), (v i)^2 ≤ D)
    (pair : fixed → ∀ i j, (v i-v j)^2 ≤ D)
    (budget : L*D ≤ B*((1+q)*B-dot v (demand v l)))
    (short : ¬certified q L → D ≤ (18/100)^2*B^2) :
    Plan v y B := by
  let P := demand v l
  have ht : 0 ≤ target v y := sum_nonneg fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hv i).2)
  have eq : dot y P = l*target v y := by
    simp only [dot,P,demand,target,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  obtain ⟨a,b,p,ha,hb',pp,pu,ec,ey,ed⟩ := round_two (z:=y) hp (fun i => (hv i).1) hd fixed hm free pair
  let f := fun a => dot v a/B
  have ub : (1-p)*f a+p*f b+L*(f b-f a)^2 ≤ 1+q := by
    apply le_of_mul_le_mul_right _ (show 0 < B^2 by positivity)
    rw [show ((1-p)*f a+p*f b+L*(f b-f a)^2)*B^2 =
        ((1-p)*dot v a+p*dot v b)*B+L*(dot v b-dot v a)^2 by unfold f; field_simp,ec]
    linarith only [budget,mul_le_mul_of_nonneg_left ed (show 0 ≤ L by linarith)]
  have sh : ¬certified q L → (f b-f a)^2 ≤ (18/100)^2 := by
    intro n
    unfold f; rw [← sub_div,div_pow,div_le_iff₀ (by positivity)]
    exact ed.trans (short n)
  have price : target v y ≤ ((1-p)*dot y a+p*dot y b)*(1-q^2) := by
    change dot y P ≤ _ at ey
    rw [eq] at ey
    linarith only [mul_le_mul_of_nonneg_right ey (show 0 ≤ 1-q^2 by nlinarith only [hq,hq']),
      mul_le_mul_of_nonneg_right he ht]
  have ok (c : Fin d → ℝ) (h : bit c) (w : target v y ≤ dot y c*saving (f c)) :
      Plan v y B := by
    refine ⟨c,1+max 0 (f c-1),h,by linarith [le_max_left (0:ℝ) (f c-1)],?_,?_⟩
    · rw [mul_comm,← div_le_iff₀ hb]; change f c ≤ _
      linarith [le_max_right (0:ℝ) (f c-1)]
    · rw [add_sub_cancel_left]; exact w
  exact (pick hq hq' hl hc pp pu ub sh ht price).elim (ok a ha) (ok b hb')
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1200000
variable {d : ℕ}

def cut (d : ℕ) : ℝ := if d = 8 then 29/100 else 27/100
def margin (d : ℕ) : ℝ := if d = 8 then 105/1000 else 103/1000
def cv (K : ℝ) := 5/(9*K)
def offset (K D : ℝ) := 32/27*(K-27/128*D)
def checkBand (d : ℕ) (K : ℝ) :=
  let c := cv K
  let E := offset K d
  let r := (7:ℝ)/100
  let b := margin d
  27/128*(d:ℝ) ≤ K ∧ K ≤ 219/1000*d ∧
  1749/1000 ≤ K ∧ (d = 8 ∨ 19/10 ≤ K) ∧
  c ≤ 318/1000 ∧ c*(cut d)^2 ≤ E ∧
  4*(1-c)*((1/2-cut d)^2+E-c/4) ≥ c^2 ∧
  4*(1-c)*(2*r*d*b-((d:ℝ)-1)*r^2+E-c/4) ≥ (c+2*r)^2 ∧
  1515/1000*K*(1-cut d) ≤ d*(1/4-b^2)

-- 上一版已处理 d≥48，这里只需对余下的整数做有理数运算。
lemma band8 : checkBand 8 (candidate 8) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band9 : checkBand 9 (candidate 9) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band10 : checkBand 10 (candidate 10) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band11 : checkBand 11 (candidate 11) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band12 : checkBand 12 (candidate 12) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band13 : checkBand 13 (candidate 13) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band14 : checkBand 14 (candidate 14) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band15 : checkBand 15 (candidate 15) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band16 : checkBand 16 (candidate 16) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band17 : checkBand 17 (candidate 17) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band18 : checkBand 18 (candidate 18) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band19 : checkBand 19 (candidate 19) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band20 : checkBand 20 (candidate 20) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band21 : checkBand 21 (candidate 21) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band22 : checkBand 22 (candidate 22) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band23 : checkBand 23 (candidate 23) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band24 : checkBand 24 (candidate 24) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band25 : checkBand 25 (candidate 25) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band26 : checkBand 26 (candidate 26) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band27 : checkBand 27 (candidate 27) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band28 : checkBand 28 (candidate 28) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band29 : checkBand 29 (candidate 29) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band30 : checkBand 30 (candidate 30) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band31 : checkBand 31 (candidate 31) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band32 : checkBand 32 (candidate 32) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band33 : checkBand 33 (candidate 33) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band34 : checkBand 34 (candidate 34) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band35 : checkBand 35 (candidate 35) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band36 : checkBand 36 (candidate 36) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band37 : checkBand 37 (candidate 37) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band38 : checkBand 38 (candidate 38) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band39 : checkBand 39 (candidate 39) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band40 : checkBand 40 (candidate 40) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band41 : checkBand 41 (candidate 41) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band42 : checkBand 42 (candidate 42) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band43 : checkBand 43 (candidate 43) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band44 : checkBand 44 (candidate 44) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band45 : checkBand 45 (candidate 45) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band46 : checkBand 46 (candidate 46) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
lemma band47 : checkBand 47 (candidate 47) := by
  norm_num [checkBand,cut,margin,cv,offset,candidate,switch,index]
theorem band {d : ℕ} (h : 8 ≤ d) (t : d < 48) : checkBand d (candidate d) := by
  have cases : d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30 ∨ d=31 ∨ d=32 ∨ d=33 ∨ d=34 ∨ d=35 ∨ d=36 ∨ d=37 ∨ d=38 ∨ d=39 ∨ d=40 ∨ d=41 ∨ d=42 ∨ d=43 ∨ d=44 ∨ d=45 ∨ d=46 ∨ d=47 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31
  · exact band32
  · exact band33
  · exact band34
  · exact band35
  · exact band36
  · exact band37
  · exact band38
  · exact band39
  · exact band40
  · exact band41
  · exact band42
  · exact band43
  · exact band44
  · exact band45
  · exact band46
  · exact band47
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 600000

def erased (v : Fin d → ℝ) := univ.filter (fun i => v i = 1)
def remain (K : ℝ) (v : Fin d → ℝ) := K - (erased v).card/9

lemma reserve_bound {K : ℝ} (x : Fin d → ℝ) :
    (∑ i, reserve K (x i)) + remain K (cost K ∘ x) ≤ K := by
  let v := cost K ∘ x
  have h : (∑ i, reserve K (x i)) ≤ ∑ i, if v i = 1 then (1:ℝ)/9 else 0 := by
    apply sum_le_sum
    intro i _
    unfold reserve
    split
    · next he =>
      have eq : v i = 1 := if_neg (fun g => (not_lt.mpr g.2) he.2)
      rw [if_pos eq]; exact he.2.le
    · split <;> norm_num
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h
  change (∑ i, reserve K (x i)) ≤ ((erased v).card:ℝ)*(1/9) at h
  change (∑ i, reserve K (x i)) + (K- (erased v).card/9) ≤ K
  linarith

lemma spread_rest (v : Fin d → ℝ) (i : Fin d) (hi : v i ≠ 1) :
    (erased v).card/4+(v i-1/2)^2 ≤ spread v (1/2) := by
  let S := erased v
  have h : i ∉ S := by simp [S,erased,hi]
  have s : ∑ j ∈ S, (v j-1/2)^2 = (S.card:ℝ)/4 := by
    calc
      _ = ∑ _j ∈ S, (1:ℝ)/4 := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]; norm_num
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have e := sum_le_sum_of_subset_of_nonneg (f:=fun j => (v j-1/2)^2)
    (subset_univ (insert i S)) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert h,s,add_comm] at e
  exact e

lemma slack_sufficient {b a B G x : ℝ} (hb : b ≤ B) (ha : a+9/8*(x-1/2)^2 ≤ G)
    (pb : 5/8 < b*9/8) (pa : 0 ≤ a)
    (check : (b*9/8)^2 ≤ 4*(b*9/8-5/8)*(b*a+b*9/32)) :
    5/8*x^2 ≤ B*G := by
  have bp : 0 ≤ b := by linarith
  have gp : 0 ≤ G := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hb gp)
  apply le_trans _ (mul_le_mul_of_nonneg_left ha bp)
  apply le_of_mul_le_mul_left _ (show 0 < b*9/8-5/8 by linarith)
  linarith only [check,sq_nonneg (2*(b*9/8-5/8)*x-b*9/8)]

lemma erased_slack {d m : ℕ} {K V x : ℝ} (hd : 8 ≤ d) (hm : 1 ≤ m) (hm' : m ≤ d)
    (hk : 27/128*(d:ℝ) ≤ K) (hk' : 1749/1000 ≤ K) (hx : 0 < x) (hu : x ≤ 1)
    (hs : m/4+(x-1/2)^2 ≤ V) :
    let B := K-m/9
    5/8*x^2 ≤ B*((1+1/3)*B-9/8*((d:ℝ)/4-V)) := by
  have d8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have md : (m:ℝ) ≤ d := by exact_mod_cast hm'
  dsimp only
  by_cases h : m = 1
  · subst m; rw [Nat.cast_one] at hs ⊢
    by_cases g : d = 8
    · subst d; norm_num at ⊢
      apply slack_sufficient (b:=163/100) (a:=21/100) <;> norm_num <;> linarith
    · have d9 : (9:ℝ) ≤ d := by exact_mod_cast (show 9 ≤ d by omega)
      apply slack_sufficient (b:=178/100) (a:=133/1000) <;> norm_num <;> linarith
  by_cases h' : m ≤ 5
  · have m2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have m5 : (m:ℝ) ≤ 5 := by exact_mod_cast h'
    apply slack_sufficient (b:=119/100) (a:=266/1000) <;> norm_num <;> linarith
  have m6 : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have u : 798/1000 ≤ K-(m:ℝ)/9 := by linarith
  have v : 798/1000 ≤ (1+1/3)*(K-(m:ℝ)/9)-9/8*((d:ℝ)/4-V) := by
    linarith [sq_nonneg (x-1/2)]
  nlinarith only [u,v,hx,hu]
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 800000

lemma sq_pair (v : Fin d → ℝ) (b : ℝ) {i j : Fin d} (h : i ≠ j) :
    (v i-b)^2+(v j-b)^2 ≤ spread v b := by
  have t := sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=univ)
    (f:=fun l => (v l-b)^2) (subset_univ _) (fun _ _ _ => sq_nonneg _)
  simpa [spread,h] using t

lemma shifted (v : Fin d → ℝ) {b : ℝ} (hb : (∑ i, v i) = d*b) (j : Fin d) (r : ℝ) :
    (v j-1/2)^2+2*r*(d*(b-1/2)-(v j-1/2))-((d:ℝ)-1)*r^2 ≤ spread v (1/2) := by
  have h := member_spread v (1/2+r) j
  rw [spread_eq,hb] at h ⊢
  linarith only [h]

lemma discr_bound {c z a b : ℝ} (hc : c < 1) (h : a^2 ≤ 4*(1-c)*b) :
    0 ≤ (1-c)*z^2-a*z+b := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hc)
  linarith only [sq_nonneg (2*(1-c)*z-a),h]

theorem narrow {v : Fin d → ℝ} {K : ℝ} (hd : 8 ≤ d) (hn : checkBand d K)
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1)
    (j : Fin d) (bad : K*((1+1/3)*K-9/8*((d:ℝ)/4-spread v (1/2))) < 5/8*(v j)^2) :
    ∃ b : ℝ, 395/1000 ≤ b ∧ b ≤ 605/1000 ∧ (∑ i, v i) = d*b ∧
      spread v b ≤ 318/1000 ∧ (∀ i, cut d ≤ v i) ∧
      1515/1000*K*(1-cut d) ≤ d*(b*(1-b)) := by
  let c := cv K
  let E := offset K d
  let r := (7:ℝ)/100
  let a := margin d
  let V := spread v (1/2)
  let z := v j-1/2
  obtain ⟨_,_,hk,_,hc,he,hcut,hmean,hl⟩ := hn
  have kp : 0 < K := by linarith
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have cp : 0 ≤ c := by unfold c cv; positivity
  change c ≤ 318/1000 at hc
  have c1 : c < 1 := by linarith
  have err : V+E < c*(v j)^2 := by
    apply lt_of_mul_lt_mul_left _ kp.le
    have cc : K*c = 5/9 := by unfold c cv; field_simp
    rw [← mul_assoc,cc]; unfold V E offset; linarith only [bad]
  have small : V ≤ 318/1000 := by
    have u : (v j)^2 ≤ 1 := by nlinarith [(hv j).1,(hv j).2]
    change c*(cut d)^2 ≤ E at he
    linarith only [err,hc,he,mul_nonneg cp (sq_nonneg (cut d)),mul_le_mul_of_nonneg_left u cp]
  have vi (i : Fin d) : cut d ≤ v i := by
    by_contra! t
    by_cases h : i = j
    · subst i
      have v2 : (v j)^2 ≤ (cut d)^2 := by nlinarith [(hv j).1]
      change c*(cut d)^2 ≤ E at he
      have vv : 0 ≤ V := spread_nonneg _ _
      linarith only [err,he,vv,mul_le_mul_of_nonneg_left v2 cp]
    have g := sq_pair v (1/2) h
    have ca : cut d ≤ 1/2 := by unfold cut; split <;> norm_num
    have h2 : (1/2-cut d)^2 ≤ (v i-1/2)^2 := by nlinarith only [ca,t]
    have f := discr_bound (z:=z) (a:=c) (b:=(1/2-cut d)^2+E-c/4) c1 hcut
    unfold z at f
    unfold V at err
    linarith only [err,f,g,h2]
  let b := (∑ i, v i)/(d:ℝ)
  have eq : (∑ i, v i) = d*b := (mul_div_cancel₀ _ dp.ne').symm
  have bounds (s : ℝ) (hs : s = r ∨ s = -r) : s*(b-1/2) ≤ r*a := by
    have h2 : (c+2*s)^2 ≤ (c+2*r)^2 := by
      rcases hs with h|h
      · rw [h]
      · rw [h]; unfold r; linarith
    have f := discr_bound (z:=z) (a:=c+2*s)
      (b:=2*r*d*a-((d:ℝ)-1)*r^2+E-c/4) c1 (h2.trans hmean)
    have g := shifted v eq j s
    rw [show s^2 = r^2 by rcases hs with h|h <;> simp [h]] at g
    apply le_of_mul_le_mul_left _ dp
    unfold z at f; unfold V at err
    linarith only [f,g,err]
  have lo : -a ≤ b-1/2 := by
    have l := bounds (-r) (Or.inr rfl)
    unfold r at l; linarith
  have hi : b-1/2 ≤ a := by
    have l := bounds r (Or.inl rfl)
    unfold r at l; linarith
  have aa : a ≤ 105/1000 := by unfold a margin; split <;> norm_num
  refine ⟨b,by linarith,by linarith,eq,?_,vi,?_⟩
  · apply le_trans _ small
    unfold V
    rw [spread_eq,spread_eq,eq]
    linarith only [mul_nonneg dp.le (sq_nonneg (b-1/2))]
  · exact hl.trans (mul_le_mul_of_nonneg_left (show 1/4-a^2 ≤ b*(1-b) by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]) dp.le)
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 800000
lemma mid_branch (hd : 4 ≤ d) {x : ℝ} (hx : 27/10 ≤ x) (hxd : 4*x ≤ 3*(d:ℝ)) :
    ∃ k : ℕ, 118/100*x ≤ k ∧ (k:ℝ) ≤ 1515/1000*x ∧ (k = 4 ∨ 1185/1000*x ≤ k) ∧
      branch d x k ≤ x * (d * candidate d) := by
  have hd' : (0:ℝ) < d := by positivity
  let P := fun i => 2 ≤ i ∧ x ≤ switch i
  have pd : P d := ⟨by omega,by linarith [(switch_spec (show 2 ≤ d by omega)).2.2.1]⟩
  have ex : ∃ i, P i := ⟨d,pd⟩
  let k := Nat.find ex
  have hp : P k := Nat.find_spec ex
  obtain ⟨hk,hxk⟩ := hp
  have hkk : 4 ≤ k := by
    by_contra! e
    have : k = 2 ∨ k = 3 := by omega
    rcases this with t|t <;> rw [t] at hxk <;> norm_num [switch] at hxk <;> linarith
  have hprev : 2 ≤ k-1 := by omega
  have hu : switch (k-1) ≤ x := le_of_not_ge fun h =>
    Nat.find_min ex (show k-1 < k by omega) ⟨hprev,h⟩
  have he : ((k-1:ℕ):ℝ)+1=k := by exact_mod_cast (show k-1+1=k by omega)
  have b : (4:ℝ) ≤ k := by exact_mod_cast hkk
  have up : 118/100*switch k ≤ k := by
    unfold switch; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith only [b]
  have low : (k:ℝ) ≤ 1515/1000*switch (k-1) := by
    rw [← he]
    unfold switch; rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [show (3:ℝ) ≤ ((k-1:ℕ):ℝ) by linarith]
  refine ⟨k,by linarith,by linarith,?_,?_⟩
  · by_cases g : k = 4
    · exact Or.inl g
    have f : (5:ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    right
    apply le_trans (mul_le_mul_of_nonneg_left hxk (by norm_num : (0:ℝ) ≤ 1185/1000))
    unfold switch; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith only [f]
  rw [candidate_times hd]
  refine interpolate hd'.le hu hxk ?_ (endpoint hd hk)
  have tie := branch_gap (d:ℝ) hprev (k:ℝ)
  rw [show (k:ℝ)-((k-1:ℕ):ℝ)-1 = 0 by linarith, mul_zero, zero_mul] at tie
  rw [sub_eq_zero.mp tie]
  exact endpoint hd hprev

lemma mid_parameters (hd : 8 ≤ d) (hn : checkBand d (candidate d)) {b : ℝ}
    (hb : 395/1000 ≤ b) (hb' : b ≤ 605/1000)
    (hi' : 1515/1000*candidate d*(1-cut d) ≤ d*(b*(1-b))) :
    ∃ q l : ℝ, 18/100 ≤ q ∧ q ≤ 52/100 ∧ 1 ≤ l*(1-q^2) ∧
      1 ≤ l ∧ l*(1-cut d) ≤ 1 ∧ (∃ k : ℕ, l*d*(1-b) = k) ∧
      l*d*b*(1-b) = (1+q)*candidate d ∧ (185/1000 ≤ q ∨ 4*b = (1+q)*candidate d) := by
  let K := candidate d
  let x := K/b
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  obtain ⟨_,hi,lo,_⟩ := hn
  have bp : 0 < b := by linarith
  have bp' : 0 < 1-b := by linarith
  have hx : 27/10 ≤ x := by unfold x K; rw [le_div_iff₀ bp]; linarith
  have hxd : 4*x ≤ 3*(d:ℝ) := by
    unfold x K; rw [← mul_div_assoc,div_le_iff₀ bp]
    nlinarith
  obtain ⟨k,kl,ku,hk4,kb⟩ := mid_branch (by omega) hx hxd
  let q := (k:ℝ)/x-1
  let l := (k:ℝ)/(d*(1-b))
  have xp : 0 < x := by linarith
  have eq : (1+q)*x = k := by unfold q; field_simp; ring
  have el : l*d*(1-b) = k := by unfold l; field_simp
  have xb : x*b = K := div_mul_cancel₀ _ bp.ne'
  have link : l*d*b*(1-b) = (1+q)*K := by
    rw [← xb]; linarith only [congrArg (fun u => u*b) el,congrArg (fun u => u*b) eq]
  have eq' : branch d x k = d*x^2-(k:ℝ)*(1-q^2)*x^2 := by
    unfold branch q; field_simp; ring
  rw [eq',show candidate d = x*b from xb.symm] at kb
  have hk : d*(1-b) ≤ (k:ℝ)*(1-q^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < x^2 by positivity)
    linarith only [kb]
  have h1 : 1 ≤ l*(1-q^2) := by
    apply le_of_mul_le_mul_right _ (mul_pos dp bp')
    linarith only [hk,congrArg (fun u => u*(1-q^2)) el]
  have lp : 0 ≤ l := by unfold l; positivity
  have qh : 1+q ≤ 1515/1000 := by nlinarith only [eq,ku,xp]
  refine ⟨q,l,by nlinarith only [eq,kl,xp],by linarith only [qh],h1,
    by linarith only [h1,mul_nonneg lp (sq_nonneg q)],?_,⟨k,el⟩,link,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos (mul_pos dp bp) bp')
    have ca : 0 ≤ 1-cut d := by unfold cut; split <;> norm_num
    have kp : 0 ≤ K := by rw [← xb]; positivity
    change 1515/1000*K*(1-cut d) ≤ _ at hi'
    linarith only [congrArg (fun u => u*(1-cut d)) link,hi',
      mul_le_mul_of_nonneg_right qh (mul_nonneg kp ca)]
  · rcases hk4 with h|h
    · right; rw [← link,mul_right_comm _ b (1-b),el,h]; norm_num
    · left; nlinarith only [h,xp,eq]
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 900000

lemma fixed_plan {v y : Fin d → ℝ} {K b l L q : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (lower : ∀ i, cut d ≤ v i) (sum : (∑ i, v i) = d*b)
    (kp : 0 < K) (lp : 0 ≤ l) (cap : l*(1-cut d) ≤ 1)
    (hm : ∃ k : ℕ, l*d*(1-b) = k)
    (hq : 0 < q) (hq' : q ≤ 52/100) (he : 1 ≤ l*(1-q^2))
    (hl : 5/8 ≤ L) (hc : estimate q L)
    (slack : 2*L*spread v b ≤ K*((1+q)*K-l*d*b*(1-b)+l*spread v b))
    (short : ¬certified q L → 2*spread v b ≤ (18/100)^2*K^2) :
    Plan v y K := by
  have hp : box (demand v l) := by
    intro i; unfold demand
    exact ⟨mul_nonneg lp (sub_nonneg.mpr (hv i).2),
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (lower i) _) lp).trans cap⟩
  have wp := spread_nonneg v b
  apply lottery (D:=2*spread v b) hv hy kp hq hq' hl hc hp he (by positivity) True
  · intro _
    obtain ⟨k,ek⟩ := hm
    refine ⟨k,?_⟩
    simp only [mass,dot,demand,one_mul,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum]
    linarith only [ek]
  · intro n; exact (n trivial).elim
  · intro _ i j
    by_cases h : i = j
    · rw [h,sub_self]; nlinarith
    nlinarith only [sq_pair v b h,sq_nonneg (v i+v j-2*b)]
  · rw [demand_eq v b,sum]; linarith only [slack]
  · exact short

lemma eight_last {v y : Fin 8 → ℝ} {K b : ℝ}
    (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (lower : ∀ i, cut 8 ≤ v i) (sum : (∑ i, v i) = (8:ℝ)*b)
    (hk : 1749/1000 ≤ K) (hk' : K ≤ 175/100)
    (hb : 118/100*K ≤ 4*b) (hb' : 4*b ≤ 1185/1000*K) (hw : 45/1000 ≤ spread v b) :
    Plan v y K := by
  let l := 5/(8*(1-b))
  have pb : 0 < 1-b := by linarith
  have el : l*8*(1-b) = 5 := by unfold l; field_simp
  have ll : 129/100 ≤ l := by unfold l; rw [le_div_iff₀ (by positivity)]; linarith
  have lu : l ≤ 131/100 := by unfold l; rw [div_le_iff₀ (by positivity)]; linarith
  have mass' : ∃ k : ℕ, l*(8:ℕ)*(1-b) = k := ⟨5,by norm_num; exact el⟩
  apply fixed_plan (l:=l) (L:=5/8) (q:=47/100) hv hy lower (by simpa using sum)
    (by linarith) (by linarith) (by norm_num [cut]; linarith) mass'
    (by norm_num) (by norm_num) (by linarith) le_rfl (Or.inl curve47)
  · norm_num only [Nat.cast_ofNat]
    have rw5 : l*8*b*(1-b) = 5*b := by linarith only [congrArg (fun t => t*b) el]
    rw [rw5]
    have h1 : 129/100*(1749/1000) ≤ K*l := by nlinarith only [hk,ll]
    have h2 : 0 ≤ 1185/1000*K-4*b := by linarith
    have sq : K^2 ≤ (175/100:ℝ)^2 := by nlinarith only [hk,hk']
    linarith only [mul_nonneg (show 0 ≤ K by linarith) h2,sq,hw,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ spread v b by linarith)]
  · intro n; exact (n curve47).elim

theorem second_plan (hd : 8 ≤ d) (hn : checkBand d (candidate d))
    {v y : Fin d → ℝ} (hv : ∀ i, 0 < v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (j : Fin d) (bad : candidate d*((1+1/3)*candidate d-9/8*((d:ℝ)/4-spread v (1/2))) <
      5/8*(v j)^2) : Plan v y (candidate d) := by
  obtain ⟨b,hb,hb',sum,_,lower,lim⟩ := narrow hd hn hv j bad
  obtain ⟨q,l,ql,qu,he,lp,cap,hm,link,alt⟩ := mid_parameters hd hn hb hb' lim
  have k := hn.2.2.1
  have kp : 0 < candidate d := by linarith
  have qp : 0 < q := by linarith
  have wp := spread_nonneg v b
  have basecase (L : ℝ) (hl : 5/8 ≤ L) (hc : estimate q L)
      (hkl : 2*L ≤ candidate d*l)
      (short : ¬certified q L → 2*spread v b ≤ (18/100)^2*(candidate d)^2) :
      Plan v y (candidate d) := by
    apply fixed_plan hv hy lower sum kp (show 0 ≤ l by linarith) cap hm qp qu he hl hc _ short
    rw [link]
    linarith only [mul_le_mul_of_nonneg_right hkl wp]
  by_cases t : d = 8
  · have ll : 1033/1000 ≤ l := by
      have f : (18/100:ℝ)^2 ≤ q^2 := by nlinarith only [ql]
      linarith only [he,mul_le_mul_of_nonneg_left f (show 0 ≤ l by linarith)]
    have hk : 2*(9/10) ≤ candidate d*l := by nlinarith only [k,ll]
    by_cases e : 185/1000 ≤ q
    · have c := curve_between (by norm_num) (by norm_num) (by norm_num) e qu
        curve185 (curve52 _ (Or.inl rfl))
      exact basecase _ (by norm_num) (Or.inl c) hk (fun n => (n c).elim)
    by_cases w : spread v b ≤ 45/1000
    · exact basecase _ (by norm_num) (Or.inr ⟨ql,le_of_not_ge e,rfl⟩) hk
        (fun _ => by nlinarith only [k,w])
    have f := alt.resolve_left e
    subst d
    apply eight_last (K:=candidate 8) hv hy lower (by simpa using sum) k
      (by norm_num [candidate,index,switch]) _ _ (le_of_not_ge w)
    · linarith only [f,mul_le_mul_of_nonneg_right ql kp.le]
    · linarith only [f,mul_le_mul_of_nonneg_right (le_of_not_ge e) kp.le]
  · have h19 := hn.2.2.2.1.resolve_left t
    have c := curve_between (by norm_num) (by norm_num) (by norm_num) ql qu
      curve18 (curve52 _ (Or.inr rfl))
    exact basecase _ (by norm_num) (Or.inl c) (by nlinarith only [h19,lp]) (fun n => (n c).elim)
end GroupedSelection
end

noncomputable section
namespace GroupedSelection
open Finset
variable {d : ℕ}
set_option maxHeartbeats 900000

lemma erased_mass (v : Fin d → ℝ) : (erased v).card/4 ≤ spread v (1/2) := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => (v j-1/2)^2)
    (subset_univ (erased v)) (fun _ _ _ => sq_nonneg _)
  apply le_trans _ h
  have e : (∑ j ∈ erased v, (v j-1/2)^2) = ∑ _j ∈ erased v, (1:ℝ)/4 := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]; norm_num
  rw [e,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem middle_plan (hd : 8 ≤ d) (ht : d < 48) {v y : Fin d → ℝ}
    (hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1) (hy : ∀ i, 0 ≤ y i) :
    Plan v y (remain (candidate d) v) := by
  have hn := band hd ht
  let K := candidate d
  let B := remain K v
  let G := (1+1/3)*B-9/8*((d:ℝ)/4-spread v (1/2))
  have m : (erased v).card ≤ d := by simpa using card_le_univ (erased v)
  have md : ((erased v).card:ℝ) ≤ d := by exact_mod_cast m
  have pd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hk : 27/128*(d:ℝ) ≤ K := hn.1
  have bp : 0 < B := by unfold B remain; linarith
  have gp : 0 ≤ G := by unfold G B remain; linarith only [hk,erased_mass v,show (0:ℝ) ≤ (erased v).card by positivity]
  have hpos : ∀ i, 0 < v i ∧ v i ≤ 1 := fun i => ⟨by linarith [(hv i).1],(hv i).2⟩
  by_cases good : ∀ i ∈ frac (demand v (9/8)), 5/8*(v i)^2 ≤ B*G
  · let D := 8/5*(B*G)
    have hp : box (demand v (9/8)) := by
      intro i; unfold demand; constructor <;> linarith [(hv i).1,(hv i).2]
    apply lottery (D:=D) hpos hy bp (q:=1/3) (L:=5/8) (by norm_num) (by norm_num)
      le_rfl (Or.inl curve13) hp (by norm_num) (by unfold D; positivity) False
    · intro h; contradiction
    · intro _ i hi; unfold D; linarith only [good i hi]
    · intro h; contradiction
    · rw [demand_eq v (1/2)]
      unfold D G; exact le_of_eq (by ring)
    · intro n; exact (n curve13).elim
  push Not at good
  obtain ⟨i,hi,fail⟩ := good
  have ne : v i ≠ 1 := by
    intro he
    have g := (partial_iff.mp hi).1
    simp [demand,he] at g
  by_cases z : (erased v).card = 0
  · have e : B = K := by unfold B remain; simp [z]
    unfold G at fail
    rw [e] at fail
    change Plan v y B
    rw [e]
    exact second_plan hd hn hpos hy i fail
  exact (not_lt_of_ge (erased_slack hd (Nat.one_le_iff_ne_zero.mpr z) m hk hn.2.2.1
    (hpos i).1 (hpos i).2 (spread_rest v i ne)) fail).elim

theorem middle_upper (hd : 8 ≤ d) (hlt : d < 48) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧ generalLoss x w t k ≤ candidate d := by
  let K := candidate d
  have hk : 0 < K := by
    unfold K; linarith [(band hd hlt).2.2.1]
  let v := cost K ∘ x
  let y := fun i => gain K (x i) (w i)
  have hv : ∀ i, 1/9 ≤ v i ∧ v i ≤ 1 := fun _ => costs hk
  have hy : ∀ i, 0 ≤ y i := by
    intro i; unfold y gain; split
    · exact mul_nonneg (hw i) (hx i)
    · exact le_rfl
  obtain ⟨a,s,ha,h1,hb,hg⟩ := middle_plan hd hlt hv hy
  choose t k ht ht' hL using fun i => choose_one hk (hx i) (hw i) (ha i) h1
  refine ⟨t,k,⟨ht,?_⟩,?_⟩
  · have sp : 0 < s := by linarith
    apply le_of_mul_le_mul_left _ (mul_pos hk sp)
    have h := sum_le_sum (s:=univ) (fun i _ => ht' i)
    rw [← mul_sum,sum_add_distrib,← sum_mul] at h
    change K*s*(∑ i, t i) ≤ (∑ i, reserve K (x i))*s + dot v a at h
    change dot v a ≤ remain K v*s at hb
    have hr : (∑ i, reserve K (x i)) + remain K v ≤ K := reserve_bound x
    linarith only [h,hb,mul_le_mul_of_nonneg_right hr sp.le]
  · have h := sum_le_sum (s:=univ) (fun i _ => hL i)
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hsum,← sum_mul] at h
    change generalLoss x w t k ≤ 1*K + target v y - dot y a*(1-(s-1)^2) at h
    change generalLoss x w t k ≤ K
    linarith only [h,hg]


theorem different_eight (hd : 8 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ (t : Fin d → ℝ) (k : Fin d → ℕ), feasible t ∧ generalLoss x w t k ≤ candidate d := by
  rcases lt_or_ge d 48 with h|h
  · exact middle_upper hd h x w hx hw hsum
  exact different_upper h x w hx hw hsum

theorem general_eight (hd : 8 ≤ d) :
    IsGreatest (generalBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (common_maximum (d:=d) (by omega)).1
    refine ⟨fun _ => x,w,fun _ => hx.le,hw,hs,?_⟩
    intro t k ht
    apply h
    exact ⟨t,k,ht,by simp only [generalLoss,div_eq_mul_inv,sum_mul]⟩
  · intro b hb
    obtain ⟨x,w,hx,hw,hs,h⟩ := hb
    obtain ⟨t,k,ht,hk⟩ := different_eight hd x w hx hw hs
    exact (h t k ht).trans hk

theorem full_eight (hd : 8 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    completed x w (candidate d) := by
  obtain ⟨t,k,ht,hl⟩ := different_eight hd x w hx hw hsum
  obtain ⟨u,m,hu,he,hb⟩ := fill_budget (k:=k) (by omega) hx hw hsum ht
  refine ⟨u,m,hu,he,hb.trans (max_le hl ?_)⟩
  rcases lt_or_ge d 48 with h|h
  · linarith [(band hd h).2.2.1]
  have g : (48:ℝ) ≤ d := by exact_mod_cast h
  linarith [(Kbounds (d:=d) (by omega)).1]


theorem full_max_eight (hd : 8 ≤ d) :
    IsGreatest (fullBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (general_eight hd).1
    exact ⟨x,w,hx,hw,hs,fun t k hp he => h t k ⟨hp,he.le⟩⟩
  · rintro b ⟨x,w,hx,hw,hs,h⟩
    obtain ⟨t,k,hp,he,hl⟩ := full_eight hd x w hx hw hs
    exact (h t k hp he).trans hl

theorem paper_eight (hd : 8 ≤ d) (x w : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      (∑ i, w i*g (x i) (t i)) ≤ candidate d := by
  obtain ⟨t,k,ht,hs,hl⟩ := full_eight hd x w hx hw hsum
  refine ⟨t,ht,hs,le_trans ?_ hl⟩
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((g_min (hx i) (ht i)).2 ⟨k i,rfl⟩) (hw i)

theorem paper_max_eight (hd : 8 ≤ d) :
    IsGreatest (paperBounds d) (candidate d) := by
  constructor
  · obtain ⟨x,w,hx,hw,hs,h⟩ := (full_max_eight hd).1
    refine ⟨x,w,hx,hw,hs,?_⟩
    intro t hp he
    choose k hk using fun i => (g_min (hx i) (hp i)).1
    apply le_trans (h t k hp he)
    apply sum_le_sum
    intro i _
    rw [mul_div_assoc,hk]
  · rintro b ⟨x,w,hx,hw,hs,h⟩
    obtain ⟨t,hp,he,hl⟩ := paper_eight hd x w hx hw hs
    exact (h t hp he).trans hl
end GroupedSelection
end
#print axioms GroupedSelection.secant
#print axioms GroupedSelection.round_two
#print axioms GroupedSelection.lottery
#print axioms GroupedSelection.band
#print axioms GroupedSelection.narrow
#print axioms GroupedSelection.mid_parameters
#print axioms GroupedSelection.erased_slack
#print axioms GroupedSelection.eight_last
#print axioms GroupedSelection.second_plan
#print axioms GroupedSelection.middle_plan
#print axioms GroupedSelection.different_eight
#print axioms GroupedSelection.general_eight
#print axioms GroupedSelection.full_eight
#print axioms GroupedSelection.paper_eight
#print axioms GroupedSelection.paper_max_eight
