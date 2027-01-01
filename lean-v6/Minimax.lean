import Asymptotics
noncomputable section
namespace GroupedSelection
open Finset Filter Topology
variable {d N : ℕ}

-- 一个实例对应一个可行损失值集合。内层取下确界，外层取上确界。
def supInf (F : Set (Set ℝ)) : ℝ := sSup (sInf '' F)

def envelopes (F : Set (Set ℝ)) : Set ℝ := {x | ∃ S ∈ F, ∀ y ∈ S, x ≤ y}

lemma supInf_eq {F : Set (Set ℝ)} (h : ∀ S ∈ F, S.Nonempty ∧ BddBelow S)
    (hne : (envelopes F).Nonempty) (hb : BddAbove (envelopes F)) :
    supInf F = sSup (envelopes F) := by
  have sub : sInf '' F ⊆ envelopes F := by
    rintro _ ⟨S,hS,rfl⟩
    exact ⟨S,hS,fun _ hy => csInf_le (h S hS).2 hy⟩
  have ne : (sInf '' F).Nonempty := by
    obtain ⟨_,S,hS,_⟩ := hne
    exact ⟨sInf S,S,hS,rfl⟩
  apply le_antisymm
  · exact csSup_le ne (fun _ hy => le_csSup hb (sub hy))
  · apply csSup_le hne
    rintro z ⟨S,hS,low⟩
    exact (le_csInf (h S hS).1 low).trans (le_csSup (hb.mono sub)
      (show sInf S ∈ sInf '' F from ⟨S,hS,rfl⟩))

def continuousFamily (d : ℕ) : Set (Set ℝ) :=
  {S | ∃ x w : Fin d → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    S = {r | ∃ t : Fin d → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      r = ∑ i, w i*g (x i) (t i)}}

theorem continuous_supInf (hd : 0 < d) : supInf (continuousFamily d) = continuum d := by
  have e : envelopes (continuousFamily d) = paperBounds d := by
    ext z
    constructor
    · rintro ⟨S,⟨x,w,hx,hw,sw,rfl⟩,h⟩
      exact ⟨x,w,hx,hw,sw,fun t ht st => h _ ⟨t,ht,st,rfl⟩⟩
    · rintro ⟨x,w,hx,hw,sw,h⟩
      refine ⟨_,⟨x,w,hx,hw,sw,rfl⟩,?_⟩
      rintro _ ⟨t,ht,st,rfl⟩
      exact h t ht st
  unfold continuum
  rw [← e]
  apply supInf_eq _ (by rw [e]; exact ⟨_,half_mem hd⟩) (by rw [e]; exact paper_bdd hd)
  rintro _ ⟨x,w,hx,hw,_,rfl⟩
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · refine ⟨_,fun _ => 1/d,fun _ => by positivity,?_,rfl⟩
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  · refine ⟨0,?_⟩
    rintro _ ⟨t,ht,_,rfl⟩
    exact sum_nonneg (fun i _ => mul_nonneg (hw i) (g_pos (hx i) (ht i)))

def dataFamily (d N : ℕ) : Set (Set ℝ) :=
  {S | ∃ (size : Fin d → ℕ) (y : ∀ i, Fin (size i) → ℝ) (u : Fin d → ℝ),
    (∀ i, 0 < size i) ∧ (∀ i, (∑ j, y i j) = size i*u i) ∧
    0 < (∑ i, SSE (y i) (u i)) ∧
    S = {r | ∃ (m : Fin d → ℕ) (z : Fin d → ℝ), (∑ i, m i) = N ∧
      (∀ i, selected (y i) (m i) (z i)) ∧
      r = ((∑ i, SSE (y i) (z i))-(∑ i, SSE (y i) (u i))) /
        (∑ i, SSE (y i) (u i))}}

theorem data_supInf (hd : 0 < d) (ne : (rawBounds d N).Nonempty) (ub : BddAbove (rawBounds d N)) :
    supInf (dataFamily d N) = worst d N := by
  have e : envelopes (dataFamily d N) = rawBounds d N := by
    ext z
    constructor
    · rintro ⟨S,⟨n,y,u,hn,hm,hp,rfl⟩,h⟩
      exact ⟨n,y,u,hn,hm,hp,fun m t sm ht => h _ ⟨m,t,sm,ht,rfl⟩⟩
    · rintro ⟨n,y,u,hn,hm,hp,h⟩
      refine ⟨_,⟨n,y,u,hn,hm,hp,rfl⟩,?_⟩
      rintro _ ⟨m,t,sm,ht,rfl⟩
      exact h m t sm ht
  unfold worst
  rw [← e]
  apply supInf_eq _ (by rwa [e]) (by rwa [e])
  rintro _ ⟨n,y,u,hn,hm,hp,rfl⟩
  constructor
  · let j : Fin d := ⟨0,hd⟩
    let m := fun i => if i = j then N else 0
    let f := fun i (_ : Fin (m i)) => (⟨0,hn i⟩ : Fin (n i))
    refine ⟨_,m,fun i => (∑ a, y i (f i a))/m i,?_,fun i => ⟨f i,rfl⟩,rfl⟩
    simp [m]
  · refine ⟨0,?_⟩
    rintro _ ⟨m,z,_,_,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (best_predictor y u hm z)) hp.le

theorem minimax_limit (hd : 0 < d) :
    Tendsto (fun N : ℕ => (N:ℝ)*supInf (dataFamily d N)) atTop
      (𝓝 (supInf (continuousFamily d))) := by
  rw [continuous_supInf hd]
  apply (limit_all hd).congr'
  obtain ⟨n,h⟩ := upper_eventually hd (by norm_num : (0:ℝ) < 1)
  obtain ⟨m,g⟩ := lower_eventually hd (by norm_num : (0:ℝ) < 1)
  apply Filter.eventually_atTop.mpr
  refine ⟨max n m,?_⟩
  intro N hN
  obtain ⟨z,hz,_⟩ := g N (by omega)
  simp only [data_supInf hd (show (rawBounds d N).Nonempty from ⟨z,hz⟩) (h N (by omega)).1]

-- 论文主定理在 d ≥ 8 的完整表述，j 按自然数除法取整。
theorem main_theorem (hd : 8 ≤ d) :
    let j := (9*d-1)/16
    let a := (3*(j:ℝ)^2+3*j+1)/(4*(j:ℝ)+2)
    Tendsto (fun N : ℕ => (N:ℝ)*supInf (dataFamily d N)) atTop
      (𝓝 (a-2*(j:ℝ)^2/d+(j:ℝ)^3/(d*a))) := by
  have h := minimax_limit (d:=d) (by omega)
  have e : continuum d = candidate d := (paper_max_eight hd).csSup_eq
  rw [continuous_supInf (by omega),e] at h
  exact h

end GroupedSelection
end
#print axioms GroupedSelection.supInf_eq
#print axioms GroupedSelection.continuous_supInf
#print axioms GroupedSelection.data_supInf
#print axioms GroupedSelection.minimax_limit
#print axioms GroupedSelection.main_theorem
