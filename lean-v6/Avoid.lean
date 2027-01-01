import Models
noncomputable section
namespace GroupedSelection
open Finset
set_option maxHeartbeats 1200000

/-- Each incomplete tally loses one coordinate. If all center assignments
were bad, that coordinate could store one more arbitrary symbol. -/
lemma avoid_bad {d : ℕ} {Ω : Type} [Fintype Ω]
    (bad : Ω → (Fin d → ℝ) → Prop)
    (thin : ∀ a, (∃ x, bad a x) → ∃ i, ∀ x, bad a x → ∀ y, bad a y →
      (∀ j, j ≠ i → x j = y j) → |x i-y i| < 1) :
    ∃ x, ∀ a, ¬bad a x := by
  classical
  let M := Fintype.card Ω + 1
  let A := Fin d → Fin M
  let c := fun (x : A) (i : Fin d) => ((x i).val:ℝ)
  by_contra! h
  choose a ha using fun x : A => h (c x)
  let index := fun a (p : ∃ x, bad a x) => Classical.choose (thin a p)
  let i := fun x => index (a x) ⟨c x,ha x⟩
  have hi := fun x => Classical.choose_spec (thin (a x) ⟨c x,ha x⟩) (c x) (ha x)
  let f : A × Fin M → Ω × A := fun p =>
    (a p.1,Function.update p.1 (i p.1) p.2)
  -- Use a fixed missing coordinate per tally.
  have inj : Function.Injective f := by
    rintro ⟨x,l⟩ ⟨y,k⟩ eq
    have ea : a x = a y := congrArg Prod.fst eq
    have uniq (b b' : Ω) (h : b = b') (p : ∃ z, bad b z) (q : ∃ z, bad b' z) :
        index b p = index b' q := by subst b'; rfl
    have ei : i x = i y := uniq _ _ ea ⟨_,ha x⟩ ⟨_,ha y⟩
    have e : Function.update x (i x) l = Function.update y (i y) k := congrArg Prod.snd eq
    rw [← ei] at e
    have off (j) (ne : j ≠ i x) : x j = y j := by simpa [ne] using congrFun e j
    have u := hi x (c y) (ea.symm ▸ ha y) (fun j ne => by simp [c,off j ne])
    have same : x = y := by
      funext j
      by_cases b : j = i x
      · subst j
        apply Fin.ext
        unfold c at u
        rw [abs_lt] at u
        have e1 : ((x (i x)).val:ℝ) < (y (i x)).val + 1 := by linarith
        have e2 : ((y (i x)).val:ℝ) < (x (i x)).val + 1 := by linarith
        have h1 : (x (i x)).val < (y (i x)).val + 1 := by exact_mod_cast e1
        have h2 : (y (i x)).val < (x (i x)).val + 1 := by exact_mod_cast e2
        omega
      exact off j b
    exact Prod.ext same (by simpa using congrFun e (i x))
  have u := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,mul_comm (Fintype.card Ω)] at u
  have p : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,Nat.succ_pos _⟩⟩
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) p).not_ge u

end GroupedSelection
end
