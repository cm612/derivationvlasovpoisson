module

public import ChaosF.Section6.Proofs.ProbeGeometry

@[expose] public section

namespace ChaosF.S6

open ChaosF.Proofs

theorem isMatching_singleton {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (e : Fin n) :
    IsMatching (fun _ : Fin 1 => M e) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
    | inr b =>
      have h : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr e := hM hab
      cases h
  | inr a =>
    cases b with
    | inl b =>
      have h : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inl e := hM hab
      cases h
    | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)

private theorem freeze_bound {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos)
    (e : Fin n) (l : Fin N) : ‖freeze M C e (glue M ξ ω) l‖ ≤ 1 := by
  classical
  unfold freeze
  split_ifs
  · simp
  · unfold glue clip
    split_ifs <;> simp_all

/-- A frozen matching variable can be estimated by the probe theorem on
a singleton matching. The background offsets are fixed, not averaged. -/
theorem frozen_as_singleton {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos)
    (e : Fin n) (x : Pos × Pos) :
    freeze M C e (glue M ξ (Function.update ω e x)) =
      glue (fun _ : Fin 1 => M e) (freeze M C e (glue M ξ ω)) (fun _ => x) := by
  classical
  let M₁ := fun _ : Fin 1 => M e
  have hM₁ : IsMatching M₁ := isMatching_singleton M hM e
  have he₁ : ∀ d : Fin n, (M e).1 = (M d).1 → e = d := fun d hh =>
    Sum.inl.inj (show (Sum.inl e : Fin n ⊕ Fin n) = Sum.inl d from hM hh)
  have he₂ : ∀ d : Fin n, (M e).2 = (M d).2 → e = d := fun d hh =>
    Sum.inr.inj (show (Sum.inr e : Fin n ⊕ Fin n) = Sum.inr d from hM hh)
  have hx₁ : ∀ d : Fin n, (M e).1 ≠ (M d).2 := fun d hh => by
    have acid : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr d := hM hh
    cases acid
  have hx₂ : ∀ d : Fin n, (M e).2 ≠ (M d).1 := fun d hh => by
    have acid : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inl d := hM hh
    cases acid
  funext l
  by_cases h₁ : l = (M e).1
  · subst l
    rw [show (M e).1 = (M₁ 0).1 from rfl, probe_glue_first M₁ hM₁ (freeze M C e (glue M ξ ω)) (fun _ => x) 0]
    change freeze M C e (glue M ξ (Function.update ω e x)) (M e).1 = clip x.1
    have hn : ¬ ∃ d ∈ C.erase e, (M e).1 = (M d).1 ∨ (M e).1 = (M d).2 := by
      rintro ⟨d,hd,hd'|hd'⟩
      · exact (Finset.mem_erase.mp hd).1 (he₁ d hd').symm
      · exact hx₁ d hd'
    rw [freeze,if_neg hn,probe_glue_first M hM,Function.update_self]
  by_cases h₂ : l = (M e).2
  · subst l
    rw [show (M e).2 = (M₁ 0).2 from rfl, probe_glue_second M₁ hM₁ (freeze M C e (glue M ξ ω)) (fun _ => x) 0]
    change freeze M C e (glue M ξ (Function.update ω e x)) (M e).2 = clip x.2
    have hn : ¬ ∃ d ∈ C.erase e, (M e).2 = (M d).1 ∨ (M e).2 = (M d).2 := by
      rintro ⟨d,hd,hd'|hd'⟩
      · exact hx₂ d hd'
      · exact (Finset.mem_erase.mp hd).1 (he₂ d hd').symm
    rw [freeze,if_neg hn,probe_glue_second M hM,Function.update_self]
  have hno₁ : ¬ ∃ d : Fin 1, l = (M₁ d).1 := by simpa [M₁] using h₁
  have hno₂ : ¬ ∃ d : Fin 1, l = (M₁ d).2 := by simpa [M₁] using h₂
  change freeze M C e (glue M ξ (Function.update ω e x)) l =
    glue M₁ (freeze M C e (glue M ξ ω)) (fun _ => x) l
  rw [show glue M₁ (freeze M C e (glue M ξ ω)) (fun _ => x) l =
    clip (freeze M C e (glue M ξ ω) l) by simp only [glue,dif_neg hno₁,dif_neg hno₂]]
  rw [show clip (freeze M C e (glue M ξ ω) l) = freeze M C e (glue M ξ ω) l by
    exact if_pos (freeze_bound M ξ C ω e l)]
  unfold freeze
  split_ifs with h
  · rfl
  unfold glue
  split_ifs with ha hb
  · rw [Function.update_of_ne (fun ee => h₁ (ha.choose_spec.trans (congrArg (fun d => (M d).1) ee)))]
  · rw [Function.update_of_ne (fun ee => h₂ (hb.choose_spec.trans (congrArg (fun d => (M d).2) ee)))]
  · rfl

end ChaosF.S6
