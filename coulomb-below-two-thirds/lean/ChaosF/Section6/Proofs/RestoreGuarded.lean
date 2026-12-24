module
public import ChaosF.Section6.Proofs.RestorePairPrice
public import ChaosF.Section6.Proofs.Guards

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- On a selected matching, changing classes changes only the
predicted spatial argument of the fine force: the multiplier is
one in both classes and the coefficient depends on the same paths. -/
theorem restore_guarded_integrands (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ {F : Pred} {N : ℕ} {s : ℝ}, N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C*logScale N^m) S →
      ∀ {n : ℕ} (M : Fin n → Fin N × Fin N), F.MatchOk s A Zh S M →
      ∀ (J : Set ℝ) (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)), C₁ ⊆ C₂ →
      ∀ (e : Fin n) (ω : Fin n → Pos × Pos),
        let i := (M e).1
        let j := (M e).2
        let Z₁ := shift Zh (freeze M C₁ e (glue M ξ ω))
        let Z₂ := shift Zh (freeze M C₂ e (glue M ξ ω))
        (F.mult s Z₁ i j = 1 ∧ F.mult s Z₂ i j = 1) ∧
        F.coef s Z₁ i j = F.coef s Z₂ i j ∧
        F.Xval s Zh J M ξ C₁ ω e - F.Xval s Zh J M ξ C₂ ω e =
          F.workAt s Z₁ (fun t => (F.dz s Z₁ i j t).1) J i j -
            F.workAt s Z₁ (fun t => (F.dz s Z₂ i j t).1) J i j := by
  obtain ⟨N₀,hguard⟩ := guards_proof P hP Bs T pad Cf cf A hA C m
  refine ⟨N₀,?_⟩
  intro F N s hN h Zh S hS n M hM J ξ C₁ C₂ hC e ω
  dsimp only
  let i := (M e).1
  let j := (M e).2
  let u := glue M ξ ω
  let Z₁ := shift Zh (freeze M C₁ e u)
  let Z₂ := shift Zh (freeze M C₂ e u)
  have hmem := hM.mem e
  have hij : i ≠ j := (hM.cand e).1
  have hω : Function.update ω e (ω e) = ω := Function.update_eq_self e ω
  have hunit (Q : Finset (Fin n)) : ∀ l, ‖freeze M Q e u l‖ ≤ 1 := by
    have hh := frozen_array_unit M ξ Q ω e (ω e)
    rwa [hω] at hh
  have hg (Q : Finset (Fin n)) : F.mult s (shift Zh (freeze M Q e u)) i j = 1 :=
    (hguard F N s hN h Zh S hS i hmem.1 j hmem.2 hij (hM.selected e) _ (hunit Q)).2.1
  have he := restore_receiver_fixed Zh M hM.matching C₁ C₂ hC e u
  have hcoef : F.coef s Z₁ i j = F.coef s Z₂ i j := restore_coef_eq F s Z₁ Z₂ i j he.1 he.2
  refine ⟨⟨hg C₁,hg C₂⟩,hcoef,?_⟩
  change F.mult s Z₁ i j * F.work s Z₁ J i j - F.mult s Z₂ i j * F.work s Z₂ J i j = _
  rw [hg C₁,hg C₂,one_mul,one_mul]
  unfold Pred.work Pred.workAt
  rw [hcoef]

end ChaosF.S6
