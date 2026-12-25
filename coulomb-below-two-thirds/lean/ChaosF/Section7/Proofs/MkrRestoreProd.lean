module

public import ChaosF.Section7.Proofs.MkrRestStep
public import ChaosF.Section7.Proofs.MkrRestProd1

/-! # Part F, marker block: the restoration of the other offsets (MkrRestoreProd)

`marker_restore_proof`: the statement of `marker_restore` of `SignedNodes.lean`. The first clause
is `mkr_step_proof` (MkrRestStep), the second is `mkr_product_proof` (MkrRestProd1); the common
marks of the classes come from `marker_factor_proof` (MkrFactor) inside those proofs.
The constants of the two clauses are merged by monotonicity.
-/

@[expose] public section
namespace ChaosF.S7

open MeasureTheory Set Classical
open scoped ENNReal
open S6

set_option maxHeartbeats 800000 in
theorem marker_restore_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (A : ℝ) (hA : 20 ≤ A)
    (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ ξ : Fin N → Pos, let X := Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ; let w' := fun e d => C' * logScale N ^ m' * (jStar N * (scRf N / scRho N) * bpair F s Zh M e d)
          (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
            ∫ x, |X C₁ (Function.update ω e x) e - X C₂ (Function.update ω e x) e| ∂(F.pairLaw s Zh M e) ≤ ∑ d ∈ C₂.erase e, w' e d) ∧
          ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)), ∫ ω, ∏ e ∈ S₁, |X {e} ω e - X (Finset.univ.filter fun d => κ d = κ e) ω e| ∂(Measure.pi (F.pairLaw s Zh M)) ≤
            ∏ e ∈ S₁, ∑ d ∈ (Finset.univ.filter fun d => κ d = κ e).erase e, w' e d := by
  obtain ⟨C₁', hC₁', N₁', h₁'⟩ := mkr_step_proof P hP Bs T pad Cf cf A hA C m
  obtain ⟨C₂', hC₂', N₂', h₂'⟩ := mkr_product_proof P hP Bs T pad Cf cf A hA C m
  refine ⟨max C₁' C₂', lt_of_lt_of_le hC₁' (le_max_left _ _), 1, max N₁' N₂', ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ
  have hN₁ : N₁' ≤ N := le_trans (le_max_left _ _) hN
  have hN₂ : N₂' ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
  have hL₀ : 0 ≤ logScale N := zero_le_one.trans (RepulsiveChaos.StepRest.step_logScale_one_le hF.two)
  have hρ0 : 0 ≤ scRho N := scRho_nonneg N
  have hR0 : 0 ≤ scRf N := by unfold scRf powScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hJ0 : ∀ e d, 0 ≤ jStar N * (scRf N / scRho N) * bpair F s Zh M e d := by
    intro e d
    have hj : 0 ≤ jStar N := by
      unfold jStar
      exact div_nonneg (mul_nonneg hq hρ0) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg hj (div_nonneg hR0 hρ0)) (mkr_rest_bpair_nonneg s Zh M e d)
  have key : ∀ (c c' x : ℝ), c ≤ c' → 0 ≤ x → c * logScale N ^ 1 * x ≤ c' * logScale N ^ 1 * x :=
    fun c c' x h hx => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hL₀ 1)) hx
  refine ⟨?_, ?_⟩
  · intro C₁ C₂ hC e he ω
    refine (h₁' F N s hN₁ hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ C₁ C₂ hC e he ω).trans
      (Finset.sum_le_sum fun d _ => ?_)
    exact key _ _ _ (le_max_left _ _) (hJ0 e d)
  · intro κ S₁
    refine (h₂' F N s hN₂ hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hS n M w hM ξ κ S₁).trans ?_
    refine Finset.prod_le_prod₀ (fun e _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg hC₂'.le (pow_nonneg hL₀ 1)) (hJ0 e d)) (fun e _ => ?_)
    exact Finset.sum_le_sum fun d _ => key _ _ _ (le_max_right _ _) (hJ0 e d)


end ChaosF.S7
