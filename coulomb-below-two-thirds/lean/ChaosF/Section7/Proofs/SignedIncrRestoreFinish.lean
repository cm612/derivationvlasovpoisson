module

public import ChaosF.Section7.Proofs.SignedIncrRestoreConditionalLaw
public import ChaosF.Section7.SignedDefs

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

/-- Take the two specific laws and nested label choices required by
the fixed restoration statement. -/
theorem signed_restore_finish {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (w : Fin n → Fin n → ℝ) (hw : ∀ e d, e≠d → 0 ≤ w e d)
    (hMeas : ∀ Q e, Measurable (fun v => Xinc F L χ Zh M ξ Q v e))
    (μ₀ ν₀ : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (ν₀ i)]
    (hpair : ∀ e, F.pairLaw L.I.a Zh M e = (μ₀ e).prod (ν₀ e))
    (hgen : ∀ (S₁ : Finset (Fin n)) (C₁ C₂ : Fin n → Finset (Fin n)), (∀ e∈S₁,C₁ e ⊆ C₂ e) →
      ∀ (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      (∀ e∈S₁, μ e=μ₀ e) →
      (∫ ω, ∏ e ∈ S₁, |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|
        ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e ∈ S₁, ∑ d ∈ ((C₂ e \ C₁ e).erase e), w e d) :
    (∀ C₁ C₂ : Finset (Fin n), C₁ ⊆ C₂ → ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos,
      ∫ x, |Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e-Xinc F L χ Zh M ξ C₂ (Function.update ω e x) e|
        ∂(F.pairLaw L.I.a Zh M e) ≤ ∑ d∈C₂.erase e,w e d) ∧
    ∀ (κ : Fin n → ℕ) (S₁ : Finset (Fin n)),
      (∫ ω, ∏ e∈S₁, |Xinc F L χ Zh M ξ {e} ω e-Xinc F L χ Zh M ξ (Finset.univ.filter fun d => κ d=κ e) ω e|
        ∂(Measure.pi (F.pairLaw L.I.a Zh M))) ≤
        ∏ e∈S₁, ∑ d∈(Finset.univ.filter fun d => κ d=κ e).erase e,w e d := by
  constructor
  · intro C₁ C₂ hC e _ ω
    rw [hpair]
    exact signed_restore_conditional_law μ₀ ν₀ ω e _ ((hMeas C₁ e).sub (hMeas C₂ e)).abs _
      (fun μ ν _ _ hμ => by
        have hApply := hgen {e} (fun _ => C₁) (fun _ => C₂) (fun _ _ => hC) μ ν (by
          intro d hd
          have hde : d=e := Finset.mem_singleton.mp hd
          subst d
          exact hμ)
        simp only [Finset.prod_singleton] at hApply
        refine hApply.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
        · intro d hd
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd, (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).1⟩
        · intro d hd _
          exact hw e d (Finset.ne_of_mem_erase hd).symm)
  · intro κ S₁
    let C₁ : Fin n → Finset (Fin n) := fun e => {e}
    let C₂ := fun e : Fin n => Finset.univ.filter fun d => κ d=κ e
    have hC (e : Fin n) : C₁ e ⊆ C₂ e := by simp [C₁,C₂]
    have hApply := hgen S₁ C₁ C₂ (fun e _ => hC e) μ₀ ν₀ (fun _ _ => rfl)
    rw [show F.pairLaw L.I.a Zh M = fun i => (μ₀ i).prod (ν₀ i) from funext hpair]
    refine hApply.trans (Finset.prod_le_prod₀ (fun e _ => Finset.sum_nonneg fun d hd =>
      hw e d (Finset.ne_of_mem_erase hd).symm) (fun e _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_))
    · intro d hd
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd, (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).1⟩
    · intro d hd _
      exact hw e d (Finset.ne_of_mem_erase hd).symm

end ChaosF.S7
