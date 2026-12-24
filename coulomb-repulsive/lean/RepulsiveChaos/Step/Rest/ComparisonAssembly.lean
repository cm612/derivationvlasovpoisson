module
public import RepulsiveChaos.Step.Rest.AbsoluteWork

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- CP10: the exact corrected frozen comparison.
CP8 supplies the square-error premise used in CP9; no change of the
frozen comparison statement is necessary. -/
theorem comparison_from_prices_assembly (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ → s.tuning=tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i,
        ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
      ∀ back : Bool,
        (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
          C*logScale N^K*spacingD N ∧
        stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hlin⟩ := lin_bound δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom tuning ht
  obtain ⟨C₂,hC₂,K₂,N₂,hwork⟩ := absolute_work_bound_of_square δ σ T pad Cdata cdata Cgeom C₁ Kgeom K₁ χ hχ hδ hδ' hσ hσ' hgeom hC₁.le tuning ht
  let C := max C₁ C₂
  let K := max K₁ K₂
  refine ⟨C,hC₁.trans_le (le_max_left _ _),K,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs hσs htune S hS hExt hSum hrow
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL := step_logScale_one_le hN2
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hR : 0 < radiusR δ N := by unfold radiusR; positivity
  have hlin' := hlin N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs htune S hS hExt hSum
  have hsq (back : Bool) : (∑ i ∈ S,(maxStepError s back i)^2) ≤ C₁*logScale N^K₁*spacingD N := by
    exact (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (by unfold stepRemainder; positivity)).trans (hlin' back)
  have hwork' := hwork N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs htune S hS hsq hSum hrow
  intro back
  exact ⟨(hlin' back).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hL (le_max_left _ _)) (by positivity) (hC₁.le.trans (le_max_left _ _))) hD.le),
    (hwork' back).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hL (le_max_right _ _)) (by positivity) (hC₂.le.trans (le_max_right _ _))) hR.le)⟩

end RepulsiveChaos.StepRest
