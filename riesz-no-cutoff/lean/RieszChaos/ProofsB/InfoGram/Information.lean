module

public import RieszChaos.Information.PosteriorDefs
public import RieszChaos.Loss.Tubes

/-! # Transported Fisher matrices and the tube operator compression -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped InnerProduct InnerProductSpace ENNReal

/-- Once the parameter scores have been identified with a test frame and
its linearised evolution, the full Fisher gap is exactly the square-entry
sum in the adjoint case of the tube lemma. -/
theorem infoGram_tube_gap_identity {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {ell : ℕ}
    (G : ParameterizedLaw ell) (a : ℝ) (N : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∀ (φ : Fin ell → centredL2 (vlasovMeasure f 0)),
      (∀ i j, fisherInitial G a η i j =
        ⟪(φ i : Lp ℝ 2 (vlasovMeasure f 0)), (φ j : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ) →
      (∀ i j, fisherTime G a N t η i j = ⟪U_t D.Ufam t (φ i), U_t D.Ufam t (φ j)⟫_ℝ) →
      posteriorFullHSSq G a N t η =
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t) φ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  intro φ h₀ ht
  unfold posteriorFullHSSq matrixHSSq tubeMatrixSqSum matrixSqSum
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Matrix.sub_apply,h₀,ht]
  congr 1
  symm
  change ⟪(φ i : Lp ℝ 2 (vlasovMeasure f 0)),
    (ContinuousLinearMap.adjoint (U_t D.Ufam t)) ((U_t D.Ufam t) (φ j : Lp ℝ 2 (vlasovMeasure f 0))) - (φ j : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ = _
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]

/-- The unscaled consequence of the tube lemma for a fixed profile.
A uniform lower bound proportional to the square of the frequency needs
the enhanced encounter estimate; it is not inferred from this lemma. -/
theorem infoGram_fixed_profile_gap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hprofile : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ (m₀ : ℕ) (b t₀ C₆ : ℝ) (Cj : ℕ → ℝ),
      2 ≤ m₀ ∧ 0 < b ∧ 0 < t₀ ∧ t₀ ≤ T ∧ tubeStartTime m₀ ≤ t₀ ∧
      0 < C₆ ∧ (∀ j, 0 < Cj j) ∧ ∀ m ≥ m₀,
        ∃ (ell : ℕ) (φ : Fin ell → Phase → ℝ)
          (hφ : ∀ i, IsCentredTest (vlasovMeasure f 0) (φ i)),
          (ell : ℝ) ≤ C₆*(m : ℝ)^6 ∧
          (∀ j i, tubeCbNorm j (φ i) ≤ ENNReal.ofReal (Cj j*(m : ℝ)^(3+j))) ∧
          let ψ := centredTestFamily (vlasovMeasure f 0) φ hφ
          ∀ t, tubeStartTime m ≤ t → t ≤ t₀ →
          ∀ (G : ParameterizedLaw ell) (a : ℝ) (N : ℕ) (η : ParameterSpace ell),
            (∀ i j, fisherInitial G a η i j =
              ⟪(ψ i : Lp ℝ 2 (vlasovMeasure f 0)), (ψ j : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ) →
            (∀ i j, fisherTime G a N t η i j = ⟪U_t D.Ufam t (ψ i), U_t D.Ufam t (ψ j)⟫_ℝ) →
            b*t*Real.log m ≤ posteriorFullHSSq G a N t η := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨m₀,b,t₀,C₆,Cj,hm₀,hb,ht₀,htT,hstart,hC₆,hCj,H⟩ := lemma_tubes hprofile D
  refine ⟨m₀,b,t₀,C₆,Cj,hm₀,hb,ht₀,htT,hstart,hC₆,hCj,fun m hm => ?_⟩
  obtain ⟨ell,φ,hφ,hell,_,hcb,hbound⟩ := H m hm
  refine ⟨ell,φ,hφ,hell,hcb,?_⟩
  dsimp only
  intro t ht hT G a N η h₀ h
  rw [infoGram_tube_gap_identity D G a N t η _ h₀ h]
  exact hbound .adjoint t ht hT

end RieszChaos
