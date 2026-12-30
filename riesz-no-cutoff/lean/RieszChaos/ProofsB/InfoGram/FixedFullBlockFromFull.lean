module

public import RieszChaos.ProofsB.InfoGram.FullFisherLimitTransfer

public import RieszChaos.ProofsB.InfoGram.MixtureAllSizes
public import RieszChaos.ProofsB.InfoGram.FixedMixtureMatrixError
public import RieszChaos.ProofsB.VariantSub.FixedBlockMatrixTransfer
public import RieszChaos.ProofsB.VariantSub.PosteriorProduct

/-! # The full-N uncut posterior bound with a uniform optional-mixture budget -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology

set_option maxHeartbeats 1100000 in
theorem fixed_full_block_certificate_from_full {ell m N₀ N : ℕ} {a t c C Cstar K L : ℝ}
    (ha : 0<a) (hN : 2≤N) (hN₀ : 0<N₀) (hK : 0≤K) (hCs : 0≤Cstar) (hc : 0<c) (hL : 0≤L)
    (hCard : (ell:ℝ) ≤ K*(m:ℝ)^6)
    (hBudget : ((K*(2*Cstar^2))*(m:ℝ)^24/N)^2 ≤ min ((c/2)^2) (L/16))
    (f₀ : ParameterSpace ell→Phase→ℝ) (f : ParameterSpace ell→ℝ→Phase→ℝ)
    (hSpectrum : FisherSpectralBounds ⟨f₀,fun _ s η=>f η s⟩ a N₀ t c C)
    (hGain : ∀ η∈doubledParameterBox a ell,
      L ≤ posteriorFullHSSq ⟨f₀,fun _ s η=>f η s⟩ a N₀ t η)
    (hD : ∀ choice : FixedQChoice,PosteriorDerivativeBounds
      ⟨f₀,fun n s η=>fixedQ choice (f η) n s⟩ a N t m Cstar)
    (hA : ∀ choice : FixedQChoice,PosteriorDensityAssumptions
      ⟨f₀,fun n s η=>fixedQ choice (f η) n s⟩ a N t) :
    ∀ choice : FixedQChoice,
      let Q : ParameterizedLaw ell := ⟨f₀,fun n s η=>fixedQ choice (f η) n s⟩
      FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
      PosteriorDerivativeBounds Q a N t m Cstar ∧ PosteriorDensityAssumptions Q a N t ∧
      ∀ η∈doubledParameterBox a ell,L/4 ≤ posteriorFullHSSq Q a N t η := by
  intro choice Q
  let P : ParameterizedLaw ell := ⟨f₀,fun _ s η=>f η s⟩
  have hS : FisherSpectralBounds P a N t c C := hSpectrum
  have hG (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      L ≤ posteriorFullHSSq P a N t η := by
    have h₁ : posteriorP N N=1 := div_self (by exact_mod_cast (show 0<N by omega).ne')
    have h₂ : posteriorP N₀ N₀=1 := div_self (by exact_mod_cast hN₀.ne')
    simpa only [posteriorFullHSSq,posteriorMatrixDifference,fisherTime,h₁,h₂,one_smul,P]
      using hGain η hη
  let δ := (2*Cstar^2)*(m:ℝ)^18/N
  have hδ : 0≤δ := by unfold δ; positivity
  have hδB : (ell:ℝ)^2*δ^2 ≤ min ((c/2)^2) (L/16) := by
    refine le_trans ?_ hBudget
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard 2) (sq_nonneg δ)
    exact h.trans_eq (by dsimp [δ]; ring)
  have hE (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (i j : Fin ell) :
      |fisherTime Q a N t η i j-fisherTime P a N t η i j| ≤ δ := by
    cases choice with
    | pure =>
      change |fisherTime P a N t η i j-fisherTime P a N t η i j| ≤ δ
      rwa [sub_self,abs_zero]
    | mixture =>
      have hW : IsPositiveProbabilityDensity fixedW := ⟨fixedW_pos,fixedW_integrable,fixedW_integral_one⟩
      have hp := hA .pure
      have hq := hA .mixture
      have he : Q.qt N t=fun η z=>(1-(N:ℝ)⁻¹)*f η t z+(N:ℝ)⁻¹*fixedW z := rfl
      have hIq : fisherEntryIntegrable (Q.qt N t) a := hq.2.2.2.2.2
      have hh := infoGram_fixed_mixture_matrix_error ha hN hCs (fun η=>f η t) fixedW
        (hD .pure).2 hp.2.1 hW hp.2.2.2.2.2 (he ▸ hIq) η hη i j
      change |fisherMatrix (Q.qt N t) a η i j-fisherMatrix (fun η=>f η t) a η i j| ≤ δ
      rw [he]
      exact hh
  have hM (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      matrixHSSq (fisherInitial Q a η-fisherInitial P a η) ≤ min ((c/2)^2) (L/16) ∧
      matrixHSSq (fisherTime Q a N t η-fisherTime P a N t η) ≤ min ((c/2)^2) (L/16) := by
    have hInit : fisherInitial P a η = fisherInitial Q a η := rfl
    have hr : (0:ℝ) ≤ min ((c/2)^2) (L/16) := le_min (sq_nonneg _) (by positivity)
    refine ⟨by rw [←hInit,sub_self]; simpa [matrixHSSq] using hr,?_⟩
    refine le_trans ?_ hδB
    unfold matrixHSSq
    calc
      _ ≤ ∑ i : Fin ell,∑ j : Fin ell,δ^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hE η hη i j) 2
        simpa only [Matrix.sub_apply,sq_abs] using hh
      _ = _ := by simp; ring
  obtain ⟨hSpec,hGa⟩ := fixed_full_fisher_small_error hc hL P Q hS hG hM

  exact ⟨hSpec,hD choice,hA choice,hGa⟩

end RieszChaos.ProofsB
