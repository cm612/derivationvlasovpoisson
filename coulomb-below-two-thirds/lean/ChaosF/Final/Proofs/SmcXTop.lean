module

public import ChaosF.Final.Proofs.SmcXDefs
public import ChaosF.Final.Proofs.SmcXLocB
public import ChaosF.Final.Proofs.SmcXF3
public import ChaosF.Final.Proofs.SmcXF6B
public import ChaosF.Final.Proofs.SmcXF7
public import ChaosF.Final.Proofs.SmcXRep
public import ChaosF.Final.Proofs.SmcXEqC
public import ChaosF.Final.Proofs.SmcXInt

/-! # Part F, F9: assembly of the flux statement `smc_flux` from the inputs `smx_MainStmt` (the main estimate),
`smx_FixStmt` (the fixed-path estimate of `smc_fix`) and `smx_Int` (the integrated-path estimate of `smc_int`).

The flux `J` comes from F1+F2 (`smx_F12_proof`), the equation from F8 (`smx_F8_proof`), the `L^1` bound from F3 and F4,
the kernel bound from F5, F6, F7. The force `K` is any kernel with `smc_Core`, through `smx_force_of_core`. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- The fixed-path input (`smc_fix`), quantified over the force bundle at each `N`. -/
def smx_FixStmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos),
    smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T,
      ∫⁻ Z, smx_gap K f t Z ∂(General.particleLaw (N := N) K f t) ≤
        ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)))

theorem smx_flux_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ C₁ : ℝ) (hβ : BetaRange β) (hT : 0 < T) (hpad : 0 < pad)
    (hM : smx_MainStmt ζ β T pad C₀ c₀ C₁) (hF : smx_FixStmt ζ β T pad C₀ c₀ C₁)
    (hI : smx_Int ζ β T pad C₀ c₀ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K →
        General.FluxConclusion K β T C f N hN := by
  obtain ⟨CF, hCF, hFix⟩ := hF
  have hF6 := smx_F6_proof ζ hζ β T pad C₀ c₀ C₁ hM (smx_F5_proof β T pad C₀ c₀ C₁)
  obtain ⟨CB, hCB, hB⟩ := smx_F7_proof ζ hζ β T pad C₀ c₀ C₁ hM hF6
  obtain ⟨C4, hC4, hI4⟩ := smx_F4_proof ζ hζ β T pad C₀ c₀ C₁ hβ hI CB
  refine ⟨C4 + CF + CB, by linarith, fun f hf N hN K hKc => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  obtain ⟨J, hJ⟩ := smx_F12_proof ζ hζ β T pad C₀ c₀ C₁ hF6 N hN hKc f hf
  have hJb : ∀ t ∈ Icc 0 T, ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t + ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
    fun t ht => (smx_F3_proof ζ hζ β T pad C₀ c₀ C₁ hF6 N hN hKc f hf t ht (J t) (hJ t ht)).trans
      (add_le_add le_rfl (hB f hf N hN K hKc t ht))
  refine ⟨J, fun t ht => hJ t ht, smx_F8_proof ζ hζ β T pad C₀ c₀ C₁ hF6 f hf N hN hKc J hJ, ?_, ?_⟩
  · calc ∫⁻ t in Icc 0 T, ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal)
        ≤ ∫⁻ t in Icc 0 T, (ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :=
          setLIntegral_mono' measurableSet_Icc hJb
      _ ≤ ENNReal.ofReal (C4 * (N : ℝ) ^ (-(1 / 3 : ℝ))) := hI4 f hf N hN K hKc
      _ ≤ ENNReal.ofReal ((C4 + CF + CB) * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hD.le)
  · intro t ht
    have hQ0 : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (inv_nonneg.2 hN0.le) (sq_nonneg _))
    have hy : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / (N : ℝ) :=
      div_nonneg hQ0 hN0.le
    have hX : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) :=
      add_nonneg (mul_nonneg hN0.le hD.le) hQ0
    have hA := hFix f hf N hN K hKc t ht
    have key : (N : ℝ)⁻¹ * (CF * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) =
        CF * ((N : ℝ) ^ (-(1 / 3 : ℝ)) + likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / (N : ℝ)) := by
      field_simp
    calc ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal)
        ≤ ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) := hJb t ht
      _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (CF * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
            likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) le_rfl
      _ = ENNReal.ofReal (CF * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
            likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / (N : ℝ)) +
            CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
          rw [← key, ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 hN0.le) (mul_nonneg hCF.le hX))
            (mul_nonneg hCB.le hD.le), ENNReal.ofReal_mul (inv_nonneg.2 hN0.le)]
      _ ≤ ENNReal.ofReal ((C4 + CF + CB) * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
            likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / (N : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by
            nlinarith [mul_nonneg hC4.le (add_nonneg hD.le hy), mul_nonneg hCB.le hy])

/-- The flux conclusion for the cores `K` with `smc_Core`, from the three inputs `smx_MainStmt`, `smx_FixStmt`, `smx_Int`. -/
theorem smc_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad)
    (hM : smx_MainStmt ζ β T pad C₀ c₀ C₁) (hF : smx_FixStmt ζ β T pad C₀ c₀ C₁)
    (hI : smx_Int ζ β T pad C₀ c₀ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N)
      (K : Pos → Pos), smc_Core ζ β C₁ N K → General.FluxConclusion K β T C f N hN :=
  smx_flux_of ζ hζ β T pad C₀ c₀ C₁ hβ hT hpad hM hF hI

end ChaosF.Proofs.SmcX
