module

public import ChaosF.Final.Proofs.FluxDefs
public import ChaosF.Final.Proofs.FluxLoc
public import ChaosF.Final.Proofs.FluxF3
public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Final.Proofs.FluxF7
public import ChaosF.Final.Proofs.FluxEq
public import ChaosF.Final.Proofs.FluxInt
public import ChaosF.Final.Proofs.FluxRep
public import ChaosF.Final.Proofs.FluxHes

/-! # Part F, F9: assembly of `main_flux` from the flux statements F1-F8 (`FluxDefs.lean`).

`main_flux_of` takes the inputs `hM`, `hI`, `hF` as hypotheses and proves the conclusion `FluxConclusion` of
`Final/Extras.lean` (for `main_flux`), with `J` the flux of F1+F2, the equation of F8, the time integral from F3 and F4 with
the kernel bound F7 (from F5, F6), and the sup bound from F3 and `hF`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

theorem main_flux_ofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : flx_MainG ζ β T Cls) (hI : flx_IntG ζ β T Cls) (hF : flx_FixG ζ β T Cls) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ (N : ℕ) (hN : 2 ≤ N), FluxConclusion ζ β T C f N hN := by
  obtain ⟨CF, hCF, hFix⟩ := hF
  have hF5 := ChaosF.Proofs.flx_F5_ofG ζ β T pad C₀ c₀ hζ Cls hCls hH
  have hF6 := ChaosF.Proofs.flx_F6_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hM hF5
  obtain ⟨CB, hCB, hB⟩ := ChaosF.Proofs.flx_F7_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hM hF5 hF6
  obtain ⟨C4, hC4, hI4⟩ := ChaosF.Proofs.flx_F4_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hI CB hB
  refine ⟨C4 + CF + CB, by linarith, fun f hf N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  obtain ⟨J, hJ⟩ := ChaosF.Proofs.flx_F12_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hF6 f hf N hN
  have hJb : ∀ t ∈ Icc 0 T, ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * flx_A ζ β f N t + ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) :=
    fun t ht => (ChaosF.Proofs.flx_F3_proofG ζ hζ β T pad C₀ c₀ Cls hCls hF6 f hf N hN t ht (J t) (hJ t ht)).trans
      (add_le_add le_rfl (hB f hf N hN t ht))
  refine ⟨J, fun t ht => hJ t ht, ChaosF.Proofs.flx_F8_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hF6 f hf N hN J hJ, ?_, ?_⟩
  · calc ∫⁻ t in Icc 0 T, ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal)
        ≤ ∫⁻ t in Icc 0 T, (ENNReal.ofReal ((N : ℝ)⁻¹) * flx_A ζ β f N t +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :=
          setLIntegral_mono' measurableSet_Icc hJb
      _ ≤ ENNReal.ofReal (C4 * (N : ℝ) ^ (-(1 / 3 : ℝ))) := hI4 f hf N hN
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
    have hA := hFix f hf N hN t ht
    have key : (N : ℝ)⁻¹ * (CF * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) =
        CF * ((N : ℝ) ^ (-(1 / 3 : ℝ)) + likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / (N : ℝ)) := by
      field_simp
    calc ∫⁻ z, ((‖J t z‖₊ : NNReal) : ENNReal)
        ≤ ENNReal.ofReal ((N : ℝ)⁻¹) * flx_A ζ β f N t +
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


/-- The flux correction for `ChaosData`: the general form `main_flux_ofG` with `Cls := ChaosData`. -/
theorem main_flux_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (hM : flx_Main ζ β T pad C₀ c₀) (hI : flx_Int ζ β T pad C₀ c₀) (hF : flx_Fix ζ β T pad C₀ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N), FluxConclusion ζ β T C f N hN :=
  main_flux_ofG ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
    ((ChaosF.Proofs.flx_HessStmt_iff T pad C₀ c₀).1 (ChaosF.Proofs.flx_hessian T pad C₀ c₀))
    ((flx_Main_iff ζ β T pad C₀ c₀).1 hM) ((flx_Int_iff ζ β T pad C₀ c₀).1 hI)
    ((flx_Fix_iff ζ β T pad C₀ c₀).1 hF)

end ChaosF
