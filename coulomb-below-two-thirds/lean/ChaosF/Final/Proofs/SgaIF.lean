module

public import ChaosF.Final.Proofs.SgaMain
public import ChaosF.Final.Proofs.SgfQ
public import ChaosF.Final.Proofs.SgfPh4
public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Final.Proofs.FluxLoc
public import ChaosF.Setting.General

/-! # Job S-A, bridge (prefix `sga_`, file SgaIF): from the Part B lemmas to the hypotheses of `sga_signed_flux`.

* `sga_sup_of`: the density sup bound `sgf_Sup` follows from `flx_F6_proof` (no new input).
* `sga_quad_of`: the quadratic term `sgaQuad` follows from `sgf_quad`; its inputs are `sgf_MargKL` and `sgp_FormStmt`
  (the remaining inputs of Part B), and `sgf_Main` is `sgaFlxMain` (same body).
* `sga_isFlux_general`: `sgaIsFlux ζ β T f N hN J` is `General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J`.
* `sga_signed_flux_general`: the conclusion of `sga_signed_flux` in the form of `SignedFluxConclusion`
  (with `General.IsFlux`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- `sgf_Sup` from `flx_F6_proof` (clause 2 of `flx_F6Stmt` is `sgf_Sup` with `flx_rhoN = rnDeriv`). -/
theorem sga_sup_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hM : sgf_Main ζ β T pad C₀ c₀) : sgf_Sup ζ β T pad C₀ c₀ := by
  obtain ⟨C, hC, hF6⟩ := flx_F6_proof ζ hζ β hβ T pad C₀ c₀ hM (flx_F5_proof ζ β T pad C₀ c₀ hζ)
  exact ⟨C, hC, fun f hf N hN t ht => (hF6 f hf N hN t ht).2⟩

/-- `sgf_SupG` from `flx_F6_proofG` for a class `Cls` (clause 2 of `flx_F6StmtG`). -/
theorem sga_sup_ofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : sgf_MainG ζ β T Cls) : sgf_SupG ζ β T Cls := by
  obtain ⟨C, hC, hF6⟩ := ChaosF.Proofs.flx_F6_proofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hM
    (ChaosF.Proofs.flx_F5_ofG ζ β T pad C₀ c₀ hζ Cls hCls hH)
  exact ⟨C, hC, fun f hf N hN t ht => (hF6 f hf N hN t ht).2⟩

/-- `sgaQuadG` from `sgf_quadG` for a class `Cls`: the inputs are `sgf_MargKLG`, `sgp_FormStmt` and the Hessian bound
`flx_HessG` (which gives the local bound `F5`). -/
theorem sga_quad_ofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls)
    (hMarg : sgf_MargKLG ζ β T Cls) (hForm : sgp_FormStmt) : sgaQuadG ζ β T Cls := by
  intro hM
  obtain ⟨C, hC, h⟩ := sgf_quadG ζ hζ β T pad C₀ c₀ Cls hCls hM hMarg
    (sga_sup_ofG ζ hζ β hβ T pad C₀ c₀ Cls hCls hH hM) hForm
  exact ⟨C, hC, fun f hf N hN u hu A K hA hK0 hAK => (h f hf N hN u hu A K hA hK0 hAK).2.2⟩

/-- `sgaQuad` from `sgf_quad` (the `ChaosData` class). -/
theorem sga_quad_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hMarg : sgf_MargKL ζ β T pad C₀ c₀) (hForm : sgp_FormStmt) : sgaQuad ζ β T pad C₀ c₀ :=
  sga_quad_ofG ζ hζ β hβ T pad C₀ c₀ (fun f => ChaosData T pad C₀ c₀ f) (fun f h => h.toBaseData)
    (ChaosF.Proofs.flx_HessStmt_iff T pad C₀ c₀ |>.1 (ChaosF.Proofs.flx_hessian T pad C₀ c₀)) hMarg hForm

/-- `sgaIsFlux` is the `General.IsFlux` of the force `coreForce ζ (coreRadius β N)` (same body, unfolded). -/
theorem sga_isFlux_general (ζ : ℝ → ℝ) (β T : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) :
    sgaIsFlux ζ β T f N hN J ↔ General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J :=
  Iff.rfl

/-- The conclusion of `sga_signed_flux` in the body of `SignedFluxConclusion` (with `General.IsFlux`), for a class `Cls`. -/
theorem sga_signed_flux_generalG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hH : ChaosF.Proofs.flx_HessG T Cls) (hM : sgaFlxMainG ζ β T Cls)
    (hW : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (hQ : sgaQuadG ζ β T Cls) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N),
        ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
          IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
          |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N := by
  obtain ⟨C, hC', h⟩ := sga_signed_flux_genG ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀ Cls hCls hH hM hW hQ
  exact ⟨C, hC', fun f hf φ hφ N hN J hJ t ht => h f hf φ hφ N hN J hJ t ht⟩

/-- The conclusion of `sga_signed_flux` in the body of `SignedFluxConclusion` (with `General.IsFlux`). -/
theorem sga_signed_flux_general (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (hM : sgaFlxMain ζ β T pad C₀ c₀)
    (hW : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (hQ : sgaQuad ζ β T pad C₀ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N),
        ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
          IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
          |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N :=
  sga_signed_flux_generalG ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀ (fun f => ChaosData T pad C₀ c₀ f)
    (fun f h => h.toBaseData) (ChaosF.Proofs.flx_HessStmt_iff T pad C₀ c₀ |>.1 (ChaosF.Proofs.flx_hessian T pad C₀ c₀))
    hM hW hQ

end ChaosF.Proofs
