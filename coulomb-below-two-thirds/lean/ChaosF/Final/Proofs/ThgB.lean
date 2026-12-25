module

public import ChaosF.Final.Proofs.ThgA
public import ChaosF.Final.Proofs.ThfD

/-! # Thermal data, part B (prefix `thg_`): the thermal further statement `main_thermal_further`.

`thg_main_thermal_further` has the conclusion of `main_thermal_further` (`Final/Further.lean`): the flux conclusion, the weak
clause and the signed clause, with one pair of constants `C, c`.  Its inputs are the work bound `ThcWork`, the work bounds
`WorkPotG` for all `Cs` and the near estimate `gcl_NearStmt`.  The clauses come from `thf_flux` (flux), `weg_weak_thermal`
(weak) and `weg_signed_thermal` (signed), with the auxiliary inputs `thg_*` discharged in ThgA.

The definition `thg_SignedFluxConclusion` is a verbatim copy of `SignedFluxConclusion` of Further.lean (which a proof file
cannot import); the bridge is a `rfl`-level identity checked in a scratch copy of Further.lean. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- Verbatim copy of `SignedFluxConclusion` (Further.lean, L95). -/
def thg_SignedFluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
    |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N

/-- `FluxConclusion` is monotone in its constant. -/
theorem thg_flux_mono {ζ : ℝ → ℝ} {β T C₁ C : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {hN : 2 ≤ N}
    (h : FluxConclusion ζ β T C₁ f N hN) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) : FluxConclusion ζ β T C f N hN := by
  unfold FluxConclusion at h ⊢
  obtain ⟨J, hJ⟩ := h
  refine ⟨J, hJ.1, hJ.2.1, ?_, ?_⟩
  · exact hJ.2.2.1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
  · intro t ht
    refine (hJ.2.2.2 t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC ?_))
    positivity

/-- `thg_SignedFluxConclusion` is monotone in its constant. -/
theorem thg_signed_mono {ζ : ℝ → ℝ} {β T C₁ C : ℝ} {f φ : ℝ → Phase → ℝ} {N : ℕ} {hN : 2 ≤ N}
    (h : thg_SignedFluxConclusion ζ β T C₁ f φ N hN) (hC : C₁ ≤ C) : thg_SignedFluxConclusion ζ β T C f φ N hN := by
  intro J hJ t ht
  obtain ⟨h1, h2⟩ := h J hJ t ht
  refine ⟨h1, h2.trans ?_⟩
  gcongr

/-- The weak event shrinks as the constant grows. -/
theorem thg_weakGood_mono {N : ℕ} {ζ : ℝ → ℝ} {β T C₁ C : ℝ} {f φ : ℝ → Phase → ℝ} {Z₀ : Config N}
    (h : WeakGood ζ β T C₁ f φ Z₀) (hC : C₁ ≤ C) : WeakGood ζ β T C f φ Z₀ := by
  unfold WeakGood at h ⊢
  intro t ht
  refine (h t ht).trans ?_
  gcongr
  exact thf_likScale_nonneg N

/-- The weak clause with a larger constant: the probability bound is still of the form `C e^{-c p}`. -/
theorem thg_weak_prob_mono {N : ℕ} {ζ : ℝ → ℝ} {β T C₁ c₁ C c : ℝ} {f φ : ℝ → Phase → ℝ}
    (h : productLaw f 0 N {Z₀ : Config N | ¬ WeakGood ζ β T C₁ f φ Z₀} ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * likelihoodScale N)))
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hc : c ≤ c₁) :
    productLaw f 0 N {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
  calc productLaw f 0 N {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀}
      ≤ productLaw f 0 N {Z₀ : Config N | ¬ WeakGood ζ β T C₁ f φ Z₀} :=
        measure_mono fun Z hZ hG => hZ (thg_weakGood_mono hG hC)
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * likelihoodScale N)) := h
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (thf_bound_mono hC₁ hC hc (thf_likScale_nonneg N))

/-- **thg_main_thermal_further**: the conclusion of `main_thermal_further` for thermal data, with one pair of constants,
from the work bound `ThcWork`, the work bounds `WorkPotG` for all `Cs`, and the near estimate. -/
theorem thg_main_thermal_further (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (hW : ThcWork ζ γ T pad C₀ c₀)
    (hWP : ∀ Cs : ℝ, 0 < Cs → WorkPotG ζ β T pad (fun f => ThermalData γ T pad C₀ c₀ f) Cs)
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N),
      FluxConclusion ζ β T C f N hN ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        thg_SignedFluxConclusion ζ β T C f φ N hN := by
  obtain ⟨CF, hCF, hF⟩ := thf_flux ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW (hnear)
  obtain ⟨CW, cW, hCW, hcW, hWk⟩ := weg_weak_thermal ζ hζ β hβ γ T pad C₀ c₀ K₀ hT hpad hK₀ hWP
  obtain ⟨CS, hCS, hS⟩ := weg_signed_thermal ζ hζ β hβ γ T pad C₀ c₀ K₀ hT hpad hC hc hK₀ hWP
    (thg_sgaFlxMainG ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW) (thg_hess γ T pad C₀ c₀)
    (thg_margKL ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW) thg_form
  have hCmax1 : CF ≤ max (max CF CW) CS := (le_max_left _ _).trans (le_max_left _ _)
  have hCmax2 : CW ≤ max (max CF CW) CS := (le_max_right _ _).trans (le_max_left _ _)
  have hCmax3 : CS ≤ max (max CF CW) CS := le_max_right _ _
  refine ⟨max (max CF CW) CS, cW, lt_of_lt_of_le hCF hCmax1, hcW, fun f hf N hN => ⟨?_, fun φ hφ => ⟨?_, ?_⟩⟩⟩
  · exact thg_flux_mono (hF f hf N hN) hCF.le hCmax1
  · exact thg_weak_prob_mono (hWk f hf φ hφ N hN) hCW.le hCmax2 le_rfl
  · exact thg_signed_mono (hS f hf φ hφ N hN) hCmax3

end ChaosF.Proofs
