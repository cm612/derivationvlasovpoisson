module

public import ChaosF.Final.Proofs.ThgB
public import ChaosF.Final.Proofs.ThgC
public import ChaosF.Final.Proofs.ThgD
public import ChaosF.Final.Proofs.PtsThermal

/-! # Thermal data, part E (prefix `thg_`): the master reduction `thg_all_inputs`.

From the two Gwk hypotheses `hN`, `hO` (the pair `P f s := ThermalData ∧ ∃ h, PotData T p Cs h s` for every window
`p ∈ (0, pad]` and every `Cs > 0`), and the two Gcl estimates `hnear`, `hsmall` for thermal data, this proves:
the work bound `ThcWork` at `pad`, the work bounds `WorkPotG` for all windows and all `Cs`, and the conclusions of
`thf_main_thermal`, `thg_main_thermal_further` and `thg_main_thermal_clt`.

The potential of `ThcWork` is `pts_pot_of_thermal` with the constant `Cs₀ = pts_C (C₀ + |γ|) C₀`, which depends only on
`γ` and `C₀`, so the same `Cs₀` serves every window. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem thg_all_inputs (ζ χ : ℝ → ℝ) (hζ : Cutoff ζ) (hχ : RadialCutoff χ) (β : ℝ) (hβ : BetaRange β)
    (γ T pad C₀ c₀ K₀ : ℝ) (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (hN : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      gwk_Near ζ χ T p (fun f s => ThermalData γ T p C₀ c₀ f ∧ ∃ h, PotData T p Cs h s))
    (hO : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      gwk_Outer ζ χ T p (fun f s => ThermalData γ T p C₀ c₀ f ∧ ∃ h, PotData T p Cs h s))
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a)
    (hsmall : ∀ a : ℝ, 0 < a → gcl_SmallStmt ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) a) :
    ThcWork ζ γ T pad C₀ c₀ ∧
    (∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN2 : 2 ≤ N),
      FluxConclusion ζ β T C f N hN2 ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        thg_SignedFluxConclusion ζ β T C f φ N hN2) ∧
    (∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → adj_ExtraRegularity T pad f →
      clt_Conclusion ζ β T pad f) := by
  -- the potential constant, depending only on γ and C₀
  have hCs0 : 0 < pts_C (C₀ + |γ|) C₀ := by
    unfold pts_C
    nlinarith [sq_nonneg (C₀ + |γ|), abs_nonneg C₀, abs_nonneg γ]
  have hPot : ∀ p : ℝ, ∀ f : ℝ → Phase → ℝ, ThermalData γ T p C₀ c₀ f →
      ∃ h, PotData T p (pts_C (C₀ + |γ|) C₀) h (thc_A γ f) :=
    fun p f hf => ⟨_, pts_pot_of_thermal hf⟩
  -- ThcWork at window p, from the pair at the constant pts_C
  have hWk : ∀ p : ℝ, 0 < p → p ≤ pad → ThcWork ζ γ T p C₀ c₀ := fun p hp0 hpp =>
    thg_ThcWork_of_pot (hPot p) (hN p hp0 hpp _ hCs0)
      (hO p hp0 hpp _ hCs0) hζ hχ hT hp0
  -- WorkPotG for every window and every Cs
  have hWP : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs := fun p hp0 hpp Cs hCs =>
    thg_workpot_thermal hγ hC hc (hWk p hp0 hpp) (hN p hp0 hpp Cs hCs) (hO p hp0 hpp Cs hCs) hζ hχ hβ hT hp0
  have hW : ThcWork ζ γ T pad C₀ c₀ := hWk pad hpad le_rfl
  refine ⟨hW, hWP, thf_main_thermal ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW hsmall hnear,
    thg_main_thermal_further ζ hζ β hβ γ T pad C₀ c₀ K₀ hγ hT hpad hC hc hK₀ hW
      (fun Cs hCs => hWP pad hpad le_rfl Cs hCs) hnear, ?_⟩
  intro f hf hf'
  exact thg_main_thermal_clt ζ hζ β hβ γ T pad C₀ c₀ hT (fun p hp0 hpp Cs hCs => hWP p hp0 hpp Cs hCs) f hf hf'

end ChaosF.Proofs
