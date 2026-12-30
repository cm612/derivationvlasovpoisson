module

public import ChaosF.Final.Proofs.SmcC
public import ChaosF.Final.Proofs.FinDens
public import ChaosF.Final.Proofs.SmcSep9

/-! # Part F, `main_smooth_core` by coupling: L3 (`smc_sep_compl`, `smc_G_compl`).

`smc_MainResult` is the content of `main_result` (Statement.lean:35, which cannot be imported here: it lies behind
`Section4.Frame`), taken as an explicit hypothesis. `smc_productLaw_null` says that the product law of a datum of `eq:data` is
absolutely continuous with respect to `volume`; with `bf_flow_general` (the good set is conull) this gives `smc_G_compl` from
`smc_sep_compl`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The content of `main_result` for the given data (the three claims for the core force, with constants `C, c`). -/
def smc_MainResult (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N

/-- The product law of a datum is absolutely continuous with respect to `volume`. -/
theorem smc_productLaw_ac {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) :
    productLaw f 0 N ≪ (volume : Measure (Config N)) := by
  have hmeas : Measurable (f 0) :=
    (fin_dens_chaos hf.toBaseData (t := 0) ⟨by linarith [hf.pad_pos, hf.T_pos], by linarith [hf.pad_pos, hf.T_pos]⟩).meas
  have e : productLaw f 0 N = (volume : Measure (Config N)).withDensity
      (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity (N := N) hmeas
  rw [e]
  exact withDensity_absolutelyContinuous _ _

/-- A `volume`-null set is `productLaw`-null. -/
theorem smc_productLaw_null {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (N : ℕ)
    {S : Set (Config N)} (hS : volume S = 0) : productLaw f 0 N S = 0 :=
  smc_productLaw_ac hf N hS

/-- L3 (`smc_sep_compl`): the core trajectories keep all pairs `>= r_N` apart on `[0,T]`, outside an event of probability
`<= C e^{-c p}`. Proof: `smc_sep_bound` (SmcSep9) from the likelihood tail of `smc_MainResult`. -/
theorem smc_sep_compl (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hMR : smc_MainResult ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) (smc_sep (N := N) ζ β T)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨C, c, hC', hc', hM⟩ := hMR
  exact smc_sep_bound ζ hζ β hβ T pad C₀ c₀ hT hC hc C c hC' hc'
    (fun f hf N hN => ⟨(hM f hf N hN).1, (hM f hf N hN).2.1⟩)

/-- L3 (`smc_G_compl`): the coupling set is almost everything, from `smc_sep_compl` and `bf_flow_general`. -/
theorem smc_G_compl (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hMR : smc_MainResult ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      ∀ K : Pos → Pos, smc_Core ζ β C₁ N K →
      (productLaw f 0 N) (smc_G (N := N) ζ β T K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨C, c, hC0, hc0, h⟩ := smc_sep_compl ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc hMR
  refine ⟨C, c, hC0, hc0, fun f hf N hN K hK => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hKf : General.FlowKernel K := smc_flowKernel ζ hζ β C₁ N hN1 K hK
  have hnull : productLaw f 0 N (General.goodInitial (N := N) K)ᶜ = 0 :=
    smc_productLaw_null hf N (BarrierProofs.bf_flow_general K hKf N hN1).2.1
  have hsub : (smc_G (N := N) ζ β T K)ᶜ ⊆ (smc_sep (N := N) ζ β T)ᶜ ∪ (General.goodInitial (N := N) K)ᶜ := by
    intro Z hZ
    by_cases h1 : Z ∈ smc_sep (N := N) ζ β T
    · exact Or.inr fun h2 => hZ ⟨h1, h2⟩
    · exact Or.inl h1
  calc productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ
      ≤ productLaw f 0 N ((smc_sep (N := N) ζ β T)ᶜ ∪ (General.goodInitial (N := N) K)ᶜ) := measure_mono hsub
    _ ≤ productLaw f 0 N (smc_sep (N := N) ζ β T)ᶜ + productLaw f 0 N (General.goodInitial (N := N) K)ᶜ :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) + 0 := by
        rw [hnull]
        exact add_le_add (h f hf N hN) le_rfl
    _ = ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := add_zero _

end ChaosF
