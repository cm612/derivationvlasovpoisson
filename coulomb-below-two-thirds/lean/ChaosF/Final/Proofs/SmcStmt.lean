module

public import ChaosF.Final.Statement
public import ChaosF.Final.Extras
public import ChaosF.Final.Proofs.FinMain
public import ChaosF.Setting.General
public import ChaosF.Final.Proofs.SmcDefs
public import ChaosF.Final.Proofs.SmcA
public import ChaosF.Final.Proofs.SmcB
public import ChaosF.Final.Proofs.SmcC
public import ChaosF.Final.Proofs.SmcL3
public import ChaosF.Final.Proofs.SmcL4
public import ChaosF.Final.Proofs.SmcL5
public import ChaosF.Final.Proofs.SmcMono
public import ChaosF.Final.Proofs.SmcFix
public import ChaosF.Final.Proofs.SmcInt
public import ChaosF.Final.Proofs.SmcXTop
public import ChaosF.Final.Proofs.SmcXF5

/-! # Part F, `main_smooth_core` by coupling: assembly (sorry-free; `smc_sep_compl` is proved in `SmcL3`)

The force `K` equals the core force for `|x| >= r = exp(-p^2)`.  `smc_G` is the set of data whose core trajectories keep all
pairs at distance `>= r` on `[0,T]` (and which have a `K`-trajectory); on it the two flows and likelihoods coincide, and its
complement has probability `<= C e^{-cp}`.  The hypotheses on `K` are the fields of `SmoothCore` (not imported: `Further.lean`
will import the proof). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-! ## L0: `K` is in the flow class, with a bound of order `N^2` -/

/-! ## L4, L5: all conclusions except the flux (`SmcL4`, `SmcL5`) -/

/-- L5 (`smc_weak`): the weak conclusion, with the black box `main_weak` for the core as the hypothesis `hWk`. -/
theorem smc_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁) (hK₀ : 0 < K₀)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hWk : smc_MainWeak ζ β T pad C₀ c₀ (WeakTest T pad K₀)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N → ∀ K : Pos → Pos, smc_Core ζ β C₁ N K →
        (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood K T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨C, c, hC', hc', h⟩ := smc_weak_gen ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR (WeakTest T pad K₀) hWk
  exact ⟨C, c, hC', hc', fun f hf φ hφ N hN K hK => h f hf φ hφ N hN K hK⟩

/-! ## L6: the flux, by generalising the Flux chain to `K` (see the brief) -/

/-- The spatial density of the first marginal of `F^K_N(t)`. -/
noncomputable def smc_rhoN (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) : Pos → ℝ≥0∞ :=
  ((General.firstMarginal (N := N) K f t (by omega)).map Prod.fst).rnDeriv volume

/-- L6a (F5 for `K`): local bound of the density, by translation invariance (`SmcXF5.smc_F5`). -/
theorem smc_F5 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ T pad C₀ c₀ : ℝ) (hT : 0 < T) (hpad : 0 < pad) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      smc_rhoN K f N hN t x ≤ ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ)) *
        ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smc_rhoN K f N hN t z :=
  ChaosF.Proofs.SmcX.smc_F5 ζ hζ β C₁ T pad C₀ c₀ hT hpad

/-- L6: the flux conclusion, from the main estimate (`smc_main`), the fixed-time bound (`smc_fix`) and the integrated bound
(`smc_int`), all for the cores `K`. -/
theorem smc_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hFx : flx_Fix ζ β T pad C₀ c₀) (hIn : flx_Int ζ β T pad C₀ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N)
      (K : Pos → Pos), smc_Core ζ β C₁ N K → General.FluxConclusion K β T C f N hN := by
  obtain ⟨C1, c1, hC1, hc1, h1⟩ := smc_main ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR
  obtain ⟨CF, hCF, hF⟩ := smc_fix ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR hFx
  obtain ⟨CI, cI, hCI, hcI, hI⟩ := smc_int ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR hIn
  have hM : ChaosF.Proofs.SmcX.smx_MainStmt ζ β T pad C₀ c₀ C₁ := by
    unfold ChaosF.Proofs.SmcX.smx_MainStmt; exact ⟨C1, c1, hC1, hc1, h1⟩
  have hF' : ChaosF.Proofs.SmcX.smx_FixStmt ζ β T pad C₀ c₀ C₁ := by
    unfold ChaosF.Proofs.SmcX.smx_FixStmt; exact ⟨CF, hCF, hF⟩
  have hI' : ChaosF.Proofs.SmcX.smx_Int ζ β T pad C₀ c₀ C₁ := by
    unfold ChaosF.Proofs.SmcX.smx_Int; exact ⟨CI, cI, hCI, hcI, hI⟩
  obtain ⟨C, hC0, h⟩ := ChaosF.Proofs.SmcX.smc_flux ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hM hF' hI'
  exact ⟨C, hC0, fun f hf N hN K hK => h f hf N hN K hK⟩

/-! ## Monotonicity in the constants and the assembly -/

theorem smc_tail_mono {C C' c c' x : ℝ} (hC : 0 ≤ C) (h1 : C ≤ C') (h2 : c' ≤ c) (hx : 0 ≤ x) :
    ENNReal.ofReal (C * Real.exp (-c * x)) ≤ ENNReal.ofReal (C' * Real.exp (-c' * x)) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC.trans h1))
  have := mul_le_mul_of_nonneg_right h2 hx
  linarith

/-- The final assembly: the statement of `main_smooth_core` with the fields of `SmoothCore` as hypotheses. -/
theorem smc_smooth_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁) (hK₀ : 0 < K₀)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hTr : smc_MainTraj ζ β T pad C₀ c₀)
    (hWk : smc_MainWeak ζ β T pad C₀ c₀ (WeakTest T pad K₀))
    (hFx : flx_Fix ζ β T pad C₀ c₀) (hIn : flx_Int ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K →
        General.MainConclusion K T C c f N ∧ General.TrajectoryConclusion K β T pad C c f N ∧
        General.FluxConclusion K β T C f N hN ∧
        ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
          (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood K T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨C1, c1, hC1, hc1, h1⟩ := smc_main ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR
  obtain ⟨C2, c2, hC2, hc2, h2⟩ := smc_traj ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR hTr
  obtain ⟨C3, c3, hC3, hc3, h3⟩ := smc_weak ζ hζ β hβ T pad C₀ c₀ C₁ K₀ hT hpad hC hc hC₁ hK₀ hMR hWk
  obtain ⟨C4, hC4, h4⟩ := smc_flux ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hC₁ hMR hFx hIn
  refine ⟨max (max C1 C2) (max C3 C4), min (min c1 c2) c3, lt_max_of_lt_left (lt_max_of_lt_left hC1),
    lt_min (lt_min hc1 hc2) hc3, fun f hf N hN K hK => ?_⟩
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have e1 : C1 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_left (le_max_left _ _)
  have e2 : C2 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_left (le_max_right _ _)
  have e3 : C3 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_right (le_max_left _ _)
  have e4 : C4 ≤ max (max C1 C2) (max C3 C4) := le_max_of_le_right (le_max_right _ _)
  refine ⟨smc_main_mono hC1.le e1 ((min_le_left _ _).trans (min_le_left _ _)) (h1 f hf N hN K hK),
    smc_traj_mono hC2.le e2 ((min_le_left _ _).trans (min_le_right _ _)) (h2 f hf N hN K hK),
    smc_flux_mono e4 (h4 f hf N hN K hK), fun φ hφ => ?_⟩
  refine le_trans (measure_mono fun Z hZ => ?_)
    ((h3 f hf φ hφ N hN K hK).trans (smc_tail_mono hC3.le e3 (min_le_right _ _) hp))
  exact fun h => hZ (smc_weak_mono e3 Z h)

end ChaosF
