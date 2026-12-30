module

public import ChaosF.Setting.Law
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ChaosF.Final.ExtrasDefs
public import ChaosF.Final.Statement
public import ChaosF.Final.Proofs.FluxTop
public import ChaosF.Final.Proofs.FluxFix
public import ChaosF.Final.Proofs.FluxIntg
public import ChaosF.Final.Proofs.CrwTop
public import ChaosF.Final.Proofs.GwkE
public import ChaosF.Final.Proofs.GwkF
public import ChaosF.Final.Proofs.WpoM
public import ChaosF.Final.Proofs.WeaMain

/-! # Part F: three further statements of Section 1

* `main_flux`: the flux correction for the first marginal, `flux:eq` (`Coulomb-739.tex` L11504-11517, proof L11518-11575;
  summary L183-191): `J_N` exists as an `L^1` field with the representation by the two-particle marginal, the equation
  `(∂_t + v·∇_x + E_N·∇_v) g_N = -∇_v·J_N` in distributions on `(0,T) × ℝ⁶`, `∫_0^T ‖J_N‖_1 ≤ C D`,
  `sup_t ‖J_N(t)‖_1 ≤ C (D + p² M/N)`, `D = N^{-1/3}`, `M = q/ε²`;
* `main_core_work`: `corework:bound` (L11466-11485): with probability `≥ 1 - C e^{-cp}`,
  `q ∫_0^T ∑_{i<j, r_ij ≤ ε} F_ij ω_ij dt ≤ C ε` (`F_ij = q |K_ε(x_ij)|`, `ω_ij = min(1, r_ij + |w_ij|)`), and, on the same
  event, for every measurable vector test `A_t` with `‖A_t‖_∞ + Lip(A_t) ≤ 1` the part of
  `q ∫_0^t ∑_{i<j} F_ij n_ij · (A_u(Z_i) - A_u(Z_j)) du` coming from `r_ij ≤ ε` is `≤ C ε` uniformly in `t ≤ T`;
* `main_weak`: Corollary `weak:result` (L11583-11600): `|⟨ν_N(t),φ_t⟩ - ⟨ν_N(0),φ_0⟩ - ∫_0^t ⟨ν_N(u), L_f φ_u⟩ du| ≤ C_φ p/N`
  for all `t ≤ T` with probability `≥ 1 - C_φ e^{-c_φ p}`; the constants depend on `φ` only through the bound `K` of the class `WeakTest`.

Conventions as in `Setting/Law.lean`: no `sSup`, outer measures for the bad events, `ℝ≥0∞` integrals for the `L^1` bounds (no junk
value of a non-integrable Bochner integral), Bochner integrals only of integrable functions (checked in the docstrings).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The small-scale pair counts, from the run and the inner lists. -/
theorem small_input (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∀ T pad Cf cf a : ℝ, 0 < a → ChaosF.Proofs.TrjSmallStmt ζ T pad Cf cf a :=
  fun T pad Cf cf a ha => ChaosF.Proofs.trj_small χ hχ ζ hζ T pad Cf cf a ha
    (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha)
    (fun χ hχ T pad Cf cf a ha r hr => S4.inner_lists χ hχ T pad Cf cf a ha r hr)

/-- `flux:eq`, same quantifiers as `main_result`. -/
theorem main_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N), FluxConclusion ζ β T C f N hN := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  have hsmall := small_input χ hχ ζ hζ
  exact ChaosF.main_flux_of ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc (main_result ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc)
    (ChaosF.Proofs.fli_int ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc stop_removed
      (fun T pad Cf cf a ha => ChaosF.Proofs.trj_near ζ hζ T pad Cf cf a ha (fun a' ha' => hsmall T pad Cf cf a' ha')
        (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha))
      (fun T pad Cf cf a ha => ChaosF.Proofs.trw_far T pad Cf cf a ha))
    (ChaosF.Proofs.flf_fix ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc stop_removed)

/-- `corework:bound` and its consequence: the bad event has probability (outer measure) at most `C e^{-cp}`. -/
theorem main_core_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ CoreWorkGood ζ β T C Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  exact ChaosF.Proofs.crw_main ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc
    (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha)
    (fun ζ hζ χ hχ T pad Cf cf a ha r hr => omitted_work ζ hζ χ hχ T pad Cf cf a ha r hr)
    (small_input χ hχ ζ hζ T pad) stop_removed

/-- Corollary `weak:result`: constants `C, c` depend on the data and on the bound `K` of the test. -/
theorem main_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨C₁, _, hl⟩ := ChaosData.logLipX T pad C₀ c₀
  exact wea_main ζ hζ β hβ T pad C₀ c₀ K hT hpad hC hc hK
    (ChaosF.Proofs.wpo_weak_of_pot ζ hζ β hβ T pad C₀ c₀ K hT hpad hC hc hK fun _ _ =>
      gwk_workpot
        (gwk_near_of_frame hζ (fun f hf => ⟨hf.toBaseData, hl f hf⟩) fun Cf cf a ha => near_work ζ hζ χ hχ T pad Cf cf a ha)
        (gwk_outer_of_frame hζ (fun f hf => ⟨hf.toBaseData, hl f hf⟩) fun Cf cf => outer_work χ hχ T pad Cf cf)
        stop_removed hζ hχ hβ hT hpad)

end ChaosF
