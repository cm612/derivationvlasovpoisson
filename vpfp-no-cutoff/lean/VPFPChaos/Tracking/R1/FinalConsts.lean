module

public import VPFPChaos.Tracking.R1.FinalAux
public import VPFPChaos.Tracking.A3.TrkA3AllClosed

/-!
# Block R1: chosen uniform constants

The constants supplied by the existential prerequisites of the R1 proof
(`trkR1_eta_density_bound`, `trkR1_exists_etaMeasure_density`, `trkA3All_exact`,
`trkR1_H_L2_bound`) are extracted here as named noncomputable constants, so
that the final constant of `trkR1Sample` is chosen once and before the
configuration quantifiers.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A3

/-- Chosen pointwise density constant of `trkR1_eta_density_bound`. -/
noncomputable def trkR1_pointC {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) : ℝ :=
  Classical.choose (trkR1_eta_density_bound hφ)

/-- Positivity of `trkR1_pointC`. -/
lemma trkR1_pointC_pos {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    0 < trkR1_pointC hφ :=
  (Classical.choose_spec (trkR1_eta_density_bound hφ)).1

/-- Pointwise density bound with the chosen constant `trkR1_pointC`. -/
lemma trkR1_pointC_spec {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (x : Pos),
        trkR1_eta φ M X x ≤ trkR1_pointC hφ * M :=
  (Classical.choose_spec (trkR1_eta_density_bound hφ)).2

/-- Chosen measure density constant of `trkR1_exists_etaMeasure_density`. -/
noncomputable def trkR1_measureC {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) : ℝ :=
  Classical.choose (trkR1_exists_etaMeasure_density hφ)

/-- Positivity of `trkR1_measureC`. -/
lemma trkR1_measureC_pos {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    0 < trkR1_measureC hφ :=
  (Classical.choose_spec (trkR1_exists_etaMeasure_density hφ)).1

/-- Measure density bound with the chosen constant `trkR1_measureC`. -/
lemma trkR1_measureC_spec {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N → ∀ (X : Fin N → Pos),
      trkR1_etaMeasure φ M X ≤
        ENNReal.ofReal (trkR1_measureC hφ * M) • (volume : Measure Pos) :=
  (Classical.choose_spec (trkR1_exists_etaMeasure_density hφ)).2

/-- Chosen `L^2` constant of `trkR1_H_L2_bound`. -/
noncomputable def trkR1_HC {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) : ℝ :=
  Classical.choose (trkR1_H_L2_bound hφ)

/-- Positivity of `trkR1_HC`. -/
lemma trkR1_HC_pos {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    0 < trkR1_HC hφ :=
  (Classical.choose_spec (trkR1_H_L2_bound hφ)).1

/-- `L^2` bound with the chosen constant `trkR1_HC`. -/
lemma trkR1_HC_spec {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N → ∀ (X : Fin N → Pos),
      (∫⁻ x : Pos, ENNReal.ofReal (‖trkR1_H φ M X x‖ ^ 2)) ≤
        ENNReal.ofReal (trkR1_HC hφ * M * (trkR1Ell N) ^ 2 *
          trkR1U M (trkR1Ell N) N X) :=
  (Classical.choose_spec (trkR1_H_L2_bound hφ)).2

/-- Chosen coupling constant of `trkA3All_exact`. -/
noncomputable def trkR1_A3C (p : ℝ) (hp1 : 1 < p) (hp2 : p < 3 / 2) : ℝ :=
  Classical.choose (trkA3All_exact p hp1 hp2)

/-- Positivity of `trkR1_A3C`. -/
lemma trkR1_A3C_pos (p : ℝ) (hp1 : 1 < p) (hp2 : p < 3 / 2) :
    0 < trkR1_A3C p hp1 hp2 :=
  (Classical.choose_spec (trkA3All_exact p hp1 hp2)).1

/-- Coupling bound with the chosen constant `trkR1_A3C`. -/
lemma trkR1_A3C_spec (p : ℝ) (hp1 : 1 < p) (hp2 : p < 3 / 2) :
    ∀ (M : ℝ), 0 < M → ∀ (η η' : Measure Pos),
      IsProbabilityMeasure η → IsProbabilityMeasure η' →
      η ≤ ENNReal.ofReal M • (volume : Measure Pos) →
      η' ≤ ENNReal.ofReal M • (volume : Measure Pos) →
      trkA3_lp p (fun x => trkA3_field η x - trkA3_field η' x) ≤
        ENNReal.ofReal (trkR1_A3C p hp1 hp2 * M ^ (1 - 1 / p)) *
          (couplingCost (fun x y : Pos => ENNReal.ofReal (‖x - y‖ ^ p)) η η') ^
            (1 / p) :=
  (Classical.choose_spec (trkA3All_exact p hp1 hp2)).2

end VPFPChaos.Tracking.R1

end
