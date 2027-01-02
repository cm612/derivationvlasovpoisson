module

public import VPFPChaos.Tracking.X2.X2SignedStopped
public import VPFPChaos.Infra.Dynkin.Surviving

/-!
# H2 closing, step A0: autonomous surviving inequality with signed killing rate

Consequence of the signed killed Dynkin identity `trkX2_dynkin_killed_signed_stopped`, with the
gate `1_{s<ζ}`: the surviving mass at `t` is bounded by the gated mass at `s` plus the killed
generator integral. Only `ψ ≥ 0` is used for the sign, so the killing rate may be signed.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The signed killing integral is bounded by `Cc · t`. -/
theorem trkH2c_abs_A_le {ζ : Samp U N → ℝ≥0∞} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    {A : ℝ≥0 → Samp U N → ℝ} (hcb : ∀ u p, |c u p| ≤ Cc)
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (t : ℝ≥0) (p : Samp U N) : |A t p| ≤ Cc * t := by
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hcb 0 p)
  rw [hAdef]
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ), ‖(if live (ζ p) u then c u.toNNReal p else 0)‖ ≤ Cc := by
    intro u _
    rw [Real.norm_eq_abs]
    split_ifs
    · exact hcb _ _
    · simpa using hCc
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h
  exact h

/-- Autonomous surviving inequality with a signed killing rate (non-negative test `ψ`). -/
theorem trkH2c_surv_signed {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ)
    {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
        + ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W) := by
  have hWp := hW.isProbabilityMeasure
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  set G : Samp U N → ℝ := fun p => if (s : ℝ≥0∞) < ζ p then (1 : ℝ) else 0 with hGdef
  have hGm : Measurable[filt s] G := measurable_gate hS.stop s
  have hGb : ∀ p, |G p| ≤ 1 := fun p => by
    rw [hGdef]; dsimp only; split_ifs <;> simp
  have key := VPFPChaos.Tracking.X2.trkX2_dynkin_killed_signed_stopped hW hS hσ hψ hCc hcm hcb
    hAdef hAad hst hGm hGb
  have hYb : ∀ (u : ℝ≥0) (p : Samp U N), |Real.exp (-A u p) * ψ (Z u p)| ≤
      Real.exp (Cc * u) * K := by
    intro u p
    have he : Real.exp (-A u p) ≤ Real.exp (Cc * u) := by
      apply Real.exp_le_exp.2
      have := abs_le.1 (trkH2c_abs_A_le hcb hAdef u p)
      linarith [this.1]
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul he (hψ.bound0 _) (abs_nonneg _) (Real.exp_pos _).le
  have hFb : ∀ (u : ℝ≥0) (p : Samp U N), |(if (u : ℝ≥0∞) < ζ p then Real.exp (-A u p) * ψ (Z u p)
      else 0)| ≤ Real.exp (Cc * u) * K := by
    intro u p
    split_ifs
    · exact hYb u p
    · simp only [abs_zero]
      exact mul_nonneg (Real.exp_pos _).le hK
  have hmeasY : ∀ u : ℝ≥0, Measurable fun p : Samp U N => Real.exp (-A u p) * ψ (Z u p) := by
    intro u
    exact (Real.continuous_exp.measurable.comp
      ((hAad u).mono (filt_le u) le_rfl).neg).mul (measurable_psi_path hS hψ u)
  have hmeasF : ∀ u : ℝ≥0, Measurable fun p : Samp U N =>
      (if (u : ℝ≥0∞) < ζ p then Real.exp (-A u p) * ψ (Z u p) else 0) := by
    intro u
    have hset : MeasurableSet {p : Samp U N | (u : ℝ≥0∞) < ζ p} := by
      have h : {p : Samp U N | (u : ℝ≥0∞) < ζ p} = {p | ζ p ≤ (u : ℝ≥0∞)}ᶜ := by
        ext p; simp [not_le]
      rw [h]; exact filt_le u _ (hS.stop u).compl
    exact Measurable.ite hset (hmeasY u) measurable_const
  have hFtInt : Integrable (fun p => (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p)
      else 0)) (Pr ν W) :=
    integrable_of_abs_le (hmeasF t) (fun p => hFb t p)
  have hGYInt : Integrable (fun p => G p * (Real.exp (-A t p) * ψ (Z t p))) (Pr ν W) := by
    refine integrable_of_abs_le ((hGm.mono (filt_le s) le_rfl).mul (hmeasY t)) (c := Real.exp (Cc * t) * K) fun p => ?_
    rw [abs_mul]
    calc |G p| * |Real.exp (-A t p) * ψ (Z t p)| ≤ 1 * (Real.exp (Cc * t) * K) :=
          mul_le_mul (hGb p) (hYb t p) (abs_nonneg _) zero_le_one
      _ = Real.exp (Cc * t) * K := one_mul _
  have hGt : ∀ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0)
      ≤ G p * (Real.exp (-A t p) * ψ (Z t p)) := by
    intro p
    rw [hGdef]
    dsimp only
    by_cases h : (t : ℝ≥0∞) < ζ p
    · have hs : (s : ℝ≥0∞) < ζ p := lt_of_le_of_lt (by exact_mod_cast hst) h
      rw [if_pos h, if_pos hs, one_mul]
    · rw [if_neg h]
      split_ifs with hs
      · rw [one_mul]
        exact mul_nonneg (Real.exp_pos _).le (hψ0 _) |> fun h' => by simpa using h'
      · simp
  have hGs : ∀ p, G p * (Real.exp (-A s p) * ψ (Z s p)) =
      (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) := by
    intro p
    rw [hGdef]
    dsimp only
    split_ifs <;> simp
  have hint : ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0) ∂(Pr ν W) := by
    congr 1
    ext p
    rw [hGdef]
    dsimp only
    by_cases h : (s : ℝ≥0∞) < ζ p
    · rw [if_pos h, one_mul]
    · rw [if_neg h, zero_mul, integral_live_eq_zero hst p h]
  have hFs_eq : ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W) := by
    congr 1
    ext p
    exact hGs p
  have h1 := integral_mono hFtInt hGYInt hGt
  linarith [key, hint, hFs_eq, h1]

end VPFPChaos.Tracking.H2.Close
