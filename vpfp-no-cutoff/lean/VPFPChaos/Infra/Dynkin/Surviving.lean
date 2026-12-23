module

public import VPFPChaos.Infra.Dynkin.Formula
public import Mathlib.Probability.Distributions.Exponential

/-!
# Surviving mass, the marginal inequality and the clock (blueprint D10)

The surviving-mass inequality `dynkin_surviving` is derived from the killed Dynkin formula
`dynkin_killed` with the gate `G = 1_{s<ζ}`. Finite initial measures are reduced to probability
measures by rescaling (`Pr_smul_left`, `stoppedSys_smul`).
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section Surviving

variable {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
  {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
  {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}
  {ψ : (Fin k → Phase) → ℝ} {K : ℝ}

/-- Joint measurability of `genK` along measurable state and drift maps on `ℝ × Samp`. -/
theorem measurable_genK_joint (hψ : IsC3b ψ K) (σ : ℝ)
    {g : ℝ × Samp U N → Fin k → Phase} {h : ℝ × Samp U N → Fin k → Pos}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable fun q : ℝ × Samp U N => genK σ ψ (g q) (h q) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hc : Continuous fun x : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ x.1 x.2 :=
    continuous_genK hψ2 σ
  have hcomp := hc.measurable.comp (hg.prodMk hh)
  exact hcomp

open Classical

/-- The indicator of `{s < ζ}` is `filt s`-measurable, since `ζ` is a stopping time. -/
theorem measurable_gate (hζ : IsStopTime ζ) (s : ℝ≥0) :
    Measurable[filt s] (fun p : Samp U N => if (s : ℝ≥0∞) < ζ p then (1 : ℝ) else 0) := by
  have hset : MeasurableSet[filt s] {p : Samp U N | (s : ℝ≥0∞) < ζ p} := by
    have h : {p : Samp U N | (s : ℝ≥0∞) < ζ p} = {p | ζ p ≤ (s : ℝ≥0∞)}ᶜ := by
      ext p
      simp [not_le]
    rw [h]
    exact (hζ s).compl
  exact Measurable.ite hset measurable_const measurable_const

/-- The killed generator term on `{s < ζ}` vanishes if the gate is closed at `s`. -/
theorem integral_live_eq_zero {s t : ℝ≥0} (hst : s ≤ t) (p : Samp U N)
    (h : ¬ (s : ℝ≥0∞) < ζ p) (F : ℝ → ℝ) :
    ∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then F u else 0) = 0 := by
  have hz : ∀ u ∈ Set.uIcc (s : ℝ) (t : ℝ), (if live (ζ p) u then F u else 0) = 0 := by
    intro u hu
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu
    have hsu : s ≤ u.toNNReal := by
      have h' : (s : ℝ).toNNReal ≤ u.toNNReal := Real.toNNReal_le_toNNReal hu.1
      rwa [Real.toNNReal_coe] at h'
    have hn : ¬ ((u.toNNReal : ℝ≥0∞) < ζ p) :=
      not_lt.2 (le_trans (not_lt.1 h) (ENNReal.coe_le_coe.2 hsu))
    simp only [live, hn, ↓reduceIte]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => hz u hu)]
  simp

/-- The surviving-mass inequality for a probability initial measure (blueprint D10). -/
theorem dynkin_surviving_prob [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
        + ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W) := by
  have := hW.isProbabilityMeasure
  set G : Samp U N → ℝ := fun p => if (s : ℝ≥0∞) < ζ p then (1 : ℝ) else 0 with hGdef
  have hGm : Measurable[filt s] G := measurable_gate hS.stop s
  have hGm' : Measurable G := hGm.mono (filt_le s) le_rfl
  have hGb : ∀ p, |G p| ≤ 1 := fun p => by
    rw [hGdef]
    dsimp only
    split_ifs <;> simp
  have hGnn : ∀ p, 0 ≤ G p := fun p => by
    rw [hGdef]
    dsimp only
    split_ifs <;> norm_num
  have key := dynkin_killed_prob hW hS hσ hc hψ hst hGm hGb
  have hF : ∀ r : ℝ≥0, Integrable (fun p => G p * (Real.exp (-A r p) * ψ (Z r p))) (Pr ν W) := by
    intro r
    refine integrable_of_abs_le (hGm'.mul ((Real.continuous_exp.measurable.comp
      (measurable_A_path hc r).neg).mul (measurable_psi_path hS hψ r)))
      (c := 1 * (1 * K)) fun p => ?_
    have he := (expA_bounds hc r p).2
    have he0 := (expA_bounds hc r p).1
    have hψb := hψ.bound0 (Z r p)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hGb p) (mul_le_mul he hψb (abs_nonneg _) zero_le_one)
      (by positivity) zero_le_one
  have hLHS : ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => ?_) (hF t) (ae_of_all _ fun p => ?_)
    · by_cases h : (t : ℝ≥0∞) < ζ p
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (Real.exp_pos _).le (hψ0 _)
      · simp only [h, ↓reduceIte]
        simp
    · by_cases h : (t : ℝ≥0∞) < ζ p
      · have hs : (s : ℝ≥0∞) < ζ p := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) h
        have hG1 : G p = 1 := by rw [hGdef]; simp [hs]
        simp only [h, ↓reduceIte, hG1, one_mul, le_refl]
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (hGnn p) (mul_nonneg (Real.exp_pos _).le (hψ0 _))
  have hI : ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W)
      = ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W) := by
    congr 1
    funext p
    by_cases h : (s : ℝ≥0∞) < ζ p
    · have hG1 : G p = 1 := by rw [hGdef]; simp [h]
      rw [hG1, one_mul]
    · have hG0 : G p = 0 := by rw [hGdef]; simp [h]
      rw [hG0, zero_mul]
      exact (integral_live_eq_zero hst p h _).symm
  have hRHS1 : ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
      = ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W) := by
    congr 1
    funext p
    by_cases h : (s : ℝ≥0∞) < ζ p
    · have hG1 : G p = 1 := by rw [hGdef]; simp [h]
      rw [hG1, one_mul]
      simp [h]
    · have hG0 : G p = 0 := by rw [hGdef]; simp [h]
      rw [hG0, zero_mul]
      simp [h]
  linarith [hLHS, key, hI, hRHS1]

/-- The surviving-mass inequality (blueprint D10) for a finite initial measure and `0 ≤ σ`. -/
theorem dynkin_surviving [IsFiniteMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
        + ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
            else 0)) ∂(Pr ν W) := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · simp
  · have h0 : ν Set.univ ≠ 0 := fun h => hν0 (Measure.measure_univ_eq_zero.1 h)
    have htop : ν Set.univ ≠ ∞ := measure_ne_top ν _
    set a : ℝ≥0∞ := ν Set.univ with ha
    have hsc : a • ((a⁻¹) • ν) = ν := by
      rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
    have hprob : IsProbabilityMeasure ((a⁻¹) • ν) :=
      ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]⟩
    have hS' : StoppedSys hk σ ((a⁻¹) • ν) W ζ Z b C M := stoppedSys_smul hW hS _
    have key := dynkin_surviving_prob hW hS' hσ hc hψ hψ0 hst
    have hP : (Pr ν W : Measure (Samp U N)) = a • (Pr ((a⁻¹) • ν) W : Measure (Samp U N)) := by
      have := Pr_smul_left (N := N) hW a ((a⁻¹) • ν)
      rw [hsc] at this
      exact this
    rw [hP]
    simp only [integral_smul_measure]
    rw [← smul_add]
    exact smul_le_smul_of_nonneg_left key ENNReal.toReal_nonneg

/-- The unnormalised law at time `t` of the first `k` particles, killed at rate `A` and stopped
at `ζ`: the push-forward by `Z t` of the density `1_{t<ζ} exp(-A t)` (blueprint D10). -/
noncomputable def survMeasure (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ) (t : ℝ≥0) :
    Measure (Fin k → Phase) :=
  ((Pr ν W : Measure (Samp U N)).withDensity fun p =>
      ENNReal.ofReal (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) else 0)).map (Z t)

/-- Integration against the surviving measure, for measurable integrands (no bound needed). -/
theorem integral_survMeasure_meas (t : ℝ≥0) (hZ : Measurable (Z t)) (hζ : Measurable ζ)
    (hA : Measurable (A t)) {f : (Fin k → Phase) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂(survMeasure ν W ζ Z A t)
      = ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * f (Z t p) else 0) ∂(Pr ν W) := by
  have hset : MeasurableSet {p : Samp U N | (t : ℝ≥0∞) < ζ p} :=
    measurableSet_lt measurable_const hζ
  have hdens : Measurable fun p : Samp U N =>
      ENNReal.ofReal (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) else 0) :=
    ENNReal.measurable_ofReal.comp
      (Measurable.ite hset (Real.continuous_exp.measurable.comp hA.neg) measurable_const)
  rw [survMeasure, integral_map hZ.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
  congr 1
  funext p
  by_cases h : (t : ℝ≥0∞) < ζ p
  · simp only [h, ↓reduceIte, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · simp [h]

/-- Integration against the surviving measure (blueprint D10). The bound `hB` is not needed. -/
theorem integral_survMeasure (t : ℝ≥0) (hZ : Measurable (Z t)) (hζ : Measurable ζ)
    (hA : Measurable (A t)) {f : (Fin k → Phase) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) :
    ∫ z, f z ∂(survMeasure ν W ζ Z A t)
      = ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * f (Z t p) else 0) ∂(Pr ν W) :=
  integral_survMeasure_meas t hZ hζ hA hf

end Surviving

section Marginal

open Classical

variable {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
  {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
  {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}
  {ψ : (Fin k → Phase) → ℝ} {K : ℝ}

/-- The drift-independent part of the generator, `genK` minus the drift-`b0` part, equals the
inner-product sum. -/
theorem genK_sub_drift (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (z : Fin k → Phase)
    (β γ : Fin k → Pos) :
    genK σ ψ z β - genK σ ψ z γ = ∑ i : Fin k,
      inner ℝ (β i - γ i) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  rw [genK_split σ z β, genK_split σ z γ]
  simp only [inner_sub_left, Finset.sum_sub_distrib]
  ring

/-- The transport part of the marginal integrand, on the live set. -/
noncomputable def margX (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ)
    (b0 : (Fin k → Phase) → Fin k → Pos) (c' : (Fin k → Phase) → ℝ) (u : ℝ) (p : Samp U N) :
    ℝ :=
  if live (ζ p) u then Real.exp (-A u.toNNReal p) *
    (genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p)) - c' (Z u.toNNReal p) * ψ (Z u.toNNReal p))
  else 0

/-- The drift-correction part of the marginal integrand, on the live set. -/
noncomputable def margY (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (b0 : (Fin k → Phase) → Fin k → Pos) (u : ℝ)
    (p : Samp U N) : ℝ :=
  if live (ζ p) u then Real.exp (-A u.toNNReal p) *
    (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p)))
  else 0

/-- Pointwise domination of the killed integrand by the sum of the two parts. -/
theorem integrand_le_margin (hψ0 : ∀ z, 0 ≤ ψ z) (c' : (Fin k → Phase) → ℝ)
    (hc' : ∀ (u : ℝ≥0) p,
    (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p) (b0 : (Fin k → Phase) → Fin k → Pos)
    (u : ℝ) (p : Samp U N) :
    (if live (ζ p) u then Real.exp (-A u.toNNReal p) * (genK σ ψ (Z u.toNNReal p)
        (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)
      ≤ margX σ ψ ζ Z A b0 c' u p + margY σ ψ ζ Z A b b0 u p := by
  unfold margX margY
  by_cases h : live (ζ p) u
  · simp only [h, ↓reduceIte]
    have hcl := hc' u.toNNReal p h
    have hcψ : (c' (Z u.toNNReal p) - c u.toNNReal p) * ψ (Z u.toNNReal p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hψ0 _)
    have hid : genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p)
        = (genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p))
            - c' (Z u.toNNReal p) * ψ (Z u.toNNReal p))
          + (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p)))
          + (c' (Z u.toNNReal p) - c u.toNNReal p) * ψ (Z u.toNNReal p) := by ring
    rw [hid, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · simp only [h, ↓reduceIte, add_zero, le_refl]

/-- The killed-generator bound on the live set, uniform in the marginal integrands. -/
theorem abs_cpsi_le (hψ : IsC3b ψ K) (hc : KillRate ζ c Cc A)
    (c' : (Fin k → Phase) → ℝ) (hc'0 : ∀ z, 0 ≤ c' z)
    (hc' : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p) (u : ℝ≥0) (p : Samp U N)
    (h : (u : ℝ≥0∞) < ζ p) : |c' (Z u p) * ψ (Z u p)| ≤ Cc * K := by
  have hC0 : 0 ≤ Cc := (hc'0 _).trans ((hc' u p h).trans (hc.bdd u p))
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  rw [abs_mul, abs_of_nonneg (hc'0 _)]
  exact mul_le_mul ((hc' u p h).trans (hc.bdd u p)) (hψ.bound0 _) (abs_nonneg _) hC0

/-- Bound on the transport part `margX`. -/
theorem abs_margX_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (b0 : (Fin k → Phase) → Fin k → Pos) (c' : (Fin k → Phase) → ℝ)
    (hb0b : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → ∀ i, ‖b0 (Z u p) i‖ ≤ C)
    (hc'0 : ∀ z, 0 ≤ c' z) (hc' : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p)
    (u : ℝ) (p : Samp U N) :
    |margX σ ψ ζ Z A b0 c' u p| ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hCc : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have hBnd : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
    have hM : 0 ≤ M + C + 3 * |σ| := by
      have := hS.M_nonneg
      have := hS.C_nonneg
      positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) :=
      mul_nonneg (mul_nonneg hk0 hK) hM
    exact add_nonneg h1 (mul_nonneg hCc hK)
  unfold margX
  by_cases h : live (ζ p) u
  · simp only [h, ↓reduceIte]
    have hl : (u.toNNReal : ℝ≥0∞) < ζ p := h
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have he := (expA_bounds hc u.toNNReal p).2
    have hg := abs_genK_le hψ σ (Z u.toNNReal p) (b0 (Z u.toNNReal p))
      (fun i => hS.v_bdd p u.toNNReal i hl) (fun i => hb0b u.toNNReal p hl i)
    have hcp := abs_cpsi_le hψ hc c' hc'0 hc' u.toNNReal p hl
    have hX : |genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p))
        - c' (Z u.toNNReal p) * ψ (Z u.toNNReal p)| ≤
        (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
      (abs_sub _ _).trans (add_le_add hg hcp)
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by rw [one_mul]; exact hX)
  · simp only [h, ↓reduceIte, abs_zero]
    exact hBnd

/-- Bound on the drift-correction part `margY`. -/
theorem abs_margY_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (b0 : (Fin k → Phase) → Fin k → Pos) (u : ℝ) (p : Samp U N)
    (hb0b : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → ∀ i, ‖b0 (Z u p) i‖ ≤ C) :
    |margY σ ψ ζ Z A b b0 u p| ≤ 2 * ((k : ℝ) * K * (M + C + 3 * |σ|)) := by
  unfold margY
  by_cases h : live (ζ p) u
  · simp only [h, ↓reduceIte]
    have hl : (u.toNNReal : ℝ≥0∞) < ζ p := h
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have he := (expA_bounds hc u.toNNReal p).2
    have hg1 := abs_genK_le hψ σ (Z u.toNNReal p) (b u.toNNReal p)
      (fun i => hS.v_bdd p u.toNNReal i hl) (fun i => hS.b_bdd p u.toNNReal i hl)
    have hg2 := abs_genK_le hψ σ (Z u.toNNReal p) (b0 (Z u.toNNReal p))
      (fun i => hS.v_bdd p u.toNNReal i hl) (fun i => hb0b u.toNNReal p hl i)
    have hX : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p))| ≤
        2 * ((k : ℝ) * K * (M + C + 3 * |σ|)) := by
      have := (abs_sub _ _).trans (add_le_add hg1 hg2)
      linarith
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by rw [one_mul]; exact hX)
  · simp only [h, ↓reduceIte, abs_zero]
    have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
    have hM : 0 ≤ M + C + 3 * |σ| := by
      have := hS.M_nonneg
      have := hS.C_nonneg
      positivity
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) :=
      mul_nonneg (mul_nonneg hk0 hK) hM
    linarith

/-- The sum of the two marginal parts. -/
noncomputable def margH (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (b0 : (Fin k → Phase) → Fin k → Pos)
    (c' : (Fin k → Phase) → ℝ) (u : ℝ) (p : Samp U N) : ℝ :=
  margX σ ψ ζ Z A b0 c' u p + margY σ ψ ζ Z A b b0 u p

/-- Bound on the full killed integrand on the live set. -/
theorem abs_killed_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (u : ℝ) (p : Samp U N) :
    |(if live (ζ p) u then Real.exp (-A u.toNNReal p) * (genK σ ψ (Z u.toNNReal p)
        (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)|
      ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hCc : 0 ≤ Cc := (hc.nonneg 0 p).trans (hc.bdd 0 p)
  have hM : 0 ≤ M + C + 3 * |σ| := by
    have := hS.M_nonneg
    have := hS.C_nonneg
    positivity
  have hBnd : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
    add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) hM) (mul_nonneg hCc hK)
  by_cases h : live (ζ p) u
  · simp only [h, ↓reduceIte]
    have hl : (u.toNNReal : ℝ≥0∞) < ζ p := h
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have he := (expA_bounds hc u.toNNReal p).2
    have hg := abs_genK_le hψ σ (Z u.toNNReal p) (b u.toNNReal p)
      (fun i => hS.v_bdd p u.toNNReal i hl) (fun i => hS.b_bdd p u.toNNReal i hl)
    have hc0 : |c u.toNNReal p * ψ (Z u.toNNReal p)| ≤ Cc * K := by
      rw [abs_mul, abs_of_nonneg (hc.nonneg _ _)]
      exact mul_le_mul (hc.bdd _ _) (hψ.bound0 _) (abs_nonneg _) hCc
    have hX : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p)| ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
      (abs_sub _ _).trans (add_le_add hg hc0)
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by rw [one_mul]; exact hX)
  · simp only [h, ↓reduceIte, abs_zero]
    exact hBnd

/-- An interval integral of a function bounded by `C` is bounded by `C (t - s)`. -/
theorem abs_intInt_le {F : ℝ → Samp U N → ℝ} {C : ℝ} (hF : ∀ u p, |F u p| ≤ C)
    {s t : ℝ} (hst : s ≤ t) (p : Samp U N) :
    |∫ u in s..t, F u p| ≤ C * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := s) (b := t) (C := C)
    (f := fun u => F u p) (ae_of_all _ fun u _ => by
      rw [Real.norm_eq_abs]
      exact hF u p)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h
  exact h

/-- Measurability of the drift along the live time argument. -/
theorem measurable_driftU (hS : StoppedSys hk σ ν W ζ Z b C M) :
    Measurable fun q : ℝ × Samp U N => b q.1.toNNReal q.2 :=
  hS.b_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

/-- Joint measurability of the transport part. -/
theorem measurable_margX (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (b0 : (Fin k → Phase) → Fin k → Pos) (hb0 : Measurable b0)
    (c' : (Fin k → Phase) → ℝ) (hc'm : Measurable c') :
    Measurable fun q : ℝ × Samp U N => margX σ ψ ζ Z A b0 c' q.1 q.2 := by
  have hZ : Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 := measurable_jointZ hS
  have hg : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b0 (Z q.1.toNNReal q.2)) :=
    measurable_genK_joint hψ σ hZ (hb0.comp hZ)
  have hcψ : Measurable fun q : ℝ × Samp U N => c' (Z q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2) :=
    (hc'm.comp hZ).mul (hψ.contDiff.continuous.measurable.comp hZ)
  have hexp : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) :=
    Real.continuous_exp.measurable.comp (measurable_jointA hc).neg
  have hin : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) *
      (genK σ ψ (Z q.1.toNNReal q.2) (b0 (Z q.1.toNNReal q.2))
        - c' (Z q.1.toNNReal q.2) * ψ (Z q.1.toNNReal q.2)) :=
    hexp.mul (hg.sub hcψ)
  exact Measurable.ite (measurableSet_jointLive hS) hin measurable_const

/-- Joint measurability of the drift-correction part. -/
theorem measurable_margY (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (b0 : (Fin k → Phase) → Fin k → Pos) (hb0 : Measurable b0) :
    Measurable fun q : ℝ × Samp U N => margY σ ψ ζ Z A b b0 q.1 q.2 := by
  have hZ : Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 := measurable_jointZ hS
  have hg1 : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
    measurable_genK_joint hψ σ hZ (measurable_jointB hS)
  have hg2 : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b0 (Z q.1.toNNReal q.2)) :=
    measurable_genK_joint hψ σ hZ (hb0.comp hZ)
  have hexp : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) :=
    Real.continuous_exp.measurable.comp (measurable_jointA hc).neg
  have hin : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) *
      (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
        - genK σ ψ (Z q.1.toNNReal q.2) (b0 (Z q.1.toNNReal q.2))) :=
    hexp.mul (hg1.sub hg2)
  exact Measurable.ite (measurableSet_jointLive hS) hin measurable_const

/-- Joint measurability of the full killed integrand. -/
theorem measurable_killed (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) :
    Measurable fun q : ℝ × Samp U N => (if live (ζ q.2) q.1 then Real.exp (-A q.1.toNNReal q.2)
        * (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)) else 0) := by
  have hg : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) := measurable_jointGen hS hψ
  have hcψ : Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2) :=
    (measurable_jointC hc).mul (hψ.contDiff.continuous.measurable.comp (measurable_jointZ hS))
  have hexp : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) :=
    Real.continuous_exp.measurable.comp (measurable_jointA hc).neg
  have hin : Measurable fun q : ℝ × Samp U N => Real.exp (-A q.1.toNNReal q.2) *
      (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
        - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)) :=
    hexp.mul (hg.sub hcψ)
  exact Measurable.ite (measurableSet_jointLive hS) hin measurable_const

/-- Integrability of a bounded measurable function of the path. -/
theorem integrable_bdd_path [IsFiniteMeasure (Pr ν W : Measure (Samp U N))]
    {f : Samp U N → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Integrable f (Pr ν W : Measure (Samp U N)) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    exact hC p)

/-- The marginal inequality (blueprint D10), for a finite initial measure and `0 ≤ σ`. The
hypothesis `hσ` is an accepted correction (needed by the surviving-mass inequality). -/
theorem dynkin_marginal [IsFiniteMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t)
    (b0 : (Fin k → Phase) → Fin k → Pos) (hb0 : Measurable b0)
    (hb0b : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → ∀ i, ‖b0 (Z u p) i‖ ≤ C)
    (c' : (Fin k → Phase) → ℝ) (hc'm : Measurable c') (hc'0 : ∀ z, 0 ≤ c' z)
    (hc' : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p) :
    ∫ z, ψ z ∂(survMeasure ν W ζ Z A t) ≤ ∫ z, ψ z ∂(survMeasure ν W ζ Z A s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK σ ψ z (b0 z) - c' z * ψ z) ∂(survMeasure ν W ζ Z A u.toNNReal))
          + ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
              ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
                (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
                  ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W)) := by
  have := hW.isProbabilityMeasure
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hst
  have hζm : Measurable ζ := measurable_zeta hS
  have hZt : ∀ r : ℝ≥0, Measurable (Z r) := fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hcont : Continuous fun x : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ x.1 x.2 :=
    continuous_genK hψ2 σ
  have hgz : Measurable fun z : Fin k → Phase => genK σ ψ z (b0 z) := by
    have hcomp := hcont.measurable.comp (measurable_id.prodMk hb0)
    exact hcomp
  have hfz : Measurable fun z : Fin k → Phase => genK σ ψ z (b0 z) - c' z * ψ z :=
    hgz.sub (hc'm.mul hψm)
  -- bounds
  have hFb : ∀ (u : ℝ) (p : Samp U N), |(if live (ζ p) u then Real.exp (-A u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
      else 0)| ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K :=
    fun u p => abs_killed_le hS hψ hc u p
  have hHb : ∀ (u : ℝ) (p : Samp U N), |margH σ ψ ζ Z A b b0 c' u p|
      ≤ ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) + 2 * ((k : ℝ) * K * (M + C + 3 * |σ|)) :=
    fun u p => by
      unfold margH
      exact (abs_add_le _ _).trans (add_le_add (abs_margX_le hS hψ hc b0 c' hb0b hc'0 hc' u p)
        (abs_margY_le hS hψ hc b0 u p hb0b))
  -- measurability on the product
  have hFm := measurable_killed hS hψ hc
  have hHm : Measurable fun q : ℝ × Samp U N => margH σ ψ ζ Z A b b0 c' q.1 q.2 := by
    unfold margH
    exact (measurable_margX hS hψ hc b0 hb0 c' hc'm).add (measurable_margY hS hψ hc b0 hb0)
  -- interval integrability in `u` for fixed `p`
  have hintF : ∀ p : Samp U N, IntervalIntegrable (fun u : ℝ => (if live (ζ p) u then
      Real.exp (-A u.toNNReal p) * (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) MeasureTheory.volume (s : ℝ) (t : ℝ) :=
    fun p => IntervalIntegrable.mono_fun' (intervalIntegrable_const
      (c := (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K))
      ((hFm.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable)
      (ae_of_all _ fun u => by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hFb u p)
  have hintH : ∀ p : Samp U N, IntervalIntegrable (fun u : ℝ => margH σ ψ ζ Z A b b0 c' u p)
      MeasureTheory.volume (s : ℝ) (t : ℝ) :=
    fun p => IntervalIntegrable.mono_fun' (intervalIntegrable_const
      (c := ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) + 2 * ((k : ℝ) * K * (M + C + 3 * |σ|))))
      ((hHm.comp (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable)
      (ae_of_all _ fun u => by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hHb u p)
  -- step 1: the surviving-mass inequality
  have h1 := dynkin_surviving hW hS hσ hc hψ hψ0 hst
  have eT := integral_survMeasure (ν := ν) (W := W) t (hZt t) hζm (measurable_A_path hc t) hψm (B := K) hψ.bound0
  have eS := integral_survMeasure (ν := ν) (W := W) s (hZt s) hζm (measurable_A_path hc s) hψm (B := K) hψ.bound0
  -- step 2: the u-integrand is the marginal part
  have hU : ∀ u : ℝ, ((∫ z, (genK σ ψ z (b0 z) - c' z * ψ z) ∂(survMeasure ν W ζ Z A u.toNNReal))
          + ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
              ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
                (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
                  ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W))
        = ∫ p, margH σ ψ ζ Z A b b0 c' u p ∂(Pr ν W) := by
    intro u
    rw [integral_survMeasure_meas u.toNNReal (hZt _) hζm (measurable_A_path hc _) hfz]
    have hXm : Measurable fun p : Samp U N => margX σ ψ ζ Z A b0 c' u p :=
      (measurable_margX hS hψ hc b0 hb0 c' hc'm).comp (measurable_const.prodMk measurable_id)
    have hYm : Measurable fun p : Samp U N => margY σ ψ ζ Z A b b0 u p :=
      (measurable_margY hS hψ hc b0 hb0).comp (measurable_const.prodMk measurable_id)
    have hXi := integrable_bdd_path (ν := ν) (W := W) hXm (C := (k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)
      (fun p => abs_margX_le hS hψ hc b0 c' hb0b hc'0 hc' u p)
    have hYi := integrable_bdd_path (ν := ν) (W := W) hYm (C := 2 * ((k : ℝ) * K * (M + C + 3 * |σ|)))
      (fun p => abs_margY_le hS hψ hc b0 u p hb0b)
    have hXeq : (∫ p, (if (u.toNNReal : ℝ≥0∞) < ζ p then Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b0 (Z u.toNNReal p))
            - c' (Z u.toNNReal p) * ψ (Z u.toNNReal p)) else 0) ∂(Pr ν W))
        = ∫ p, margX σ ψ ζ Z A b0 c' u p ∂(Pr ν W) := by
      congr 1
      funext p
      unfold margX live
      by_cases h : (u.toNNReal : ℝ≥0∞) < ζ p <;> simp [h]
    have hYeq : (∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
            (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
              ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W))
        = ∫ p, margY σ ψ ζ Z A b b0 u p ∂(Pr ν W) := by
      congr 1
      funext p
      unfold margY
      by_cases h : live (ζ p) u <;> simp [h, genK_sub_drift]
    rw [hXeq, hYeq]
    unfold margH
    rw [integral_add hXi hYi]
  have hUint : ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK σ ψ z (b0 z) - c' z * ψ z) ∂(survMeasure ν W ζ Z A u.toNNReal))
          + ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
              ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
                (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
                  ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W))
        = ∫ u in (s : ℝ)..(t : ℝ), ∫ p, margH σ ψ ζ Z A b b0 c' u p ∂(Pr ν W) :=
    intervalIntegral.integral_congr (fun u _ => hU u)
  -- step 3: Fubini on `Pr ⊗ Lebesgue` over `[s, t]`
  have hint : Integrable (Function.uncurry fun (p : Samp U N) (u : ℝ) => margH σ ψ ζ Z A b b0 c' u p)
      ((Pr ν W : Measure (Samp U N)).prod (MeasureTheory.volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)))) := by
    refine Integrable.of_bound (μ := (Pr ν W : Measure (Samp U N)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))))
      (hHm.comp measurable_swap).aestronglyMeasurable
      (((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)
        + 2 * ((k : ℝ) * K * (M + C + 3 * |σ|))) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    exact hHb q.2 q.1
  have hswap : ∫ p, (∫ u in (s : ℝ)..(t : ℝ), margH σ ψ ζ Z A b b0 c' u p ∂volume) ∂(Pr ν W)
      = ∫ u in (s : ℝ)..(t : ℝ), ∫ p, margH σ ψ ζ Z A b b0 c' u p ∂(Pr ν W) := by
    simp only [intervalIntegral.integral_of_le hst']
    exact integral_integral_swap (f := fun (p : Samp U N) (u : ℝ) => margH σ ψ ζ Z A b b0 c' u p) hint
  -- step 4: monotonicity in `p`, pointwise in `u`
  have hmono : ∫ p, (∫ u in (s : ℝ)..(t : ℝ), (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
        (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
        else 0)) ∂(Pr ν W)
      ≤ ∫ p, (∫ u in (s : ℝ)..(t : ℝ), margH σ ψ ζ Z A b b0 c' u p) ∂(Pr ν W) := by
    refine integral_mono ?_ ?_ (fun p => intervalIntegral.integral_mono_on hst'
      (hintF p) (hintH p) (fun u _ => integrand_le_margin hψ0 c' hc' b0 u p))
    · refine integrable_bdd_path (C := ((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K) * ((t : ℝ) - s))
        ?_ fun p => abs_intInt_le (F := fun u p => (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
          else 0)) hFb hst' p
      exact measurable_intervalIntegral_path (F := fun q : ℝ × Samp U N => (if live (ζ q.2) q.1 then
        Real.exp (-A q.1.toNNReal q.2) * (genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2)
          - c q.1.toNNReal q.2 * ψ (Z q.1.toNNReal q.2)) else 0)) hFm hst'
    · refine integrable_bdd_path (C := (((k : ℝ) * K * (M + C + 3 * |σ|) + Cc * K)
          + 2 * ((k : ℝ) * K * (M + C + 3 * |σ|))) * ((t : ℝ) - s)) ?_ fun p =>
        abs_intInt_le (F := fun u p => margH σ ψ ζ Z A b b0 c' u p) hHb hst' p
      exact measurable_intervalIntegral_path (F := fun q : ℝ × Samp U N =>
        margH σ ψ ζ Z A b b0 c' q.1 q.2) hHm hst'
  -- step 5: assemble
  rw [hUint, eT, eS, ← hswap]
  linarith [h1, hmono]

end Marginal

section Clock

variable {N : ℕ} {W : Measure C(ℝ≥0, Pos)}

/-- Tail of the unit exponential: `P(a < e) = exp(-a)` for `a ≥ 0`. -/
theorem expMeasure_real_Ioi {a0 : ℝ} (h : 0 ≤ a0) :
    (expMeasure 1).real (Set.Ioi a0) = Real.exp (-a0) := by
  have hP : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hc := cdf_expMeasure_eq (r := 1) one_pos a0
  simp only [h, ↓reduceIte] at hc
  have hcdf : cdf (expMeasure 1) a0 = (expMeasure 1).real (Set.Iic a0) := cdf_eq_real (expMeasure 1) a0
  have hcompl : (expMeasure 1).real (Set.Ioi a0) = 1 - (expMeasure 1).real (Set.Iic a0) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hcompl, ← hcdf, hc, one_mul]
  ring

/-- The exponential clock lemma (blueprint D10). The clock `e ~ Exp(1)` is independent of the
path, and `P(a < e) = exp(-a)`; the product measure is rearranged by a measure-preserving
equivalence before Fubini. -/
theorem clock_survival {U' : Type*} [MeasurableSpace U'] {ν' : Measure U'}
    [IsProbabilityMeasure ν'] (hW : IsWienerMeasure W) (a : Samp U' N → ℝ)
    (ha : Measurable a) (ha0 : ∀ p, 0 ≤ a p) (Ψ : Samp U' N → ℝ) (hΨ : Measurable Ψ) {B : ℝ}
    (hB : ∀ p, |Ψ p| ≤ B) :
    ∫ q : Samp (U' × ℝ) N, Ψ (q.1.1, q.2) * (if a (q.1.1, q.2) < q.1.2 then 1 else 0)
        ∂(Pr (N := N) (ν'.prod (expMeasure 1)) W)
      = ∫ p : Samp U' N, Ψ p * Real.exp (-a p) ∂(Pr (N := N) ν' W) := by
  have := hW.isProbabilityMeasure
  have hE : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Φe : Samp (U' × ℝ) N ≃ᵐ Samp U' N × ℝ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl U').prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hPP : MeasurePreserving Φe (Pr (N := N) (ν'.prod (expMeasure 1)) W)
      ((Pr (N := N) ν' W).prod (expMeasure 1)) := by
    have h1 := measurePreserving_prodAssoc ν' (expMeasure 1) (Measure.pi fun _ : Fin N => W)
    have h2 : MeasurePreserving (Prod.map id Prod.swap)
        (ν'.prod ((expMeasure 1).prod (Measure.pi fun _ : Fin N => W)))
        (ν'.prod ((Measure.pi fun _ : Fin N => W).prod (expMeasure 1))) :=
      (MeasurePreserving.id ν').prod Measure.measurePreserving_swap
    have h3 := (measurePreserving_prodAssoc ν' (Measure.pi fun _ : Fin N => W)
      (expMeasure 1)).symm
    exact h3.comp (h2.comp h1)
  have hG : Measurable fun y : Samp U' N × ℝ => Ψ y.1 * (if a y.1 < y.2 then (1 : ℝ) else 0) :=
    (hΨ.comp measurable_fst).mul (Measurable.ite
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd) measurable_const measurable_const)
  have hGb : ∀ y : Samp U' N × ℝ, |Ψ y.1 * (if a y.1 < y.2 then (1 : ℝ) else 0)| ≤ B := by
    intro y
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y.1)
    rw [abs_mul]
    have hI : |(if a y.1 < y.2 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    exact (mul_le_mul (hB y.1) hI (abs_nonneg _) hB0).trans (by rw [mul_one])
  have hint : Integrable (fun y : Samp U' N × ℝ => Ψ y.1 * (if a y.1 < y.2 then (1 : ℝ) else 0))
      ((Pr (N := N) ν' W).prod (expMeasure 1)) :=
    Integrable.of_bound hG.aestronglyMeasurable B (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hGb y)
  have hLHS : ∫ q : Samp (U' × ℝ) N, Ψ (q.1.1, q.2) * (if a (q.1.1, q.2) < q.1.2 then 1 else 0)
        ∂(Pr (N := N) (ν'.prod (expMeasure 1)) W)
      = ∫ y : Samp U' N × ℝ, Ψ y.1 * (if a y.1 < y.2 then (1 : ℝ) else 0)
        ∂((Pr (N := N) ν' W).prod (expMeasure 1)) :=
    hPP.integral_comp' (fun y : Samp U' N × ℝ => Ψ y.1 * (if a y.1 < y.2 then (1 : ℝ) else 0))
  rw [hLHS, integral_prod _ hint]
  congr 1
  funext x
  have hind : (fun r : ℝ => if a x < r then (1 : ℝ) else 0) = (Set.Ioi (a x)).indicator 1 := by
    funext r
    simp [Set.indicator_apply]
  simp only
  rw [integral_const_mul, hind, integral_indicator_one measurableSet_Ioi,
    expMeasure_real_Ioi (ha0 x)]

end Clock

end VPFPChaos.Dynkin
