module

public import VPFPChaos.Infra.Dynkin.Straddle
public import VPFPChaos.Infra.Dynkin.GenK

/-!
# The stopped, killed Dynkin formula (D9)

Blueprint `harness/blueprint/DYNKIN.md`, section D9. The killing factor `exp(-A)` is kept; the
Dynkin identity is obtained from the mesh telescoping sum, the step polynomial (D8a), the
remainder estimates (D8b–D8e) and Riemann-sum limits in the time variable.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

section Killing

variable {N : ℕ} {ζ : Samp U N → ℝ≥0∞} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
  {A : ℝ≥0 → Samp U N → ℝ}

theorem killRate_nonneg_bound (hc : KillRate ζ c Cc A) (p : Samp U N) : 0 ≤ Cc :=
  (hc.nonneg 0 p).trans (hc.bdd 0 p)

theorem killRate_A_nonneg (hc : KillRate ζ c Cc A) (t : ℝ≥0) (p : Samp U N) : 0 ≤ A t p := by
  rw [hc.A_def]
  refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u _ => ?_
  split_ifs
  exacts [hc.nonneg _ _, le_rfl]

open Classical in
theorem killRate_gamma_meas (hc : KillRate ζ c Cc A) (p : Samp U N) :
    Measurable fun u : ℝ => if live (ζ p) u then c u.toNNReal p else 0 := by
  have hcm : Measurable fun u : ℝ => c u.toNNReal p :=
    hc.meas.comp (measurable_real_toNNReal.prodMk measurable_const)
  exact Measurable.ite (measurableSet_live (ζ p)) hcm measurable_const

open Classical in
theorem killRate_gamma_bdd (hc : KillRate ζ c Cc A) (p : Samp U N) (u : ℝ) :
    |(if live (ζ p) u then c u.toNNReal p else 0)| ≤ Cc := by
  have h0 : 0 ≤ Cc := killRate_nonneg_bound hc p
  split_ifs
  · rw [abs_of_nonneg (hc.nonneg _ _)]
    exact hc.bdd _ _
  · simpa using h0

open Classical in
theorem killRate_A_cont (hc : KillRate ζ c Cc A) (p : Samp U N) :
    Continuous fun t : ℝ≥0 => A t p := by
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun u : ℝ => if live (ζ p) u then c u.toNNReal p else 0) volume a b := fun a b =>
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cc))
      (killRate_gamma_meas hc p).aestronglyMeasurable
      (ae_of_all _ fun u => by
        show ‖(if live (ζ p) u then c u.toNNReal p else 0)‖ ≤ Cc
        rw [Real.norm_eq_abs]
        exact killRate_gamma_bdd hc p u)
  have hprim := intervalIntegral.continuous_primitive hint 0
  have e : (fun t : ℝ≥0 => A t p)
      = (fun b : ℝ => ∫ x in (0 : ℝ)..b, (if live (ζ p) x then c x.toNNReal p else 0))
        ∘ (fun t : ℝ≥0 => (t : ℝ)) :=
    funext fun t => hc.A_def p t
  rw [e]
  exact hprim.comp NNReal.continuous_coe

end Killing

section Integrability

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

omit [IsProbabilityMeasure ν] in
/-- Domination by an integrable function gives integrability of a measurable function. -/
theorem integrable_of_dominated {f g : Samp U N → ℝ} (hf : Measurable f) (hg : Integrable g (Pr ν W))
    (h : ∀ p, |f p| ≤ g p) : Integrable f (Pr ν W) :=
  hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    exact h p)

/-- The Gaussian bound of the step polynomial, as a function of the path. -/
noncomputable def gaussBound (hk : k ≤ N) (σ K : ℝ) (r h : ℝ≥0) (M C : ℝ) (p : Samp U N) : ℝ :=
  K * ((k : ℝ) * h * (M + C) + ∑ i, ‖noiseVec hk σ r h p i‖)
    + K / 2 * (∑ i, ‖noiseVec hk σ r h p i‖) ^ 2

omit [MeasurableSpace U] in
theorem gaussBound_nonneg {K σ M C : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (r h : ℝ≥0) (p : Samp U N) : 0 ≤ gaussBound hk σ K r h M C p := by
  unfold gaussBound
  have h1 : 0 ≤ ∑ i, ‖noiseVec hk σ r h p i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h2 : 0 ≤ (k : ℝ) * h * (M + C) := by
    have := (NNReal.coe_nonneg h)
    have := add_nonneg hM hC
    positivity
  exact add_nonneg (mul_nonneg hK (add_nonneg h2 h1)) (mul_nonneg (by positivity) (sq_nonneg _))

theorem measurable_noiseVec_path (hk : k ≤ N) (σ : ℝ) (r h : ℝ≥0) :
    Measurable fun p : Samp U N => noiseVec hk σ r h p :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply (Fin.castLE hk i)).comp
    (measurable_incr (U := U) (N := N) r h)).const_smul (Real.sqrt (2 * σ))

theorem integrable_gaussBound (hW : IsWienerMeasure W) {σ K M C : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (r h : ℝ≥0) :
    Integrable (gaussBound hk σ K r h M C) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hsq : 0 ≤ 2 * σ := by linarith
  have hs : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt hsq
  have hnorm : ∀ (p : Samp U N) (i : Fin k), ‖noiseVec hk σ r h p i‖
      = Real.sqrt (2 * σ) * ‖incr r h p (Fin.castLE hk i)‖ := by
    intro p i
    unfold noiseVec
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hI1 : Integrable (fun p : Samp U N => ∑ i, ‖noiseVec hk σ r h p i‖) (Pr ν W) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have := integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 1) zero_le_one
    simp only [Real.rpow_one] at this
    simp only [hnorm]
    exact this.const_mul _
  have hI2 : Integrable (fun p : Samp U N => ∑ i, ‖noiseVec hk σ r h p i‖ ^ 2) (Pr ν W) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have := integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 2) (by norm_num)
    simp only [Real.rpow_two] at this
    have e : (fun p : Samp U N => ‖noiseVec hk σ r h p i‖ ^ 2)
        = fun p => (2 * σ) * ‖incr r h p (Fin.castLE hk i)‖ ^ 2 := by
      funext p
      rw [hnorm, mul_pow, hs]
    rw [e]
    exact this.const_mul _
  have hbound : Integrable (fun p : Samp U N =>
      K * ((k : ℝ) * h * (M + C)) + K * (∑ i, ‖noiseVec hk σ r h p i‖)
        + K / 2 * (k : ℝ) * (∑ i, ‖noiseVec hk σ r h p i‖ ^ 2)) (Pr ν W) :=
    ((integrable_const _).add (hI1.const_mul K)).add (hI2.const_mul (K / 2 * k))
  have hN := measurable_noiseVec_path (U := U) (N := N) hk σ r h
  have hnm : ∀ i : Fin k, Measurable fun p : Samp U N => ‖noiseVec hk σ r h p i‖ :=
    fun i => measurable_norm.comp ((measurable_pi_apply i).comp hN)
  have hSm : Measurable fun p : Samp U N => ∑ i, ‖noiseVec hk σ r h p i‖ :=
    Finset.measurable_sum _ fun i _ => hnm i
  have hmeas : Measurable (gaussBound (U := U) hk σ K r h M C) := by
    unfold gaussBound
    exact (measurable_const.mul (measurable_const.add hSm)).add
      (measurable_const.mul (hSm.pow_const 2))
  refine integrable_of_dominated hmeas hbound (fun p => ?_)
  rw [abs_of_nonneg (gaussBound_nonneg hK hM hC r h p)]
  have hS2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => ‖noiseVec hk σ r h p i‖)
  rw [Finset.card_univ, Fintype.card_fin] at hS2
  have hKh : 0 ≤ K / 2 := div_nonneg hK (by norm_num)
  have := mul_le_mul_of_nonneg_left hS2 hKh
  unfold gaussBound
  linarith

end Integrability

section Telescope

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} {ν : Measure U}
  {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
  {A : ℝ≥0 → Samp U N → ℝ}

theorem measurable_A_path (hc : KillRate ζ c Cc A) (r : ℝ≥0) : Measurable (A r) :=
  (hc.A_adapted r).mono (filt_le r) le_rfl

theorem measurable_expA_path (hc : KillRate ζ c Cc A) (r : ℝ≥0) :
    Measurable fun p : Samp U N => Real.exp (-A r p) :=
  Real.continuous_exp.measurable.comp (measurable_A_path hc r).neg

theorem expA_bounds (hc : KillRate ζ c Cc A) (r : ℝ≥0) (p : Samp U N) :
    0 ≤ Real.exp (-A r p) ∧ Real.exp (-A r p) ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [killRate_A_nonneg hc r p])⟩

open Classical in
/-- Measurability of the gated step polynomial. -/
theorem measurable_gated_stepPoly (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (r h : ℝ≥0) :
    Measurable (fun p : Samp U N => if ((r : ℝ≥0) : ℝ≥0∞) < ζ p then
      stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) else 0) := by
  have hZm : Measurable (Z r) := (hS.adapted r).mono (filt_le r) le_rfl
  have hbm : Measurable (b r) := (hS.b_adapted r).mono (filt_le r) le_rfl
  have hSPm : Measurable (fun p : Samp U N => stepPoly ψ (Z r p) (b r p) (h : ℝ)
      (noiseVec hk σ r h p)) :=
    (continuous_stepPoly_args hψ _).measurable.comp
      ((hZm).prodMk ((hbm).prodMk (measurable_noiseVec_path hk σ r h)))
  have hgate : MeasurableSet {p : Samp U N | (r : ℝ≥0∞) < ζ p} :=
    filt_le _ _ (measurableSet_gate hS _)
  exact Measurable.ite hgate hSPm measurable_const

/-- The one-step remainder is bounded by a constant plus the Gaussian bound. -/
theorem abs_stepRem_le (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) :
    |stepRem hk σ ζ Z b (ψ := ψ) s t n m p|
      ≤ 2 * K + gaussBound hk σ K (mesh s t n m) ((t - s) / n) M C p := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hg := gaussBound_nonneg (U := U) (N := N) (hk := hk) (σ := σ) hK hS.M_nonneg hS.C_nonneg
    (mesh s t n m) ((t - s) / n) p
  have hdiff : |ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)| ≤ 2 * K := by
    refine (abs_sub _ _).trans ?_
    linarith [hψ.bound0 (Z (mesh s t n (m + 1)) p), hψ.bound0 (Z (mesh s t n m) p)]
  have hite : |(if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
      stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
        (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)|
      ≤ gaussBound hk σ K (mesh s t n m) ((t - s) / n) M C p := by
    by_cases hg' : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p
    · simp only [hg', ↓reduceIte]
      exact stepPoly_le hψ hK _ _ _ (NNReal.coe_nonneg _)
        (fun i => hS.v_bdd p _ i hg') (fun i => hS.b_bdd p _ i hg')
    · simp only [hg', ↓reduceIte, abs_zero]
      exact hg
  unfold stepRem
  refine (abs_sub _ _).trans ?_
  linarith

theorem integrable_stepRem_path [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hσ : 0 ≤ σ) (s t : ℝ≥0) (n m : ℕ) :
    Integrable (fun p : Samp U N => stepRem hk σ ζ Z b (ψ := ψ) s t n m p) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  exact integrable_of_dominated (measurable_stepRem hS hψ s t n m)
    ((integrable_const (2 * K)).add (integrable_gaussBound hW hσ hK hS.M_nonneg hS.C_nonneg
      (mesh s t n m) ((t - s) / n)))
    (fun p => (abs_stepRem_le hS hψ s t n m p))

/-- The exact one-step decomposition of the increment of `exp(-A) ψ(Z)`. -/
theorem telescope_pointwise (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) :
    Real.exp (-A (mesh s t n (m + 1)) p) * ψ (Z (mesh s t n (m + 1)) p)
        - Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n m) p)
      = Real.exp (-A (mesh s t n m) p)
          * stepRem hk σ ζ Z b (ψ := ψ) s t n m p
        + Real.exp (-A (mesh s t n m) p)
          * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
              stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
                (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)
        + (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
          * ψ (Z (mesh s t n (m + 1)) p) := by
  unfold stepRem
  ring

end Telescope

end VPFPChaos.Dynkin
