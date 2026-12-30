module

public import RieszChaos.ProofsB.M2DyadicSumBound
public import RieszChaos.Soft.ExactCoulombDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos



/-! ## Reduction of the frozen truncated `L²` bound to three explicit inputs -/

/-- The truncated exact-Coulomb error vanishes at the diagonal terminal time. -/
def ExactCoulombTruncatedSelfZero {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
    exactCoulombBackwardErrorTruncated D T N s s Z = 0

/-- Continuity of the truncated exact-Coulomb error in the terminal time. -/
def ExactCoulombTruncatedContinuity {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
    ContinuousOn (fun t => exactCoulombBackwardErrorTruncated D T N s t Z) (Set.Icc s T)

/-- Measurability of the truncated exact-Coulomb error in the configuration. -/
def ExactCoulombTruncatedMeasurable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
    AEMeasurable (fun Z : Config N => exactCoulombBackwardErrorTruncated D T N s t Z)
      (productLaw f s N)

/-- The core analytic input: an `L²` increment bound in the terminal time for
the truncated error, with the TeX profile
`(N^{-1/2} d^{-1} a^{-1/2} + N^{-1} d^{-3} a^{-1/2}) min(√Δ, Δ d^{-1/2})`
up to `(1 + log N)^{k₁}`. -/
def ExactCoulombTruncatedIncrementBound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C₁ : ℝ) (k₁ : ℕ), 0 ≤ C₁ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
      (∫⁻ Z : Config N,
        ENNReal.ofReal ((exactCoulombBackwardErrorTruncated D T N s t' Z -
          exactCoulombBackwardErrorTruncated D T N s t Z) ^ 2)
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal ((C₁ * (1 + Real.log (N : ℝ)) ^ k₁ *
        exactCoulombErrorFactor σ N *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2)

lemma log_le_two_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hs0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq : y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt hy0.le).symm
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [hsq, Real.log_pow]
    norm_num
  have hle : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos hs0
  have h1 : 1 ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]
    norm_num
    linarith
  linarith

lemma sqrt_mul_one_add_abs_log_le {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → L ≤ T →
      Real.sqrt L * (1 + |Real.log L|) ≤ C := by
  refine ⟨max 3 (Real.sqrt T * (1 + T)), ?_, ?_⟩
  · apply le_trans (by norm_num : (0:ℝ) ≤ 3)
    exact le_max_left _ _
  · intro L hL0 hLT
    rcases hL0.eq_or_lt with rfl | hLpos
    · simp
    · rcases le_or_gt L 1 with hL1 | hL1
      · have habs : |Real.log L| = -Real.log L := by
          rw [abs_of_nonpos]
          exact Real.log_nonpos hL0 hL1
        have hlogeq : -Real.log L = Real.log (1 / L) := by
          rw [Real.log_div one_ne_zero hLpos.ne', Real.log_one]
          ring
        have hy1 : 1 ≤ 1 / L := by
          rw [le_div_iff₀ hLpos]
          linarith
        have hb := log_le_two_sqrt hy1
        have hsqrtinv : Real.sqrt (1 / L) = 1 / Real.sqrt L := by
          rw [one_div, Real.sqrt_inv, one_div]
        have hprod : Real.sqrt L * Real.log (1 / L) ≤ 2 := by
          calc Real.sqrt L * Real.log (1 / L)
              ≤ Real.sqrt L * (2 * Real.sqrt (1 / L)) :=
                mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg L)
            _ = Real.sqrt L * (2 * (1 / Real.sqrt L)) := by rw [hsqrtinv]
            _ = 2 := by
                have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
                field_simp
        have hsplit : Real.sqrt L * (1 + |Real.log L|) =
            Real.sqrt L + Real.sqrt L * (-Real.log L) := by
          rw [habs]; ring
        rw [hsplit, hlogeq]
        have hsqrt_le1 : Real.sqrt L ≤ 1 := by
          rw [Real.sqrt_le_iff]
          constructor <;> norm_num
          linarith
        have : Real.sqrt L + Real.sqrt L * Real.log (1 / L) ≤ 1 + 2 := by
          linarith
        exact le_trans this (le_trans (by norm_num : (1:ℝ) + 2 ≤ 3) (le_max_left _ _))
      · have habs : |Real.log L| = Real.log L := abs_of_nonneg (Real.log_nonneg hL1.le)
        have hlog_le : Real.log L ≤ L := by
          have := Real.log_le_sub_one_of_pos hLpos
          linarith
        have hsqrt_le : Real.sqrt L ≤ Real.sqrt T := Real.sqrt_le_sqrt hLT
        have h1L : 1 + Real.log L ≤ 1 + T := by linarith
        have hnonneg : 0 ≤ 1 + Real.log L := by
          have := Real.log_nonneg hL1.le; linarith
        have hb : Real.sqrt L * (1 + |Real.log L|) ≤ Real.sqrt T * (1 + T) := by
          rw [habs]
          exact mul_le_mul hsqrt_le h1L hnonneg (Real.sqrt_nonneg T)
        exact le_trans hb (le_max_right _ _)

lemma sqrtL_log_ratio_bound {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ L : ℝ, 0 ≤ L → L ≤ T →
      Real.sqrt L * (1 + |Real.log (L / softCutoffScale σ N)|) ≤
        C * (1 + Real.log (N : ℝ)) := by
  obtain ⟨C0, hC0, hC0b⟩ := sqrt_mul_one_add_abs_log_le hT
  refine ⟨C0 + Real.sqrt T * σ, by positivity, ?_⟩
  intro N hN L hL0 hLT
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rcases hL0.eq_or_lt with rfl | hLpos
  · have hC0' : 0 ≤ C0 + Real.sqrt T * σ := by positivity
    rw [show (0 : ℝ) / softCutoffScale σ N = 0 by simp, Real.log_zero, abs_zero]
    have hz : Real.sqrt (0 : ℝ) * (1 + 0) = 0 := by simp
    rw [hz]
    exact mul_nonneg hC0' (by positivity)
  · have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
    have hratio : L / softCutoffScale σ N = L * (N : ℝ) ^ σ := by
      unfold softCutoffScale
      rw [Real.rpow_neg hNpos.le, div_eq_mul_inv, inv_inv]
    have hlog : Real.log (L / softCutoffScale σ N) = Real.log L + σ * Real.log (N : ℝ) := by
      rw [hratio, Real.log_mul hLpos.ne' (Real.rpow_pos_of_pos hNpos σ).ne', Real.log_rpow hNpos]
    have habs : |Real.log (L / softCutoffScale σ N)| ≤
        |Real.log L| + σ * Real.log (N : ℝ) := by
      rw [hlog]
      calc |Real.log L + σ * Real.log (N : ℝ)|
          ≤ |Real.log L| + |σ * Real.log (N : ℝ)| := abs_add_le _ _
        _ = |Real.log L| + σ * Real.log (N : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg hσ.le hlogN)]
    have h1 : Real.sqrt L * (1 + |Real.log (L / softCutoffScale σ N)|) ≤
        Real.sqrt L * (1 + |Real.log L|) + Real.sqrt L * (σ * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg L)
      nlinarith
    have h2 : Real.sqrt L * (1 + |Real.log L|) ≤ C0 := hC0b L hL0 hLT
    have h3 : Real.sqrt L * (σ * Real.log (N : ℝ)) ≤ Real.sqrt T * σ * (1 + Real.log (N : ℝ)) := by
      have hsqrt_le : Real.sqrt L ≤ Real.sqrt T := Real.sqrt_le_sqrt hLT
      have hlogle : Real.log (N : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
      have hcoef : 0 ≤ σ * Real.log (N : ℝ) := mul_nonneg hσ.le hlogN
      calc Real.sqrt L * (σ * Real.log (N : ℝ))
          ≤ Real.sqrt T * (σ * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt_le hcoef
        _ ≤ Real.sqrt T * (σ * (1 + Real.log (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg T)
            exact mul_le_mul_of_nonneg_left hlogle hσ.le
        _ = Real.sqrt T * σ * (1 + Real.log (N : ℝ)) := by ring
    have h4 : C0 ≤ C0 * (1 + Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + Real.log (N : ℝ) by linarith) hC0
      simpa using this
    calc Real.sqrt L * (1 + |Real.log (L / softCutoffScale σ N)|)
        ≤ Real.sqrt L * (1 + |Real.log L|) + Real.sqrt L * (σ * Real.log (N : ℝ)) := h1
      _ ≤ C0 + Real.sqrt T * σ * (1 + Real.log (N : ℝ)) := add_le_add h2 h3
      _ ≤ C0 * (1 + Real.log (N : ℝ)) + Real.sqrt T * σ * (1 + Real.log (N : ℝ)) := by
          linarith
      _ = (C0 + Real.sqrt T * σ) * (1 + Real.log (N : ℝ)) := by ring

/-- The restricted measurability predicate follows from the soft-terminal
measurability statement of `ECTruncMeas.lean`. -/
theorem exactCoulombTruncatedMeasurable_of_soft
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (hsoft : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ softTimeInterval T0,
        AEMeasurable (fun Z : Config N =>
          exactCoulombBackwardErrorTruncated D T N s t Z) (productLaw f s N)) :
    ExactCoulombTruncatedMeasurable D T := by
  filter_upwards [hsoft] with N hN
  intro s hs t ht
  exact hN s hs t ⟨hs.1.trans ht.1, ht.2.trans hT⟩

lemma dyadic_terminalSup_l2_le_clamped {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E : X → ℝ → ℝ) {s T d A D : ℝ} (hsT : s ≤ T) (hd : 0 < d) (hA : 0 ≤ A)
    (hzero : ∀ x, E x s = 0)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s T))
    (hmeas : ∀ t ∈ Set.Icc s T, AEMeasurable (fun x => E x t) μ)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 2) ∂μ ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2))
    (hD : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
        min (Real.sqrt (dyadLen (T - s) k)) (dyadLen (T - s) k / Real.sqrt d)) ≤ D) :
    (∫⁻ x, (sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)) ^ 2 ∂μ) ≤
      ENNReal.ofReal ((A * D) ^ 2) := by
  let E' : X → ℝ → ℝ := fun x t => E x (Set.projIcc s T hsT t)
  have hproj_coe : ∀ t : Set.Icc s T,
      (Set.projIcc s T hsT t.1 : ℝ) = t.1 := by
    intro t
    rw [Set.coe_projIcc, min_eq_right t.2.2, max_eq_right t.2.1]
  have hzero' : ∀ x, E' x s = 0 := by
    intro x
    simp [E', hzero x]
  have hcont' : ∀ x, ContinuousOn (fun t => E' x t) (Set.Icc s T) := by
    intro x
    have hcproj : Continuous (fun t : ℝ => (Set.projIcc s T hsT t : ℝ)) :=
      continuous_subtypeVal.comp continuous_projIcc
    exact (hcont x).comp hcproj.continuousOn (fun t _ => (Set.projIcc s T hsT t).2)
  have hmeas' : ∀ t : ℝ, AEMeasurable (fun x => E' x t) μ := by
    intro t
    exact hmeas _ (Set.projIcc s T hsT t).2
  have hinc' : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ x, ENNReal.ofReal ((E' x t' - E' x t) ^ 2) ∂μ ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2) := by
    intro t t' ht1 ht2 ht3
    have hpt : (Set.projIcc s T hsT t : ℝ) = t := by
      rw [Set.coe_projIcc, min_eq_right (ht2.trans ht3), max_eq_right ht1]
    have hpt' : (Set.projIcc s T hsT t' : ℝ) = t' := by
      rw [Set.coe_projIcc, min_eq_right ht3, max_eq_right (ht1.trans ht2)]
    have hfun : ∀ x, E' x t' - E' x t = E x t' - E x t := by
      intro x; simp [E', hpt, hpt']
    simp only [hfun]
    exact hinc t t' ht1 ht2 ht3
  have hmain := dyadic_terminalSup_l2_le E' hsT hd hA hzero' hcont' hmeas' hinc' hD
  have hrange : ∀ x,
      sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E' x t.1|) =
        sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|) := by
    intro x
    have hfun : (fun t : Set.Icc s T => ENNReal.ofReal |E' x t.1|) =
        fun t : Set.Icc s T => ENNReal.ofReal |E x t.1| := by
      funext t
      simp only [E']
      rw [hproj_coe t]
    rw [hfun]
  simpa only [hrange] using hmain

theorem exactCoulomb_softerror_bound_truncated_of_inputs
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hzero : ExactCoulombTruncatedSelfZero D T)
    (hcont : ExactCoulombTruncatedContinuity D T)
    (hmeas : ExactCoulombTruncatedMeasurable D T)
    (hinc : ExactCoulombTruncatedIncrementBound D T) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorTruncatedL2 D T N s ≤
          ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k) := by
  obtain ⟨C₁, k₁, hC1, hinc⟩ := hinc
  obtain ⟨Cσ, hCσ0, hCσ⟩ := sqrtL_log_ratio_bound hTpos D.base.hσ0
  refine ⟨10 * Cσ * C₁, k₁ + 1, ?_, ?_⟩
  · positivity
  · filter_upwards [hzero, hcont, hmeas, hinc, eventually_ge_atTop 2] with
      N hzeroN hcontN hmeasN hincN hN2
    intro s hs
    have hNpos : 0 < N := by omega
    have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    set d : ℝ := softCutoffScale σ N with hddef
    set F : ℝ := exactCoulombErrorFactor σ N with hFdef
    set A : ℝ := C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F with hAdef
    have hF0 : 0 ≤ F := exactCoulombErrorFactor_nonneg σ N
    have hpow0 : 0 ≤ (1 + Real.log (N : ℝ)) ^ k₁ :=
      pow_nonneg (one_add_log_nat_nonneg N) k₁
    have hA0 : 0 ≤ A := by rw [hAdef]; positivity
    have hL0 : 0 ≤ T - s := by linarith [hs.2]
    set L : ℝ := T - s with hLdef
    -- the increment hypothesis in the form required by the assembly lemma
    have hinc_s : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ T →
        ∫⁻ Z : Config N,
          ENNReal.ofReal ((exactCoulombBackwardErrorTruncated D T N s t' Z -
            exactCoulombBackwardErrorTruncated D T N s t Z) ^ 2) ∂(productLaw f s N) ≤
        ENNReal.ofReal ((A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2) := by
      intro t t' ht1 ht2 ht3
      have htmem : t ∈ Set.Icc s T := ⟨ht1, ht2.trans ht3⟩
      have ht'mem : t' ∈ Set.Icc t T := ⟨ht2, ht3⟩
      have h := hincN s hs t htmem t' ht'mem
      simpa [A, F, d, hAdef, hFdef, hddef] using h
    -- the numerical dyadic sum bound
    have hD : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen (T - s) k))
            (dyadLen (T - s) k / Real.sqrt d)) ≤
          10 * Real.sqrt L * (1 + |Real.log (L / d)|) := by
      intro K
      have := dyadic_weighted_sum_le_nonneg hL0 hdpos K
      simpa [L, d] using this
    have hmain := dyadic_terminalSup_l2_le_clamped
      (fun Z : Config N => fun t : ℝ => exactCoulombBackwardErrorTruncated D T N s t Z)
      hs.2 hdpos hA0
      (fun Z => hzeroN s hs Z)
      (fun Z => hcontN s hs Z)
      (fun t ht => hmeasN s hs t ht)
      hinc_s hD
    -- translate to the `L²` norm and the frozen error factor
    have hF_L2 : exactCoulombBackwardErrorTruncatedL2 D T N s ≤
        ENNReal.ofReal (A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) := by
      unfold exactCoulombBackwardErrorTruncatedL2
        exactCoulombBackwardErrorTruncatedSquaredL2
        exactCoulombBackwardErrorTruncatedInnerSup
      have hnn : 0 ≤ A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|)) := by
        have : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
        have : 0 ≤ 1 + |Real.log (L / d)| := by
          have := abs_nonneg (Real.log (L / d)); linarith
        positivity
      calc (∫⁻ Z : Config N, (sSup (Set.range fun r : Set.Icc s T =>
              ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s r.1 Z|)) ^ 2
              ∂(productLaw f s N)) ^ ((1 : ℝ) / 2)
          ≤ (ENNReal.ofReal ((A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) ^ 2)) ^
              ((1 : ℝ) / 2) := by
            apply ENNReal.rpow_le_rpow
            · simpa [mul_assoc] using hmain
            · norm_num
        _ = ENNReal.ofReal (A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hnn 2) (by norm_num)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            norm_num
    refine hF_L2.trans ?_
    apply ENNReal.ofReal_le_ofReal
    -- bound `A * Dnum` by `(10 Cσ C₁) (1 + log N)^{k₁+1} F`
    have hratio := hCσ N hN2 L hL0 (by rw [hLdef]; linarith [hs.1])
    have hlog1 : 1 ≤ 1 + Real.log (N : ℝ) := by
      have hlogN0 : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      linarith
    calc A * (10 * Real.sqrt L * (1 + |Real.log (L / d)|))
        = 10 * (C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F) *
            (Real.sqrt L * (1 + |Real.log (L / d)|)) := by
          rw [hAdef]; ring
      _ ≤ 10 * (C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F) *
            (Cσ * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hratio
          have : 0 ≤ C₁ * (1 + Real.log (N : ℝ)) ^ k₁ * F := by positivity
          positivity
      _ = (10 * Cσ * C₁) * (1 + Real.log (N : ℝ)) ^ (k₁ + 1) * F := by
          rw [pow_succ]
          ring
      _ = (10 * Cσ * C₁) * exactCoulombErrorFactorLog σ N (k₁ + 1) := by
          rw [exactCoulombErrorFactorLog]
          simp [hFdef]
          ring

end RieszChaos.ProofsB
