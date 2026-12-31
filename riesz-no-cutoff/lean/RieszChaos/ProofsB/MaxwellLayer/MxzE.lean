module

public import RieszChaos.ProofsB.MaxwellLayer.MxzD

/-! # The truncated energy: measurability, weighted `L¹` bounds and the time scale -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The pair statistic of the centred kernel `(g z - g z')·L(x - x')` is measurable for a
continuous field `L`. -/
theorem mxz_B_measurable {f : ℝ → Phase → ℝ} {s : ℝ} [IsProbabilityMeasure (vlasovMeasure f s)]
    {N : ℕ} {L : Pos → Pos} (hL : Continuous L) :
    Measurable (fun Z : Config N => B (N := N) f s velocity L Z) := by
  have hv : Continuous (fun z : Phase => velocity z) := continuous_snd
  have hx : Continuous (fun z : Phase => position z) := continuous_fst
  have hc : Continuous (fun p : Phase × Phase =>
      ⟪velocity p.1 - velocity p.2, L (position p.1 - position p.2)⟫_ℝ) :=
    Continuous.inner ((hv.comp continuous_fst).sub (hv.comp continuous_snd))
      (hL.comp ((hx.comp continuous_fst).sub (hx.comp continuous_snd)))
  have hk : Measurable (Function.uncurry (ker velocity L)) := hc.measurable
  exact measurable_pairKernelAverage (mxk_sep_measurable hk)

/-- A weighted product of a bounded-by-power factor and a square integrable factor is integrable,
with the explicit `L¹` bound of Young's inequality. -/
theorem mxz_weighted_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m w B : Ω → ℝ} {K : ℝ} {q : ℕ} {N : ℝ} (hK : 0 ≤ K) (hN : 0 < N)
    (hm : Measurable m) (hB : Measurable B) (hbd : ∀ Z, |m Z| ≤ K * |w Z| ^ q)
    (hw : Integrable (fun Z => w Z ^ (2 * q)) μ) (hB2 : Integrable (fun Z => B Z ^ 2) μ) :
    Integrable (fun Z => m Z * B Z) μ ∧
      ∫ Z, |m Z * B Z| ∂μ ≤ K * ((N * ∫ Z, w Z ^ (2 * q) ∂μ + (∫ Z, B Z ^ 2 ∂μ) / N) / 2) := by
  have hpt : ∀ Z, |m Z * B Z| ≤ K * ((N * w Z ^ (2 * q) + B Z ^ 2 / N) / 2) := by
    intro Z
    have hsq : (|w Z| ^ q) ^ 2 = w Z ^ (2 * q) := by
      rw [← pow_mul, show q * 2 = 2 * q by ring]
      exact Even.pow_abs ⟨q, by ring⟩ (w Z)
    calc |m Z * B Z| = |m Z| * |B Z| := abs_mul _ _
      _ ≤ (K * |w Z| ^ q) * |B Z| := mul_le_mul_of_nonneg_right (hbd Z) (abs_nonneg _)
      _ = K * (|w Z| ^ q * |B Z|) := by ring
      _ ≤ K * ((N * (|w Z| ^ q) ^ 2 + |B Z| ^ 2 / N) / 2) :=
          mul_le_mul_of_nonneg_left (mxz_young _ _ N hN) hK
      _ = K * ((N * w Z ^ (2 * q) + B Z ^ 2 / N) / 2) := by rw [hsq, sq_abs]
  have hG : Integrable (fun Z => K * ((N * w Z ^ (2 * q) + B Z ^ 2 / N) / 2)) μ :=
    (((hw.const_mul N).add (hB2.div_const N)).div_const 2).const_mul K
  have hint : Integrable (fun Z => m Z * B Z) μ :=
    hG.mono' ((hm.mul hB).aestronglyMeasurable)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]
        exact hpt Z)
  refine ⟨hint, ?_⟩
  have hmono := integral_mono hint.abs hG (fun Z => hpt Z)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_div, integral_add (hw.const_mul N) (hB2.div_const N),
    integral_const_mul, integral_div]

/-- The time-scale power: `N τ⁶⁴ ≤ 1` on the admissible range `τ ≤ N^{-ω/3}`. -/
theorem mxz_N_tau_pow {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (hle : τ ≤ (N : ℝ) ^ (-coulombOmega / 3)) : (N : ℝ) * τ ^ 64 ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : τ ^ 64 ≤ ((N : ℝ) ^ (-coulombOmega / 3)) ^ 64 := pow_le_pow_left₀ hτ hle 64
  have h2 : ((N : ℝ) ^ (-coulombOmega / 3)) ^ 64 = (N : ℝ) ^ ((-coulombOmega / 3) * 64) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have h3 : (N : ℝ) * (N : ℝ) ^ ((-coulombOmega / 3) * 64) =
      (N : ℝ) ^ (1 + (-coulombOmega / 3) * 64) := by
    rw [Real.rpow_add hN0, Real.rpow_one]
  have h4 : (N : ℝ) ^ (1 + (-coulombOmega / 3) * 64) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [coulombOmega_eq]; norm_num)
  calc (N : ℝ) * τ ^ 64 ≤ (N : ℝ) * ((N : ℝ) ^ (-coulombOmega / 3)) ^ 64 :=
        mul_le_mul_of_nonneg_left (h1) hN0.le
    _ = (N : ℝ) * (N : ℝ) ^ ((-coulombOmega / 3) * 64) := by rw [h2]
    _ = (N : ℝ) ^ (1 + (-coulombOmega / 3) * 64) := h3
    _ ≤ 1 := h4

/-- The inner radius: `N r = τ^{-1/2}`, `τ τ^{-1/2} = √τ` and `r⁻¹ = N √τ`. -/
theorem mxz_rad_facts {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    (N : ℝ) * rad N τ = τ ^ (-(1 / 2 : ℝ)) ∧ τ * τ ^ (-(1 / 2 : ℝ)) = Real.sqrt τ ∧
      (rad N τ)⁻¹ = (N : ℝ) * Real.sqrt τ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hp : τ ^ (-(1 / 2 : ℝ)) = (Real.sqrt τ)⁻¹ := by
    rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
  have hr : rad N τ = ((N : ℝ) * Real.sqrt τ)⁻¹ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hr]
    field_simp
  · rw [hp]
    field_simp
    linarith [hsq]
  · rw [hr, inv_inv]

/-- For `τ ≤ 1` one has `τ² ≤ √τ`. -/
theorem mxz_sq_le_sqrt {τ : ℝ} (hτ : 0 < τ) (h1 : τ ≤ 1) : τ ^ 2 ≤ Real.sqrt τ := by
  have hs : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hs1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr h1
  have h3 : Real.sqrt τ ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have ht4 : τ ^ 2 = Real.sqrt τ ^ 4 := by
    rw [show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2) ^ 2 by ring, hs]
  rw [ht4, show Real.sqrt τ ^ 4 = Real.sqrt τ * Real.sqrt τ ^ 3 by ring]
  nlinarith [mul_le_mul_of_nonneg_left h3 hs0]

/-- Pointwise: `2 √τ |w| ≤ w² + τ`. -/
theorem mxz_abs_le_pair (w τ : ℝ) (hτ : 0 ≤ τ) :
    2 * Real.sqrt τ * |w| ≤ w ^ 2 + τ := by
  have hs : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ
  nlinarith [sq_nonneg (|w| - Real.sqrt τ), sq_abs w]

end RieszChaos.ProofsB.Mxw
