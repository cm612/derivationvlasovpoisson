module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.Support.SupportY
public import VPFPChaos.Tracking.Support.SupportMeas
public import VPFPChaos.Tracking.Support.SupportWeights
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.MeanInequalities

/-!
# H4 support: weighted absorption of the projected flux

Partial proof support toward `trkH4_Yineq`: weighted Hölder with exponents
`q/(q-2)` and `q/2` absorbs the quadratic flux dissipation
`∫ U_k^{q-2} |exp(λ s 𝔥_k) J_i|^2 𝒲_k` into
`2 B² Y_k^q + 2 C² a² Y_k^{q-2} Y_{k+1}²`, matching the H3 flux bound and H1
flux coefficient.  This does not prove `trkH4_Yineq` or any conjunct of
`trkH4All`.

Main declarations: `trkH4_weighted_holder`,
`trkH4_weighted_flux_absorption`, `trkH4_weighted_flux_absorption_coeff`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
/-- Pointwise `ENNReal` form of the weighted Hölder decomposition used for the
flux absorption with `q ≥ 3`. -/
private lemma trkH4_enn_flux_pointwise {q : ℕ} (hq : 3 ≤ q) {U F W : ℝ}
    (hU : 0 ≤ U) (hF : 0 ≤ F) (_hW : 0 ≤ W) :
    (ENNReal.ofReal (U ^ q * W)) ^ (((q : ℝ) - 2) / (q : ℝ)) *
        (ENNReal.ofReal (F ^ q * W)) ^ (2 / (q : ℝ))
      = ENNReal.ofReal (U ^ (q - 2) * F ^ 2 * W) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hnum : 0 ≤ (q : ℝ) - 2 := by
    exact sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ q))
  have hsub : ((q : ℝ) - 2) = ((q - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hA : ENNReal.ofReal (U ^ q * W) =
      ENNReal.ofReal U ^ q * ENNReal.ofReal W := by
    rw [ENNReal.ofReal_mul (pow_nonneg hU q), ENNReal.ofReal_pow hU]
  have hB : ENNReal.ofReal (F ^ q * W) =
      ENNReal.ofReal F ^ q * ENNReal.ofReal W := by
    rw [ENNReal.ofReal_mul (pow_nonneg hF q), ENNReal.ofReal_pow hF]
  have hWma : ((q : ℝ) - 2) / (q : ℝ) + 2 / (q : ℝ) = 1 := by
    field_simp [hqne]; ring
  rw [hA, hB]
  have hUeq : (ENNReal.ofReal U ^ q) ^ (((q : ℝ) - 2) / (q : ℝ)) =
      ENNReal.ofReal U ^ (((q : ℝ) - 2) / (q : ℝ) * q) := by
    rw [← ENNReal.rpow_natCast (ENNReal.ofReal U) q, ← ENNReal.rpow_mul, mul_comm]
  have hUeq' : (((q : ℝ) - 2) / (q : ℝ) * q) = ((q - 2 : ℕ) : ℝ) := by
    field_simp [hqne]; rw [hsub]
  have hFeq : (ENNReal.ofReal F ^ q) ^ (2 / (q : ℝ)) =
      ENNReal.ofReal F ^ (2 / (q : ℝ) * q) := by
    rw [← ENNReal.rpow_natCast (ENNReal.ofReal F) q, ← ENNReal.rpow_mul, mul_comm]
  have hFeq' : (2 / (q : ℝ) * q) = (2 : ℝ) := by field_simp [hqne]
  have hfrac0 : 0 ≤ ((q : ℝ) - 2) / (q : ℝ) := div_nonneg hnum hqpos.le
  have htwo0 : 0 ≤ 2 / (q : ℝ) := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hfrac0,
    ENNReal.mul_rpow_of_nonneg _ _ htwo0]
  rw [hUeq, hUeq', hFeq, hFeq']
  rw [ENNReal.rpow_natCast (ENNReal.ofReal U) (q - 2), ENNReal.rpow_two]
  have hWcomb : ENNReal.ofReal W ^ (((q : ℝ) - 2) / (q : ℝ)) *
        ENNReal.ofReal W ^ (2 / (q : ℝ)) = ENNReal.ofReal W := by
    rw [← ENNReal.rpow_add_of_nonneg (((q : ℝ) - 2) / (q : ℝ)) (2 / (q : ℝ)) hfrac0 htwo0]
    rw [hWma, ENNReal.rpow_one]
  calc
    (ENNReal.ofReal U ^ (q - 2 : ℕ) * ENNReal.ofReal W ^ (((q : ℝ) - 2) / (q : ℝ))) *
        (ENNReal.ofReal F ^ (2 : ℕ) * ENNReal.ofReal W ^ (2 / (q : ℝ)))
        = ENNReal.ofReal U ^ (q - 2 : ℕ) * ENNReal.ofReal F ^ (2 : ℕ) *
            (ENNReal.ofReal W ^ (((q : ℝ) - 2) / (q : ℝ)) *
              ENNReal.ofReal W ^ (2 / (q : ℝ))) := by
          ring
    _ = ENNReal.ofReal U ^ (q - 2 : ℕ) * ENNReal.ofReal F ^ (2 : ℕ) * ENNReal.ofReal W := by
          rw [hWcomb]
    _ = ENNReal.ofReal (U ^ (q - 2 : ℕ) * F ^ (2 : ℕ) * W) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hU _) (pow_nonneg hF 2))]
          rw [ENNReal.ofReal_mul (pow_nonneg hU _)]
          rw [ENNReal.ofReal_pow hU, ENNReal.ofReal_pow hF]

/-- For a nonnegative real function, the `ENNReal` lower integral dominates
`ofReal` of the Bochner integral (with the default value `0` when nonintegrable). -/
private lemma trkH4_ofReal_integral_le_lintegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)]
  · rw [MeasureTheory.integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Weighted Hölder for flux absorption: for nonnegative measurable `u, f, w` with
finite `L^q` moments, `∫ u^{q-2} f^2 w ≤ (∫ u^q w)^{(q-2)/q} (∫ f^q w)^{2/q}`. -/
theorem trkH4_weighted_holder
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u f w : α → ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hu0 : ∀ z, 0 ≤ u z) (hf0 : ∀ z, 0 ≤ f z) (hw0 : ∀ z, 0 ≤ w z)
    (hum : Measurable u) (hfm : Measurable f) (hwm : Measurable w)
    (hufin : (∫⁻ z, ENNReal.ofReal (u z ^ q * w z) ∂μ) ≠ ⊤)
    (hffin : (∫⁻ z, ENNReal.ofReal (f z ^ q * w z) ∂μ) ≠ ⊤) :
    (∫ z, u z ^ (q - 2) * f z ^ 2 * w z ∂μ)
      ≤ ((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ (q - 2)
        * ((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ 2 := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hIunn : 0 ≤ ∫ z, u z ^ q * w z ∂μ :=
    integral_nonneg fun z => mul_nonneg (pow_nonneg (hu0 z) _) (hw0 z)
  have hIfnn : 0 ≤ ∫ z, f z ^ q * w z ∂μ :=
    integral_nonneg fun z => mul_nonneg (pow_nonneg (hf0 z) _) (hw0 z)
  have hYunn : 0 ≤ (∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ) :=
    Real.rpow_nonneg hIunn _
  have hYfnn : 0 ≤ (∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ) :=
    Real.rpow_nonneg hIfnn _
  -- `q = 2`: the `u` exponent is zero and the identity is direct.
  rcases (show q = 2 ∨ 3 ≤ q by omega) with rfl | hq3
  · have hu0pow : ∀ z, u z ^ (2 - 2) = 1 := fun z => by norm_num
    have hIprod : ((∫ z, u z ^ 2 * w z ∂μ) ^ (1 / ((2 : ℕ) : ℝ)) : ℝ) ^ (2 - 2) = 1 := by
      rw [show (2 - 2 : ℕ) = 0 by norm_num, pow_zero]
    have hYf_sq : ((∫ z, f z ^ 2 * w z ∂μ) ^ (1 / ((2 : ℕ) : ℝ)) : ℝ) ^ 2
        = ∫ z, f z ^ 2 * w z ∂μ := by
      have h := Real.rpow_inv_natCast_pow (x := ∫ z, f z ^ 2 * w z ∂μ) hIfnn
        (by norm_num : (2 : ℕ) ≠ 0)
      have hhalf : (((2 : ℕ) : ℝ)⁻¹) = (1 / ((2 : ℕ) : ℝ)) := by norm_num
      rw [hhalf] at h
      exact h
    have hL : (∫ z, u z ^ (2 - 2) * f z ^ 2 * w z ∂μ)
        = ∫ z, f z ^ 2 * w z ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      change u z ^ (2 - 2) * f z ^ 2 * w z = f z ^ 2 * w z
      rw [hu0pow z, one_mul]
    have hRHS : ((∫ z, u z ^ 2 * w z ∂μ) ^ (1 / ((2 : ℕ) : ℝ)) : ℝ) ^ (2 - 2) *
        ((∫ z, f z ^ 2 * w z ∂μ) ^ (1 / ((2 : ℕ) : ℝ)) : ℝ) ^ 2
        = ∫ z, f z ^ 2 * w z ∂μ := by
      rw [hIprod, hYf_sq, one_mul]
    rw [hL, hRHS]
  -- `q ≥ 3`: apply `ENNReal.lintegral_mul_norm_pow_le`.
  · let A : α → ℝ≥0∞ := fun z => ENNReal.ofReal (u z ^ q * w z)
    let B : α → ℝ≥0∞ := fun z => ENNReal.ofReal (f z ^ q * w z)
    let r : ℝ := ((q : ℝ) - 2) / (q : ℝ)
    let s : ℝ := 2 / (q : ℝ)
    have hr0 : 0 ≤ r := by
      have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      exact div_nonneg (by linarith) hqpos.le
    have hs0 : 0 ≤ s := by positivity
    have hrs : r + s = 1 := by
      dsimp [r, s]
      field_simp [hqne]
      ring
    have hAm : Measurable A :=
      ENNReal.measurable_ofReal.comp (((hum.pow_const q)).mul hwm)
    have hBm : Measurable B :=
      ENNReal.measurable_ofReal.comp (((hfm.pow_const q)).mul hwm)
    have hHolder : (∫⁻ z, A z ^ r * B z ^ s ∂μ)
        ≤ (∫⁻ z, A z ∂μ) ^ r * (∫⁻ z, B z ∂μ) ^ s :=
      ENNReal.lintegral_mul_norm_pow_le hAm.aemeasurable hBm.aemeasurable hr0 hs0 hrs
    have hpoint : (∫⁻ z, A z ^ r * B z ^ s ∂μ)
        = ∫⁻ z, ENNReal.ofReal (u z ^ (q - 2) * f z ^ 2 * w z) ∂μ := by
      refine lintegral_congr fun z => ?_
      exact trkH4_enn_flux_pointwise hq3 (hu0 z) (hf0 z) (hw0 z)
    have hbase : ENNReal.ofReal (∫ z, u z ^ (q - 2) * f z ^ 2 * w z ∂μ)
        ≤ ∫⁻ z, ENNReal.ofReal (u z ^ (q - 2) * f z ^ 2 * w z) ∂μ := by
      refine trkH4_ofReal_integral_le_lintegral fun z => ?_
      exact mul_nonneg (mul_nonneg (pow_nonneg (hu0 z) _) (pow_nonneg (hf0 z) 2)) (hw0 z)
    -- Identify the two moments with `ofReal` of their `L^q` norms.
    have hAu : ENNReal.ofReal ((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ))
        = (∫⁻ z, A z ∂μ) ^ (1 / (q : ℝ) : ℝ) := by
      have hq0 : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have h := VPFPChaos.Tracking.Support.trkSupport_ofReal_integral_rpow_of_ne_top
        (μ := μ) (f := fun z => u z ^ q * w z)
        (fun z => mul_nonneg (pow_nonneg (hu0 z) q) (hw0 z))
        (hum.pow_const q |>.mul hwm) hufin (r := (1 / (q : ℝ))) (le_of_lt hq0)
      simpa [A] using h
    have hBf : ENNReal.ofReal ((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ))
        = (∫⁻ z, B z ∂μ) ^ (1 / (q : ℝ) : ℝ) := by
      have hq0 : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have h := VPFPChaos.Tracking.Support.trkSupport_ofReal_integral_rpow_of_ne_top
        (μ := μ) (f := fun z => f z ^ q * w z)
        (fun z => mul_nonneg (pow_nonneg (hf0 z) q) (hw0 z))
        (hfm.pow_const q |>.mul hwm) hffin (r := (1 / (q : ℝ))) (le_of_lt hq0)
      simpa [B] using h
    have hr_eq : r = (1 / (q : ℝ)) * ((q - 2 : ℕ) : ℝ) := by
      dsimp [r]
      rw [Nat.cast_sub (by omega : 2 ≤ q)]
      rw [Nat.cast_ofNat]
      field_simp [hqne]
    have hAu' : (∫⁻ z, A z ∂μ) ^ r
        = ENNReal.ofReal (((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ (q - 2)) := by
      calc
        (∫⁻ z, A z ∂μ) ^ r
            = (∫⁻ z, A z ∂μ) ^ ((1 / (q : ℝ)) * ((q - 2 : ℕ) : ℝ)) := by rw [hr_eq]
        _ = ((∫⁻ z, A z ∂μ) ^ (1 / (q : ℝ))) ^ (q - 2) :=
            ENNReal.rpow_mul_natCast _ _ _
        _ = (ENNReal.ofReal ((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ))) ^ (q - 2) := by
            rw [hAu]
        _ = ENNReal.ofReal (((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ (q - 2)) := by
            rw [ENNReal.ofReal_pow hYunn]
    have hs_eq : s = (1 / (q : ℝ)) * (2 : ℕ) := by
      dsimp [s]; field_simp [hqne]
    have hBf' : (∫⁻ z, B z ∂μ) ^ s
        = ENNReal.ofReal (((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ 2) := by
      calc
        (∫⁻ z, B z ∂μ) ^ s
            = (∫⁻ z, B z ∂μ) ^ ((1 / (q : ℝ)) * (2 : ℕ)) := by rw [hs_eq]
        _ = ((∫⁻ z, B z ∂μ) ^ (1 / (q : ℝ))) ^ (2 : ℕ) :=
            ENNReal.rpow_mul_natCast _ _ _
        _ = (ENNReal.ofReal ((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ))) ^ (2 : ℕ) := by
            rw [hBf]
        _ = ENNReal.ofReal (((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ 2) := by
            rw [ENNReal.ofReal_pow hYfnn]
    have hRHS : (∫⁻ z, A z ∂μ) ^ r * (∫⁻ z, B z ∂μ) ^ s
        = ENNReal.ofReal (((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ (q - 2) *
            ((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ 2) := by
      rw [hAu', hBf']
      rw [ENNReal.ofReal_mul (pow_nonneg hYunn _)]
    have hENN : ENNReal.ofReal (∫ z, u z ^ (q - 2) * f z ^ 2 * w z ∂μ)
        ≤ ENNReal.ofReal (((∫ z, u z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ (q - 2) *
            ((∫ z, f z ^ q * w z ∂μ) ^ (1 / (q : ℝ) : ℝ)) ^ 2) := by
      calc ENNReal.ofReal (∫ z, u z ^ (q - 2) * f z ^ 2 * w z ∂μ)
          ≤ ∫⁻ z, ENNReal.ofReal (u z ^ (q - 2) * f z ^ 2 * w z) ∂μ := hbase
        _ = ∫⁻ z, A z ^ r * B z ^ s ∂μ := hpoint.symm
        _ ≤ (∫⁻ z, A z ∂μ) ^ r * (∫⁻ z, B z ∂μ) ^ s := hHolder
        _ = _ := hRHS
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (pow_nonneg hYunn _) (pow_nonneg hYfnn 2))).mp hENN

/-- **Weighted absorption of one projected flux component in the H4 energy
inequality.**  Under the H3 weighted flux bound
`trkH3_fluxNorm J ≤ B Y_k + C₀ a Y₁`, together with finiteness of the weighted
`Y_k` and flux moments, the quadratic flux integral is bounded by
`2 B² Y_k^q + 2 C₀² a² Y_k^{q-2} Y₁²`. -/
theorem trkH4_weighted_flux_absorption
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {q : ℕ} (hq : 2 ≤ q) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ} {t s : ℝ}
    (J : (Fin k → Phase) → Pos) (hJm : Measurable J)
    (hufin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) *
        trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    (hFfin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    {B C₀ a Y₁ : ℝ} (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hY₁ : 0 ≤ Y₁)
    (hflux : trkH3_fluxNorm φ m N q lam s k J ≤
      B * trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s +
        C₀ * a * Y₁) :
    (∫ z : Fin k → Phase,
        (Real.exp (lam s * trkH4_Hk φ N k z) *
          trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
          (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ 2 *
          trkH4_Wcal m q k z)
      ≤ 2 * B ^ 2 *
          (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
        + 2 * C₀ ^ 2 * a ^ 2 *
          (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
          Y₁ ^ 2 := by
  classical
  let U : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam s * trkH4_Hk φ N k z) *
      trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z
  let F : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖
  let Wc : (Fin k → Phase) → ℝ := fun z => trkH4_Wcal m q k z
  have hHm : Measurable fun z : Fin k → Phase => trkH4_Hk φ N k z :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_Hk_measurable hφ hN k
  have hWm : Measurable Wc := by
    have hEq : trkH4_Wcal m q k = trkH3_Wcal m q k := by
      funext z
      exact VPFPChaos.Tracking.Support.trkSupport_trkH4_Wcal_eq_trkH3 m q k z
    dsimp [Wc]
    rw [hEq]
    exact (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q k).measurable
  have hEm : Measurable fun z : Fin k → Phase =>
      Real.exp (lam s * trkH4_Hk φ N k z) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHm)
  have hhd : Measurable fun z : Fin k → Phase =>
      trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z :=
    VPFPChaos.Tracking.Support.trkSupport_trkH4_hdens_measurable φ m N b M0 T E
      k hk α u Gfun mfun fIn W Z t s
  have hUm : Measurable U := hEm.mul hhd
  have hFm : Measurable F := hEm.mul (continuous_norm.measurable.comp hJm)
  have hU0 : ∀ z, 0 ≤ U z := fun z =>
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hF0 : ∀ z, 0 ≤ F z := fun z =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hW0 : ∀ z, 0 ≤ Wc z := fun z =>
    (VPFPChaos.Tracking.Support.trkSupport_trkH4_Wcal_pos m q k z).le
  have hYeq : trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s
      = (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) := rfl
  have hflux_eq : trkH3_fluxNorm φ m N q lam s k J
      = (∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) := by
    unfold trkH3_fluxNorm
    congr 1
  have hHolder := trkH4_weighted_holder (μ := (volume : Measure (Fin k → Phase)))
    (u := U) (f := F) (w := Wc) hq hU0 hF0 hW0 hUm hFm hWm
    (by simpa [U, Wc] using hufin) (by simpa [F, Wc] using hFfin)
  -- Rewrite the two norms in `hHolder` and use the scalar flux bound.
  have hYnn : 0 ≤ (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (pow_nonneg (hU0 z) _) (hW0 z)) _
  have hFnn : 0 ≤ (∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) :=
    Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (pow_nonneg (hF0 z) _) (hW0 z)) _
  have hsq : ((∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2
      ≤ 2 * B ^ 2 * ((∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2
        + 2 * C₀ ^ 2 * a ^ 2 * Y₁ ^ 2 := by
    have hFbound : (∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)
        ≤ B * (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) + C₀ * a * Y₁ := by
      simpa [hflux_eq, hYeq] using hflux
    have hRnn : 0 ≤ B * (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) + C₀ * a * Y₁ := by
      positivity
    have hsquare := pow_le_pow_left₀ hFnn hFbound 2
    have hcross := sq_nonneg (B * (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ) -
      C₀ * a * Y₁)
    nlinarith [hsquare, hcross]
  have hYN : (∫ z : Fin k → Phase, U z ^ (q - 2) * F z ^ 2 * Wc z)
      ≤ (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
          ((∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2 := by
    have hYsym : (∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)
        = trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := hYeq.symm
    rw [hYsym] at hHolder
    exact hHolder
  have hYpow_nn : 0 ≤ (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^
      (q - 2) := pow_nonneg (by
        rw [hYeq]; exact hYnn) _
  have hstep : (∫ z : Fin k → Phase, U z ^ (q - 2) * F z ^ 2 * Wc z)
      ≤ (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
          (2 * B ^ 2 * ((∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2
            + 2 * C₀ ^ 2 * a ^ 2 * Y₁ ^ 2) := by
    calc (∫ z : Fin k → Phase, U z ^ (q - 2) * F z ^ 2 * Wc z)
        ≤ (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
            ((∫ z, F z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2 := hYN
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hYpow_nn
  have hfinal : (∫ z : Fin k → Phase, U z ^ (q - 2) * F z ^ 2 * Wc z)
      ≤ 2 * B ^ 2 *
          (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
        + 2 * C₀ ^ 2 * a ^ 2 *
          (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
          Y₁ ^ 2 := by
    have hYpow : (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
        ((∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2
        = (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q := by
      rw [hYeq]
      rw [← pow_add]
      congr 1
      omega
    have hdist := hstep
    calc (∫ z : Fin k → Phase, U z ^ (q - 2) * F z ^ 2 * Wc z)
        ≤ (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
            (2 * B ^ 2 * ((∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2
              + 2 * C₀ ^ 2 * a ^ 2 * Y₁ ^ 2) := hdist
      _ = 2 * B ^ 2 *
            ((trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
              ((∫ z, U z ^ q * Wc z) ^ (1 / (q : ℝ) : ℝ)) ^ 2)
          + 2 * C₀ ^ 2 * a ^ 2 *
              (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
              Y₁ ^ 2 := by ring
      _ = _ := by rw [hYpow]
  simpa [U, F, Wc] using hfinal

/-- For `q ≥ 2` and `0 < ν ≤ 1`, the H1 flux coefficient
`q(q-1)/(2ν) + q/2` is at most `q²/(2ν)`. -/
lemma trkH4_fluxCoeff_le {q : ℕ} (hq : 2 ≤ q) {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) :
    (q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2 ≤ (q : ℝ) ^ 2 / (2 * ν) := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hνne : ν ≠ 0 := hν.ne'
  field_simp [hνne]
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hν1)]

/-- Coefficient form for `0 < ν ≤ 1`: the H1 flux coefficient times the flux
integral is bounded by `q²/ν · (B² Y_k^q + C₀² a² Y_k^{q-2} Y₁²)`. -/
theorem trkH4_weighted_flux_absorption_coeff
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} (hk : k ≤ n)
    {q : ℕ} (hq : 2 ≤ q) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {lam : ℝ → ℝ} {t s : ℝ}
    (J : (Fin k → Phase) → Pos) (hJm : Measurable J)
    (hufin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) *
        trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    (hFfin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ q *
          trkH4_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    {ν B C₀ a Y₁ : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hY₁ : 0 ≤ Y₁)
    (hflux : trkH3_fluxNorm φ m N q lam s k J ≤
      B * trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s +
        C₀ * a * Y₁) :
    ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
        (∫ z : Fin k → Phase,
          (Real.exp (lam s * trkH4_Hk φ N k z) *
            trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
            (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ 2 *
            trkH4_Wcal m q k z)
      ≤ ((q : ℝ) ^ 2 / ν) *
          (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) := by
  have h := trkH4_weighted_flux_absorption (φ := φ) hφ hN hk hq (J := J) hJm
    hufin hFfin hB hC₀ ha hY₁ hflux
  have hK := trkH4_fluxCoeff_le hq hν hν1
  have hint_nn : 0 ≤ ∫ z : Fin k → Phase,
      (Real.exp (lam s * trkH4_Hk φ N k z) *
          trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
        (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ 2 *
        trkH4_Wcal m q k z := by
    refine integral_nonneg fun z => ?_
    exact mul_nonneg (mul_nonneg
      (pow_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) _)
      (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) 2))
      (VPFPChaos.Tracking.Support.trkSupport_trkH4_Wcal_pos m q k z).le
  have hcoef0 : 0 ≤ (q : ℝ) ^ 2 / (2 * ν) := by positivity
  calc ((q : ℝ) * ((q : ℝ) - 1) / (2 * ν) + (q : ℝ) / 2) *
        (∫ z : Fin k → Phase,
          (Real.exp (lam s * trkH4_Hk φ N k z) *
            trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
            (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ 2 *
            trkH4_Wcal m q k z)
      ≤ ((q : ℝ) ^ 2 / (2 * ν)) *
          (∫ z : Fin k → Phase,
            (Real.exp (lam s * trkH4_Hk φ N k z) *
              trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ (q - 2) *
              (Real.exp (lam s * trkH4_Hk φ N k z) * ‖J z‖) ^ 2 *
              trkH4_Wcal m q k z) := mul_le_mul_of_nonneg_right hK hint_nn
    _ ≤ ((q : ℝ) ^ 2 / (2 * ν)) *
          (2 * B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + 2 * C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) := mul_le_mul_of_nonneg_left h hcoef0
    _ = ((q : ℝ) ^ 2 / ν) *
          (B ^ 2 * (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ q
            + C₀ ^ 2 * a ^ 2 *
                (trkH4_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s) ^ (q - 2) *
                Y₁ ^ 2) := by
        field_simp [hν.ne']

end VPFPChaos.Tracking.H4
