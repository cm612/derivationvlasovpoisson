module

public import RieszChaos.ProofsB.S9.MicJWeightedAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# S9 spatial shell estimate: one-variable integral bounds

Elementary bounds for `∫_0^h u (c+u)^{-2+d} du` used in the dyadic
spatial-shell summation of TeX 1590–1596.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- For `0 < d < 1/2`, every spatial shell `c > 0` costs at most a constant
depending only on `d`, times `h^{2d}`. -/
lemma micJ_rpow_shell_integral_le {d c h : ℝ} (hd0 : 0 < d) (hdhalf : d < 1 / 2)
    (hc0 : 0 < c) (hh0 : 0 < h) :
    c ^ d * ∫ u in (0 : ℝ)..h, u * (c + u) ^ (-2 + d) ≤
      (1 / 2 + 1 / d) * h ^ (2 * d) := by
  have hdlt : d < 1 := by linarith
  have he_neg : -2 + d ≤ 0 := by linarith
  let g : ℝ → ℝ := fun u => u * (c + u) ^ (-2 + d)
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) h) := by
    dsimp [g]
    refine continuousOn_id.mul ?_
    have hsum : ContinuousOn (fun u : ℝ => c + u) (Set.Icc (0 : ℝ) h) :=
      continuousOn_const.add continuousOn_id
    exact hsum.rpow_const (fun u hu => Or.inl (ne_of_gt (by linarith [hu.1, hc0])))
  have hg_int : IntervalIntegrable g volume (0 : ℝ) h :=
    hcont.intervalIntegrable_of_Icc hh0.le
  have hc_le_or : c ≤ h ∨ h < c := le_or_gt c h
  rcases hc_le_or with hch | hch
  · -- `c ≤ h`: split at `u = c`
    have hg01 : IntervalIntegrable g volume (0 : ℝ) c :=
      hg_int.mono_set (by rw [uIcc_of_le hc0.le, uIcc_of_le hh0.le]; intro x hx; exact ⟨hx.1, le_trans hx.2 hch⟩)
    have hg12 : IntervalIntegrable g volume c h :=
      hg_int.mono_set (by rw [uIcc_of_le hch, uIcc_of_le hh0.le]; intro x hx; exact ⟨le_trans hc0.le hx.1, hx.2⟩)
    have hsplit : (∫ u in (0 : ℝ)..h, g u) =
        (∫ u in (0 : ℝ)..c, g u) + ∫ u in c..h, g u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hg01 hg12]
    -- first piece `≤ c^d / 2`
    have hleft : (∫ u in (0 : ℝ)..c, g u) ≤ c ^ d / 2 := by
      have hbound_fun : ∀ u ∈ Set.Icc (0 : ℝ) c,
          g u ≤ (fun u : ℝ => u * c ^ (-2 + d)) u := by
        intro u hu
        dsimp [g]
        have hpos : 0 < c + u := by linarith [hu.1, hc0]
        have hge : c ≤ c + u := by linarith [hu.1]
        have hpow : (c + u) ^ (-2 + d) ≤ c ^ (-2 + d) :=
          Real.rpow_le_rpow_of_nonpos hc0 hge he_neg
        exact mul_le_mul_of_nonneg_left hpow hu.1
      have hcomp_int : IntervalIntegrable (fun u : ℝ => u * c ^ (-2 + d)) volume (0 : ℝ) c :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hc0.le hg01 hcomp_int hbound_fun
      have heval : (∫ u in (0 : ℝ)..c, u * c ^ (-2 + d)) = c ^ d / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        have hcpow : c ^ (-2 + d) * c ^ 2 = c ^ d := by
          rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc0]
          congr 1; ring
        calc ((c ^ 2 - 0 ^ 2) / 2) * c ^ (-2 + d)
            = c ^ (-2 + d) * c ^ 2 / 2 := by ring
          _ = c ^ d / 2 := by rw [hcpow]
      calc (∫ u in (0 : ℝ)..c, g u)
          ≤ ∫ u in (0 : ℝ)..c, u * c ^ (-2 + d) := hle
        _ = c ^ d / 2 := heval
    -- second piece `≤ h^d / d`
    have hright : (∫ u in c..h, g u) ≤ h ^ d / d := by
      have hbound_fun : ∀ u ∈ Set.Icc c h,
          g u ≤ (fun u : ℝ => u ^ (-1 + d)) u := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hc0 hu.1
        have hcpos := hc0
        dsimp [g]
        have hge : u ≤ c + u := by linarith [hc0]
        have hpow : (c + u) ^ (-2 + d) ≤ u ^ (-2 + d) :=
          Real.rpow_le_rpow_of_nonpos hu0 hge he_neg
        have hmul := mul_le_mul_of_nonneg_left hpow hu0.le
        have h1 : u * u ^ (-2 + d) = u ^ (-1 + d) := by
          calc u * u ^ (-2 + d)
              = u ^ (1 : ℝ) * u ^ (-2 + d) := by rw [Real.rpow_one]
            _ = u ^ ((1 : ℝ) + (-2 + d)) := (Real.rpow_add hu0 1 (-2 + d)).symm
            _ = u ^ (-1 + d) := by congr 1; ring
        calc u * (c + u) ^ (-2 + d) ≤ u * u ^ (-2 + d) := hmul
          _ = u ^ (-1 + d) := h1
      have hu_int : IntervalIntegrable (fun u : ℝ => u ^ (-1 + d)) volume c h := by
        have hcont2 : ContinuousOn (fun u : ℝ => u ^ (-1 + d)) (Set.Icc c h) :=
          continuousOn_id.rpow_const (fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le hc0 hu.1)))
        exact hcont2.intervalIntegrable_of_Icc hch
      have hle := intervalIntegral.integral_mono_on hch hg12 hu_int hbound_fun
      have heval : (∫ u in c..h, u ^ (-1 + d)) = (h ^ d - c ^ d) / d := by
        have hr : -1 < -1 + d := by linarith
        rw [integral_rpow (Or.inl hr)]
        ring_nf
      have hnonneg : 0 ≤ (h ^ d - c ^ d) / d := by
        have : c ^ d ≤ h ^ d := Real.rpow_le_rpow hc0.le hch hd0.le
        exact div_nonneg (by linarith) hd0.le
      calc (∫ u in c..h, g u) ≤ ∫ u in c..h, u ^ (-1 + d) := hle
        _ = (h ^ d - c ^ d) / d := heval
        _ ≤ h ^ d / d := by
          rw [div_le_div_iff₀ hd0 hd0]
          have hc_d_nn : 0 ≤ c ^ d := Real.rpow_nonneg hc0.le _
          nlinarith
    have hI_le : (∫ u in (0 : ℝ)..h, g u) ≤ (1 / 2 + 1 / d) * h ^ d := by
      have hcd_le : c ^ d ≤ h ^ d := Real.rpow_le_rpow hc0.le hch hd0.le
      have hleft' : (∫ u in (0 : ℝ)..c, g u) ≤ h ^ d / 2 :=
        le_trans hleft (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith [hcd_le])
      have hsum := add_le_add hleft' hright
      calc (∫ u in (0 : ℝ)..h, g u)
          = (∫ u in (0 : ℝ)..c, g u) + ∫ u in c..h, g u := hsplit
        _ ≤ h ^ d / 2 + h ^ d / d := hsum
        _ = (1 / 2 + 1 / d) * h ^ d := by field_simp [ne_of_gt hd0]
    have hmul_le : c ^ d ≤ h ^ d := Real.rpow_le_rpow hc0.le hch hd0.le
    calc c ^ d * ∫ u in (0 : ℝ)..h, g u
        ≤ c ^ d * ((1 / 2 + 1 / d) * h ^ d) :=
          mul_le_mul_of_nonneg_left hI_le (Real.rpow_nonneg hc0.le _)
      _ = (1 / 2 + 1 / d) * (c ^ d * h ^ d) := by ring
      _ ≤ (1 / 2 + 1 / d) * (h ^ d * h ^ d) := by
          gcongr
      _ = (1 / 2 + 1 / d) * h ^ (2 * d) := by
          rw [← Real.rpow_add hh0]
          congr 2
          ring
  · -- `h < c`: drop the shift
    have hI_le : (∫ u in (0 : ℝ)..h, g u) ≤ c ^ (-2 + d) * (h ^ 2 / 2) := by
      have hbound_fun : ∀ u ∈ Set.Icc (0 : ℝ) h,
          g u ≤ (fun u : ℝ => u * c ^ (-2 + d)) u := by
        intro u hu
        dsimp [g]
        have hpos : 0 < c + u := by linarith [hu.1, hc0]
        have hge : c ≤ c + u := by linarith [hu.1]
        have hpow : (c + u) ^ (-2 + d) ≤ c ^ (-2 + d) :=
          Real.rpow_le_rpow_of_nonpos hc0 hge he_neg
        exact mul_le_mul_of_nonneg_left hpow hu.1
      have hcomp_int : IntervalIntegrable (fun u : ℝ => u * c ^ (-2 + d)) volume (0 : ℝ) h :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hh0.le hg_int hcomp_int hbound_fun
      have heval : (∫ u in (0 : ℝ)..h, u * c ^ (-2 + d)) = c ^ (-2 + d) * (h ^ 2 / 2) := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      calc (∫ u in (0 : ℝ)..h, g u)
          ≤ ∫ u in (0 : ℝ)..h, u * c ^ (-2 + d) := hle
        _ = c ^ (-2 + d) * (h ^ 2 / 2) := heval
    have hmul := mul_le_mul_of_nonneg_left hI_le (Real.rpow_nonneg hc0.le d)
    have hpow_mul : c ^ d * c ^ (-2 + d) = c ^ (2 * d - 2) := by
      rw [← Real.rpow_add hc0]
      congr 1; ring
    have hpow_le : c ^ (2 * d - 2) ≤ h ^ (2 * d - 2) := by
      refine Real.rpow_le_rpow_of_nonpos hh0 (le_of_lt hch) ?_
      linarith
    have hpos2d : 0 ≤ h ^ (2 * d) := Real.rpow_nonneg hh0.le _
    have hd_inv_pos : 0 < 1 / d := one_div_pos.mpr hd0
    calc c ^ d * ∫ u in (0 : ℝ)..h, g u
        ≤ c ^ d * (c ^ (-2 + d) * (h ^ 2 / 2)) := hmul
      _ = (1 / 2) * ((c ^ d * c ^ (-2 + d)) * h ^ 2) := by ring
      _ = (1 / 2) * (c ^ (2 * d - 2) * h ^ 2) := by rw [hpow_mul]
      _ ≤ (1 / 2) * (h ^ (2 * d - 2) * h ^ 2) := by gcongr
      _ = (1 / 2) * h ^ (2 * d) := by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh0]
          congr 2; ring
      _ ≤ (1 / 2 + 1 / d) * h ^ (2 * d) := by nlinarith

/-- Critical (`d = 0`) spatial shell integral: at most `1/2 + log N`
provided `c ≥ N^{-1}` (so `h/c ≤ N`). -/
lemma micJ_inv_shell_integral_le {c h N : ℝ} (hc0 : 0 < c) (hh0 : 0 < h)
    (hN1 : 1 ≤ N) (hfrac : h / c ≤ N) :
    ∫ u in (0 : ℝ)..h, u * (c + u) ^ (-2 : ℝ) ≤ 1 / 2 + Real.log N := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hc2pos : 0 < c ^ 2 := pow_pos hc0 2
  have hpow_c : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hc0.le, Real.rpow_natCast]
  let g : ℝ → ℝ := fun u => u * (c + u) ^ (-2 : ℝ)
  have he_neg : (-2 : ℝ) ≤ 0 := by norm_num
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) h) := by
    dsimp [g]
    refine continuousOn_id.mul ?_
    have hsum : ContinuousOn (fun u : ℝ => c + u) (Set.Icc (0 : ℝ) h) :=
      continuousOn_const.add continuousOn_id
    exact hsum.rpow_const (fun u hu => Or.inl (ne_of_gt (by linarith [hu.1, hc0])))
  have hg_int : IntervalIntegrable g volume (0 : ℝ) h :=
    hcont.intervalIntegrable_of_Icc hh0.le
  rcases le_or_gt c h with hch | hch
  · -- `c ≤ h`: split at `u = c`
    have hg01 : IntervalIntegrable g volume (0 : ℝ) c :=
      hg_int.mono_set (by
        rw [uIcc_of_le hc0.le, uIcc_of_le hh0.le]
        intro x hx; exact ⟨hx.1, le_trans hx.2 hch⟩)
    have hg12 : IntervalIntegrable g volume c h :=
      hg_int.mono_set (by
        rw [uIcc_of_le hch, uIcc_of_le hh0.le]
        intro x hx; exact ⟨le_trans hc0.le hx.1, hx.2⟩)
    have hsplit : (∫ u in (0 : ℝ)..h, g u) =
        (∫ u in (0 : ℝ)..c, g u) + ∫ u in c..h, g u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hg01 hg12]
    have hleft : (∫ u in (0 : ℝ)..c, g u) ≤ 1 / 2 := by
      have hbound_fun : ∀ u ∈ Set.Icc (0 : ℝ) c,
          g u ≤ (fun u : ℝ => u * c ^ (-2 : ℝ)) u := by
        intro u hu
        dsimp [g]
        have hge : c ≤ c + u := by linarith [hu.1]
        have hpow : (c + u) ^ (-2 : ℝ) ≤ c ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hc0 hge he_neg
        exact mul_le_mul_of_nonneg_left hpow hu.1
      have hcomp_int : IntervalIntegrable (fun u : ℝ => u * c ^ (-2 : ℝ)) volume (0 : ℝ) c :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hc0.le hg01 hcomp_int hbound_fun
      have heval : (∫ u in (0 : ℝ)..c, u * c ^ (-2 : ℝ)) = 1 / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id, hpow_c]
        field_simp [hc0.ne']
        ring
      calc (∫ u in (0 : ℝ)..c, g u)
          ≤ ∫ u in (0 : ℝ)..c, u * c ^ (-2 : ℝ) := hle
        _ = 1 / 2 := heval
    have hright : (∫ u in c..h, g u) ≤ Real.log N := by
      have hbound_fun : ∀ u ∈ Set.Icc c h,
          g u ≤ (fun u : ℝ => u⁻¹) u := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hc0 hu.1
        dsimp [g]
        have hge : u ≤ c + u := by linarith [hc0]
        have hpow : (c + u) ^ (-2 : ℝ) ≤ u ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hu0 hge he_neg
        have hmul := mul_le_mul_of_nonneg_left hpow hu0.le
        have h1 : u * u ^ (-2 : ℝ) = u⁻¹ := by
          calc u * u ^ (-2 : ℝ)
              = u ^ (1 : ℝ) * u ^ (-2 : ℝ) := by rw [Real.rpow_one]
            _ = u ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hu0 1 (-2)).symm
            _ = u ^ (-1 : ℝ) := by congr 1; norm_num
            _ = u⁻¹ := Real.rpow_neg_one u
        calc u * (c + u) ^ (-2 : ℝ) ≤ u * u ^ (-2 : ℝ) := hmul
          _ = u⁻¹ := h1
      have hinv_int : IntervalIntegrable (fun u : ℝ => u⁻¹) volume c h := by
        have hcont2 : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc c h) :=
          continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le hc0 hu.1))
        exact hcont2.intervalIntegrable_of_Icc hch
      have hle := intervalIntegral.integral_mono_on hch hg12 hinv_int hbound_fun
      have heval : (∫ u in c..h, u⁻¹) = Real.log (h / c) :=
        integral_inv_of_pos hc0 hh0
      have hlog_le : Real.log (h / c) ≤ Real.log N := by
        refine Real.log_le_log ?_ hfrac
        positivity
      calc (∫ u in c..h, g u)
          ≤ ∫ u in c..h, u⁻¹ := hle
        _ = Real.log (h / c) := heval
        _ ≤ Real.log N := hlog_le
    calc (∫ u in (0 : ℝ)..h, g u)
        = (∫ u in (0 : ℝ)..c, g u) + ∫ u in c..h, g u := hsplit
      _ ≤ 1 / 2 + Real.log N := add_le_add hleft hright
  · -- `h < c`: the whole interval is in the inner region
    have hI_le : (∫ u in (0 : ℝ)..h, g u) ≤ 1 / 2 := by
      have hbound_fun : ∀ u ∈ Set.Icc (0 : ℝ) h,
          g u ≤ (fun u : ℝ => u * c ^ (-2 : ℝ)) u := by
        intro u hu
        dsimp [g]
        have hge : c ≤ c + u := by linarith [hu.1]
        have hpow : (c + u) ^ (-2 : ℝ) ≤ c ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hc0 hge he_neg
        exact mul_le_mul_of_nonneg_left hpow hu.1
      have hcomp_int : IntervalIntegrable (fun u : ℝ => u * c ^ (-2 : ℝ)) volume (0 : ℝ) h :=
        (continuous_id.mul continuous_const).intervalIntegrable _ _
      have hle := intervalIntegral.integral_mono_on hh0.le hg_int hcomp_int hbound_fun
      have heval : (∫ u in (0 : ℝ)..h, u * c ^ (-2 : ℝ)) = h ^ 2 * c ^ (-2 : ℝ) / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring
      have hhsq : h ^ 2 ≤ c ^ 2 := by nlinarith [hh0, hc0, le_of_lt hch]
      have hprod : h ^ 2 * c ^ (-2 : ℝ) ≤ 1 := by
        rw [hpow_c]
        have : h ^ 2 / c ^ 2 ≤ 1 := by
          rw [div_le_one hc2pos]
          exact hhsq
        calc h ^ 2 * (c ^ 2)⁻¹ = h ^ 2 / c ^ 2 := by ring
          _ ≤ 1 := this
      calc (∫ u in (0 : ℝ)..h, g u)
          ≤ ∫ u in (0 : ℝ)..h, u * c ^ (-2 : ℝ) := hle
        _ = h ^ 2 * c ^ (-2 : ℝ) / 2 := heval
        _ ≤ 1 / 2 := by linarith
    calc (∫ u in (0 : ℝ)..h, g u) ≤ 1 / 2 := hI_le
      _ ≤ 1 / 2 + Real.log N := by linarith

/-- For a nonnegative real function, the Bochner integral is bounded by the
corresponding Lebesgue lintegral (including the nonintegrable junk case). -/
lemma micJ_ofReal_integral_le_lintegral_nonneg {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases h : Integrable g μ
  · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall hg0)]
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

/-- A.e. nonnegative version of `micJ_ofReal_integral_le_lintegral_nonneg`. -/
lemma micJ_ofReal_integral_le_lintegral_nonneg_ae {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {g : X → ℝ} (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases h : Integrable g μ
  · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h hg0]
  · rw [integral_undef h, ENNReal.ofReal_zero]
    exact zero_le

/-- Measurability of the relative-position norm at fixed offset. -/
lemma micJ_measurable_independentRel_norm (flow : IndependentVlasovFlow α T f)
    (s u : ℝ) (z : Phase) :
    Measurable (fun z' : Phase => ‖position (independentRel flow.Φ s u z z')‖) := by
  have hmap : Measurable (fun z' : Phase => ((s + u, s), z')) :=
    (measurable_const.prodMk measurable_const).prodMk measurable_id
  have hψ : Measurable (fun z' : Phase => flow.Φ (s + u) s z') := flow.measurable.comp hmap
  have hsub : Measurable (fun z' : Phase => flow.Φ (s + u) s z - flow.Φ (s + u) s z') :=
    hψ.const_sub (flow.Φ (s + u) s z)
  have hrel : Measurable (fun z' : Phase => independentRel flow.Φ s u z z') := by
    simpa [independentRel] using hsub
  exact (measurable_fst.comp hrel).norm

/-- Pointwise majorant bound on the inner spatial ball `‖Y‖ ≤ lval`. -/
lemma micJ_predictionM_le_norm_le_lval
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (hl1 : lval ≤ 1)
    (Y W : Pos) :
    predictionM row N lval Y W ≤ 2 * lval ^ (-3 + (row.d : ℝ)) := by
  have hdlt : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hexp : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hBge : lval ≤ predictionRadius row N lval W :=
    predictionRadius_ge_lval_of_row row hrow hN hl hlh W
  have hsum_ge : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := norm_nonneg Y; linarith
  have hlpow : 1 ≤ lval ^ (-3 + (row.d : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 hexp
  have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) ≤
      lval ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hl hsum_ge hexp
  unfold predictionM
  linarith

/-- Pointwise majorant bound on a shell `‖Y‖ > c/2`, for `c ≤ 1`. -/
lemma micJ_predictionM_le_half_lt_norm
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hd0 : 0 ≤ (row.d : ℝ)) (hdhalf : (row.d : ℝ) < 1 / 2)
    (Y W : Pos) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hY : c / 2 < ‖Y‖) :
    predictionM row N lval Y W ≤ 16 * c ^ (-3 + (row.d : ℝ)) := by
  have hexp : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hsum_ge : c / 2 ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := hBpos.le; linarith
  have hsum_pos : 0 < predictionRadius row N lval W + ‖Y‖ :=
    add_pos_of_pos_of_nonneg hBpos (norm_nonneg Y)
  have hpow1 : (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) ≤
      (c / 2) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hc0) hsum_ge hexp
  have hhalf_le : (1 / 2 : ℝ) ^ (-3 + (row.d : ℝ)) ≤ 8 := by
    have h := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (show (-3 : ℝ) ≤ -3 + (row.d : ℝ) by linarith)
    have h8 : (1 / 2 : ℝ) ^ (-3 : ℝ) = 8 := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    linarith
  have hpow2 : (c / 2) ^ (-3 + (row.d : ℝ)) ≤
      8 * c ^ (-3 + (row.d : ℝ)) := by
    have hc2 : c / 2 = c * (1 / 2 : ℝ) := by ring
    rw [hc2, Real.mul_rpow hc0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hnn : 0 ≤ c ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hc0.le _
    calc c ^ (-3 + (row.d : ℝ)) * (1 / 2 : ℝ) ^ (-3 + (row.d : ℝ))
        = (1 / 2 : ℝ) ^ (-3 + (row.d : ℝ)) * c ^ (-3 + (row.d : ℝ)) := by ring
      _ ≤ 8 * c ^ (-3 + (row.d : ℝ)) := mul_le_mul_of_nonneg_right hhalf_le hnn
  have hc_ge_one : 1 ≤ c ^ (-3 + (row.d : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc0 hc1 hexp
  unfold predictionM
  linarith

/-- Pointwise majorant bound on the far tail `‖Y‖ > R`. -/
lemma micJ_predictionM_le_tail
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hdhalf : (row.d : ℝ) < 1 / 2) (Y W : Pos) {R : ℝ} (hR0 : 0 < R)
    (hY : R < ‖Y‖) :
    predictionM row N lval Y W ≤ 1 + R ^ (-3 + (row.d : ℝ)) := by
  have hexp : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hsum_gt : R < predictionRadius row N lval W + ‖Y‖ := by
    have := hBpos.le; linarith
  have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-3 + (row.d : ℝ)) ≤
      R ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hR0 hsum_gt.le hexp
  unfold predictionM
  linarith

/-- `ofReal` commutes with set indicators of nonnegative real functions. -/
lemma micJ_ofReal_indicator_eq {X : Type*} {S : Set X} (g : X → ℝ) (z : X) :
    ENNReal.ofReal (S.indicator g z) =
      S.indicator (fun x => ENNReal.ofReal (g x)) z := by
  by_cases hz : z ∈ S <;> simp [Set.indicator, hz]

end RieszChaos
