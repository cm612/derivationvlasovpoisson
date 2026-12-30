module

public import RieszChaos.ProofsB.Lead.SplK1
public import RieszChaos.ProofsB.InfoGram.ShortSpatialMarginal

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma spl_ind_measurable (δ : ℝ) :
    Measurable ((Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) := by
  have h : Measurable (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) := by fun_prop
  exact h.indicator measurableSet_ball

lemma spl_ind_nonneg (δ : ℝ) (u : Pos) :
    0 ≤ (Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) u :=
  indicator_nonneg (fun u _ => Real.rpow_nonneg (norm_nonneg u) _) u

lemma spl_ind_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable ((Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) := by
  have h1 : IntegrableOn (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) (2 * δ))
      volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (r := 2 * δ) (by norm_num)
      (by linarith)
  exact h1.integrable_indicator measurableSet_ball

lemma spl_ind_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : Pos, (Metric.ball (0 : Pos) (2 * δ)).indicator
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) u = 8 * Real.pi * δ := by
  rw [integral_indicator measurableSet_ball, spl_ball_rpow_two (by linarith)]
  ring

/-- Spatial marginal bound: `∫ h(w.1) dν(w) ≤ F ∫ h` for nonnegative integrable `h`. -/
lemma spl_marg_le {T0 t : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (ht : t ∈ softTimeInterval T0) {F : ℝ} (hF : ∀ x : Pos, |spatialDensity f t x| ≤ F)
    (h : Pos → ℝ) (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (hint : Integrable h) :
    ∫⁻ w : Phase, ENNReal.ofReal (h w.1) ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal (F * ∫ x, h x) := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have e := infoGram_short_spatial_lintegral hf ht (fun x => ENNReal.ofReal (h x))
    (ENNReal.measurable_ofReal.comp hm)
  refine (le_of_eq e).trans ?_
  calc ∫⁻ x : Pos, ENNReal.ofReal (h x) * ENNReal.ofReal (spatialDensity f t x)
      ≤ ∫⁻ x : Pos, ENNReal.ofReal (h x) * ENNReal.ofReal F := by
        refine lintegral_mono fun x => mul_le_mul_right ?_ _
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hF x))
    _ = (∫⁻ x : Pos, ENNReal.ofReal (h x)) * ENNReal.ofReal F :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (∫ x, h x) * ENNReal.ofReal F := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0)]
    _ = ENNReal.ofReal (F * ∫ x, h x) := by
        rw [ENNReal.ofReal_mul hF0, mul_comm]

/-- Row and column Schur bounds for a kernel with `|Lk w p| ≤ B (ind + δ)`. -/
lemma spl_row_col {T0 t : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (ht : t ∈ softTimeInterval T0) {F : ℝ} (hF : ∀ x : Pos, |spatialDensity f t x| ≤ F)
    [IsProbabilityMeasure (vlasovMeasure f t)]
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (Lk : Phase → Phase → ℝ)
    (hL : ∀ w p : Phase, |Lk w p| ≤ B * ((Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1) + δ)) :
    (∀ p : Phase, ∫⁻ w : Phase, ‖Lk w p‖ₑ ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal (B * (8 * Real.pi * F + 1) * δ)) ∧
    (∀ w : Phase, ∫⁻ p : Phase, ‖Lk w p‖ₑ ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal (B * (8 * Real.pi * F + 1) * δ)) := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hsplit : ∀ w p : Phase, ‖Lk w p‖ₑ ≤
      ENNReal.ofReal (B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1)) + ENNReal.ofReal (B * δ) := by
    intro w p
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add
      (mul_nonneg hB (spl_ind_nonneg δ _)) (mul_nonneg hB hδ.le)]
    exact ENNReal.ofReal_le_ofReal ((hL w p).trans (le_of_eq (by ring)))
  have hconst : ∀ c : ℝ, ∫⁻ _w : Phase, ENNReal.ofReal c ∂(vlasovMeasure f t) =
      ENNReal.ofReal c := fun c => by rw [lintegral_const, measure_univ, mul_one]
  have hfin : ENNReal.ofReal (B * δ) + ENNReal.ofReal (F * (B * (8 * Real.pi * δ))) =
      ENNReal.ofReal (B * (8 * Real.pi * F + 1) * δ) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hB hδ.le)
      (mul_nonneg hF0 (mul_nonneg hB (by positivity)))]
    congr 1
    ring
  constructor
  · intro p
    have hm : Measurable (fun x : Pos => B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - p.1)) :=
      measurable_const.mul ((spl_ind_measurable δ).comp (measurable_id.sub_const p.1))
    have h0 : ∀ x : Pos, 0 ≤ B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - p.1) :=
      fun x => mul_nonneg hB (spl_ind_nonneg δ _)
    have hint : Integrable (fun x : Pos => B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - p.1)) :=
      ((spl_ind_integrable hδ).comp_sub_right p.1).const_mul B
    have hI : ∫ x : Pos, B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - p.1) = B * (8 * Real.pi * δ) := by
      rw [integral_const_mul, integral_sub_right_eq_self
        ((Metric.ball (0 : Pos) (2 * δ)).indicator
          (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) p.1, spl_ind_integral hδ]
    calc ∫⁻ w : Phase, ‖Lk w p‖ₑ ∂(vlasovMeasure f t)
        ≤ ∫⁻ w : Phase, (ENNReal.ofReal (B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1)) + ENNReal.ofReal (B * δ))
            ∂(vlasovMeasure f t) := lintegral_mono fun w => hsplit w p
      _ = ∫⁻ w : Phase, ENNReal.ofReal (B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1)) ∂(vlasovMeasure f t) +
          ENNReal.ofReal (B * δ) := by
            rw [lintegral_add_right _ measurable_const, hconst]
      _ ≤ ENNReal.ofReal (F * ∫ x : Pos, B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (x - p.1)) + ENNReal.ofReal (B * δ) :=
            add_le_add (spl_marg_le hf ht hF _ hm h0 hint) le_rfl
      _ = ENNReal.ofReal (B * (8 * Real.pi * F + 1) * δ) := by
            rw [hI, add_comm, hfin]
  · intro w
    have hm : Measurable (fun x : Pos => B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - x)) :=
      measurable_const.mul ((spl_ind_measurable δ).comp (measurable_const.sub measurable_id))
    have h0 : ∀ x : Pos, 0 ≤ B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - x) :=
      fun x => mul_nonneg hB (spl_ind_nonneg δ _)
    have hint : Integrable (fun x : Pos => B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - x)) :=
      ((spl_ind_integrable hδ).comp_sub_left w.1).const_mul B
    have hI : ∫ x : Pos, B * (Metric.ball (0 : Pos) (2 * δ)).indicator
        (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - x) = B * (8 * Real.pi * δ) := by
      rw [integral_const_mul, integral_sub_left_eq_self
        ((Metric.ball (0 : Pos) (2 * δ)).indicator
          (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) volume w.1, spl_ind_integral hδ]
    calc ∫⁻ p : Phase, ‖Lk w p‖ₑ ∂(vlasovMeasure f t)
        ≤ ∫⁻ p : Phase, (ENNReal.ofReal (B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1)) + ENNReal.ofReal (B * δ))
            ∂(vlasovMeasure f t) := lintegral_mono fun p => hsplit w p
      _ = ∫⁻ p : Phase, ENNReal.ofReal (B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - p.1)) ∂(vlasovMeasure f t) +
          ENNReal.ofReal (B * δ) := by
            rw [lintegral_add_right _ measurable_const, hconst]
      _ ≤ ENNReal.ofReal (F * ∫ x : Pos, B * (Metric.ball (0 : Pos) (2 * δ)).indicator
            (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (w.1 - x)) + ENNReal.ofReal (B * δ) :=
            add_le_add (spl_marg_le hf ht hF _ hm h0 hint) le_rfl
      _ = ENNReal.ofReal (B * (8 * Real.pi * F + 1) * δ) := by
            rw [hI, add_comm, hfin]

end RieszChaos.ProofsB
