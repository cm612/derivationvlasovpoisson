module

public import ChaosF.Section4.Proofs.RatioDwell

/-! # Time-weighted dwell near a marker visit -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem pth_excess_dwell {N : ℕ} (hN : 2 ≤ N) (a b t v : ℝ) (hab : a ≤ b) (hv : 0 < v)
    (ρ : ℝ → ℝ) (hc : ContinuousOn ρ (Icc a b)) (hm : ∀ u ∈ Icc a b, scRf N ≤ ρ u)
    (hu : ∀ u ∈ Icc a b, ρ u ≤ (N : ℝ)) (hg : ∀ u ∈ Icc a b, |t - u| ≤ 48 * ρ u / v) :
    (∫ u in Icc a b, |t - u| * (12 * charge N / ρ u ^ 2)) ≤
      2000000 * logScale N * (charge N / v ^ 2) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  obtain ⟨J, hJ, hJlog⟩ := ratio_dyadic_count N hN
  have hNscale : (N : ℝ) ≤ (N : ℝ) ^ 2 * scRf N := by
    unfold scRf powScale
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hn]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
  let ρc := fun u => ρ (max a (min u b))
  have hmem (u : ℝ) : max a (min u b) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcont : Continuous ρc :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have he (u : ℝ) (h : u ∈ Icc a b) : ρc u = ρ u := by
    simp only [ρc, min_eq_left h.2, max_eq_right h.1]
  have hmin (u : ℝ) : scRf N ≤ ρc u := hm _ (hmem u)
  have hpos (u : ℝ) : 0 < ρc u := hR.trans_le (hmin u)
  have hρ₀ (u : ℝ) (h : u ∈ Icc a b) : 0 < ρ u := hR.trans_le (hm u h)
  have hmax (u : ℝ) (h : u ∈ Icc a b) : ρc u < (2 : ℝ) ^ J * scRf N := by
    rw [he u h]
    exact ((hu u h).trans hNscale).trans_lt (mul_lt_mul_of_pos_right hJ hR)
  have hgap (u u' : ℝ) (hu₀ : u ∈ Icc a b) (hu₁ : u' ∈ Icc a b) :
      |u - u'| ≤ 48 * (ρc u + ρc u') / v := by
    rw [he u hu₀, he u' hu₁, show u - u' = (u - t) + (t - u') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm u t]
    exact (add_le_add (hg u hu₀) (hg u' hu₁)).trans_eq (by ring)
  have hlin := (ratio_real_dwell_bounds a b v 48 (charge N) (scRf N) hv (by norm_num)
    hq hR J ρc hcont hpos (fun u _ => hmin u) hmax (fun u hu u' hu' => hgap u u' hu hu')).2
  have hlin' : (∫ u in Icc a b, charge N / ρ u) ≤ 4 * 48 * charge N * J / v := by
    refine (setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)).le.trans hlin
    rw [he u hu]
  let C := 12 * 48 / v
  have hC : 0 ≤ C := div_nonneg (by norm_num) hv.le
  have hi : ContinuousOn (fun u => charge N / ρ u) (Icc a b) :=
    continuousOn_const.div hc (fun u hu => (hρ₀ u hu).ne')
  have hw : ContinuousOn (fun u => |t - u| * (12 * charge N / ρ u ^ 2)) (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).abs.mul
      (continuousOn_const.div (hc.pow 2) (fun u hu => pow_ne_zero _ (hρ₀ u hu).ne'))
  calc
    _ ≤ ∫ u in Icc a b, C * (charge N / ρ u) := by
      refine setIntegral_mono_on (hw.integrableOn_compact isCompact_Icc)
        ((continuousOn_const.mul hi).integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
      intro u hu
      refine (mul_le_mul_of_nonneg_right (hg u hu) (div_nonneg (by positivity) (sq_nonneg _))).trans_eq ?_
      dsimp only [C]
      field_simp [(hρ₀ u hu).ne', hv.ne']
    _ = C * (∫ u in Icc a b, charge N / ρ u) := integral_const_mul ..
    _ ≤ C * (4 * 48 * charge N * J / v) := mul_le_mul_of_nonneg_left hlin' hC
    _ = (12 * 48 * 4 * 48) * (J : ℝ) * (charge N / v ^ 2) := by dsimp only [C]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hq (sq_nonneg v))
      have hl : 0 ≤ logScale N := by unfold logScale RepulsiveChaos.logScale; apply Real.log_nonneg; linarith
      linarith

end ChaosF.Proofs
