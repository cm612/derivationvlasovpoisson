module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- A time-gap estimate bounds every sublevel measure, with no selection
or differentiability needed in this measure-theoretic step. -/
theorem dwell_sublevel_measure (a b u A R : ℝ) (hu : 0 < u) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (ρ : ℝ → ℝ) (hgap : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
    volume {t ∈ Icc a b | ρ t ≤ R} ≤ ENNReal.ofReal (2*A*R/u) := by
  refine (Real.volume_le_diam _).trans ?_
  apply Metric.ediam_le_of_forall_dist_le
  intro t ht v hv
  rw [Real.dist_eq]
  exact (hgap t ht.1 v hv.1).trans (by
    apply div_le_div_of_nonneg_right _ hu.le
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ht.2 hv.2) hA])

/-- Dyadic shell reciprocal-square integral. The sublevel diameter bound
alone suffices, so no monotonicity of ρ is required. -/
theorem dwell_inverse_square (a b u A r : ℝ) (hu : 0 < u) (hA : 0 ≤ A) (hr : 0 < r)
    (ρ : ℝ → ℝ) (hm : Measurable ρ)
    (hmin : ∀ t ∈ Icc a b, r ≤ ρ t)
    (hgap : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
    (∫⁻ t in Icc a b,ENNReal.ofReal ((ρ t)^(-2:ℝ))) ≤ ENNReal.ofReal (8*A/(r*u)) := by
  let radius (m : ℕ) := (2:ℝ)^m*r
  let S (m : ℕ) := {t : ℝ | ρ t < radius (m+1)}
  let W (m : ℕ) := ENNReal.ofReal ((radius m)^(-2:ℝ))
  have hrad (m : ℕ) : 0 < radius m := by dsimp [radius]; positivity
  have hmeas (m : ℕ) : MeasurableSet (S m) := measurableSet_lt hm measurable_const
  have hterm (m : ℕ) (t : ℝ) : Measurable (S m |>.indicator (fun _ : ℝ => W m)) :=
    measurable_const.indicator (hmeas m)
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc a b), ENNReal.ofReal ((ρ t)^(-2:ℝ)) ≤
      ∑' m : ℕ, (S m).indicator (fun _ => W m) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht
    have hh : 1 ≤ ρ t/r := (one_le_div hr).2 (hmin t ht)
    obtain ⟨m,hm₁,hm₂⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ)<2)
    have hm₁' : radius m ≤ ρ t := (le_div_iff₀ hr).1 hm₁
    have hm₂' : ρ t < radius (m+1) := (div_lt_iff₀ hr).1 hm₂
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [Set.indicator_of_mem (show t ∈ S m from hm₂')]
    apply ENNReal.ofReal_le_ofReal

    exact Real.rpow_le_rpow_of_nonpos (hrad m) hm₁' (by norm_num)
  have hvol (m : ℕ) : volume (Icc a b ∩ S m) ≤ ENNReal.ofReal (2*A*radius (m+1)/u) := by
    refine (measure_mono ?_).trans (dwell_sublevel_measure a b u A (radius (m+1)) hu hA (hrad _).le ρ hgap)
    intro t ht
    exact ⟨ht.1,ht.2.le⟩
  calc
    _ ≤ ∫⁻ t in Icc a b,∑' m : ℕ,(S m).indicator (fun _ => W m) t := lintegral_mono_ae hpoint
    _ = ∑' m : ℕ,∫⁻ t in Icc a b,(S m).indicator (fun _ => W m) t :=
      lintegral_tsum (fun m => (hterm m 0).aemeasurable)
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (4*A/(r*u))*(1/2:ℝ≥0∞)^m := by
      apply ENNReal.tsum_le_tsum
      intro m
      rw [lintegral_indicator (hmeas m),lintegral_const,Measure.restrict_restrict (hmeas m),
        Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_comm]
      refine (mul_le_mul_right (hvol m) _).trans_eq ?_
      unfold W
      rw [← ENNReal.ofReal_mul (by positivity)]
      have he : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
      rw [he,← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_neg (hrad m).le,Real.rpow_ofNat]
      unfold radius
      rw [pow_succ,show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,inv_pow]
      field_simp
      ring
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
      have hhalf : (1-(1/2:ℝ≥0∞))⁻¹ = 2 := by
        have he : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
        rw [he,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num),← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [hhalf,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring


/-- Finite-shell reciprocal integral. The number of occupied scales is the
logarithmic factor; the time-gap estimate is used unchanged. -/
theorem dwell_inverse_linear (a b u A r : ℝ) (hu : 0 < u) (hA : 0 ≤ A) (hr : 0 < r)
    (J : ℕ) (ρ : ℝ → ℝ) (hm : Measurable ρ)
    (hmin : ∀ t ∈ Icc a b, r ≤ ρ t)
    (hmax : ∀ t ∈ Icc a b, ρ t < (2:ℝ)^J*r)
    (hgap : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
    (∫⁻ t in Icc a b,ENNReal.ofReal ((ρ t)⁻¹)) ≤ ENNReal.ofReal (4*A/u*J) := by
  let radius (m : ℕ) := (2:ℝ)^m*r
  let S (m : ℕ) := {t : ℝ | ρ t < radius (m+1)}
  let W (m : ℕ) := ENNReal.ofReal ((radius m)⁻¹)
  have hrad (m : ℕ) : 0 < radius m := by dsimp [radius]; positivity
  have hmeas (m : ℕ) : MeasurableSet (S m) := measurableSet_lt hm measurable_const
  have hmW (m : ℕ) : Measurable ((S m).indicator (fun _ : ℝ => W m)) := measurable_const.indicator (hmeas m)
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc a b), ENNReal.ofReal ((ρ t)⁻¹) ≤
      ∑ m ∈ Finset.range J,(S m).indicator (fun _ => W m) t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht
    have hh : 1 ≤ ρ t/r := (one_le_div hr).2 (hmin t ht)
    obtain ⟨m,hm₁,hm₂⟩ := exists_nat_pow_near hh (by norm_num : (1:ℝ)<2)
    have hm₁' : radius m ≤ ρ t := (le_div_iff₀ hr).1 hm₁
    have hm₂' : ρ t < radius (m+1) := (div_lt_iff₀ hr).1 hm₂
    have hmJ : m < J := by
      by_contra! hj
      have hpow : (2:ℝ)^J ≤ 2^m := pow_le_pow_right₀ (by norm_num) hj
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hpow hr.le).trans hm₁')) (hmax t ht)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hmJ))
    rw [Set.indicator_of_mem (show t ∈ S m from hm₂')]
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ ((hrad m).trans_le hm₁') (hrad m)).2 hm₁')
  have hvol (m : ℕ) : volume (Icc a b ∩ S m) ≤ ENNReal.ofReal (2*A*radius (m+1)/u) := by
    refine (measure_mono (show Icc a b ∩ S m ⊆ {t ∈ Icc a b | ρ t ≤ radius (m+1)} from fun t ht => ⟨ht.1,ht.2.le⟩)).trans (dwell_sublevel_measure a b u A (radius (m+1)) hu hA (hrad _).le ρ hgap)
  calc
    _ ≤ ∫⁻ t in Icc a b,∑ m ∈ Finset.range J,(S m).indicator (fun _ => W m) t := lintegral_mono_ae hpoint
    _ = ∑ m ∈ Finset.range J,∫⁻ t in Icc a b,(S m).indicator (fun _ => W m) t :=
      lintegral_finsetSum _ (fun m _ => hmW m)
    _ ≤ ∑ m ∈ Finset.range J, ENNReal.ofReal (4*A/u) := by
      apply Finset.sum_le_sum
      intro m _
      rw [lintegral_indicator (hmeas m),lintegral_const,Measure.restrict_restrict (hmeas m),
        Measure.restrict_apply MeasurableSet.univ,univ_inter,inter_comm]
      refine (mul_le_mul_right (hvol m) _).trans_eq ?_
      unfold W
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold radius
      rw [pow_succ]
      field_simp [ne_of_gt hr,ne_of_gt hu]
      ring
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]

end RepulsiveChaos.StepRest
