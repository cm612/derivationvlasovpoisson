module

public import VPFPChaos.Tracking.L.TailCube
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Block L: kernel moment bounds

This file proves the layer-cake auxiliary estimates and the radial bound for
`|z|⁻²` on a ball in `ℝ³`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.X2
open scoped NNReal ENNReal Pointwise

/-- On `Ioi 0`, `t ≤ ‖z‖⁻²` iff `‖z‖ ≤ t^{-1/2}` apart from `z = 0`. -/
lemma trkL_ball_cond_eq {t : ℝ} (ht : 0 < t) :
    {z : Pos | t ≤ ‖z‖ ^ (-2 : ℝ)} =
      Metric.closedBall (0 : Pos) (t ^ (-(1 / 2 : ℝ))) \ {0} := by
  ext z
  by_cases hz : z = 0
  · subst hz
    have h0 : (0 : ℝ) ^ (-2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hrz : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    simp [h0, not_le.mpr ht, hrz]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hrz : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    have ht_eq : (t ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) = t := by
      have h1 : (-(1 / 2 : ℝ)) * (-2 : ℝ) = 1 := by norm_num
      rw [← Real.rpow_mul ht.le]
      rw [h1, Real.rpow_one]
    have hiff := Real.rpow_le_rpow_iff_of_neg hrz hzn (by norm_num : (-2 : ℝ) < 0)
    rw [ht_eq] at hiff
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Set.mem_sdiff,
      Set.mem_singleton_iff, hz, not_false_eq_true, and_true]
    exact hiff

/-- The closed balls of radius `r` and `R` intersect in the ball of the smaller radius. -/
lemma trkL_closedBall_inter {r R : ℝ} :
    (Metric.closedBall (0 : Pos) r) ∩ (Metric.closedBall (0 : Pos) R) =
      Metric.closedBall (0 : Pos) (min r R) := by
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_min h1 h2
  · intro h
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

/-- `∫⁻ t in Ioi c, ofReal (t ^ (-3 / 2 : ℝ)) = ofReal (2 c^{-1/2})`. -/
lemma trkL_lintegral_Ioi_rpow_neg_three_halves (c : ℝ) (hc : 0 < c) :
    ∫⁻ t : ℝ in Ioi c, ENNReal.ofReal (t ^ (-3 / 2 : ℝ))
      = ENNReal.ofReal (2 * c ^ (-(1 / 2 : ℝ))) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioi c) := by
    have h := integrableOn_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := c) (by norm_num) hc
    simpa using h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] (fun t : ℝ => t ^ (-3 / 2 : ℝ)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := hc.trans ht
    exact Real.rpow_nonneg ht'.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [integral_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := c) (by norm_num) hc]
  congr 1
  have hc1 : c ^ ((-3 / 2 : ℝ) + 1) = c ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [hc1]
  ring

/-- Radial bound for `|z|⁻²` on a ball of radius `r`: at most `8π r`. -/
theorem trkL_lintegral_norm_inv_sq_ball (r : ℝ) (hr : 0 < r) :
    ∫⁻ z : Pos in Metric.closedBall (0 : Pos) r, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume
      ≤ ENNReal.ofReal (8 * Real.pi * r) := by
  let B : Set Pos := Metric.closedBall (0 : Pos) r
  have hfun_eq : (fun z : Pos => ((‖z‖ ^ 2)⁻¹ : ℝ)) = fun z : Pos => ‖z‖ ^ (-2 : ℝ) := by
    funext z
    rw [← Real.rpow_natCast (‖z‖) 2, ← Real.rpow_neg (norm_nonneg z)]
    norm_num
  have hmeas : AEMeasurable (fun z : Pos => ‖z‖ ^ (-2 : ℝ)) (volume.restrict B) :=
    (by fun_prop : Measurable (fun z : Pos => ‖z‖ ^ (-2 : ℝ))).aemeasurable
  have hnn : 0 ≤ᵐ[volume.restrict B] fun z : Pos => ‖z‖ ^ (-2 : ℝ) :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg z) _
  have hlc := lintegral_eq_lintegral_meas_le (volume.restrict B) hnn hmeas
  have hleft : ∫⁻ z in B, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂volume =
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) ∂(volume.restrict B) := by
    apply lintegral_congr
    intro z
    rw [show ((‖z‖ ^ 2)⁻¹ : ℝ) = ‖z‖ ^ (-2 : ℝ) from congrFun hfun_eq z]
  rw [hleft, hlc]
  let c : ℝ := r ^ (-2 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos hr _
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      (volume.restrict B) {z : Pos | t ≤ ‖z‖ ^ (-2 : ℝ)} ≤
        if t ≤ c then ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3)
        else ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    set R : ℝ := t ^ (-(1 / 2 : ℝ)) with hRdef
    have hRpos : 0 < R := Real.rpow_pos_of_pos ht0 _
    have hsetm : MeasurableSet ((Metric.closedBall (0 : Pos) R) \ {0}) :=
      (Metric.isClosed_closedBall.measurableSet).diff (measurableSet_singleton 0)
    have hvol : (volume.restrict B) {z : Pos | t ≤ ‖z‖ ^ (-2 : ℝ)} =
        volume (Metric.closedBall (0 : Pos) (min r R)) := by
      rw [trkL_ball_cond_eq ht0, hRdef, Measure.restrict_apply hsetm]
      have hseteq : ((Metric.closedBall (0 : Pos) R) \ {0}) ∩ B =
          ((Metric.closedBall (0 : Pos) R) ∩ B) \ {0} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, and_left_comm, and_comm]
      rw [hseteq]
      have hzero : volume ({0} : Set Pos) = 0 := by simp
      have hnull : volume (((Metric.closedBall (0 : Pos) R) ∩ B) ∩ {0}) = 0 :=
        measure_mono_null Set.inter_subset_right hzero
      rw [measure_sdiff_null' hnull]
      have hInter : (Metric.closedBall (0 : Pos) R) ∩ B =
          Metric.closedBall (0 : Pos) (min R r) := by
        simpa [B] using trkL_closedBall_inter (r := R) (R := r)
      rw [hInter, min_comm]
    rw [hvol, EuclideanSpace.volume_closedBall_fin_three]
    have hmin_nonneg : 0 ≤ min r R := le_min hr.le hRpos.le
    have hvol_eq : ENNReal.ofReal (min r R) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) =
        ENNReal.ofReal ((4 * Real.pi / 3) * (min r R) ^ 3) := by
      rw [← ENNReal.ofReal_pow hmin_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [hvol_eq]
    by_cases hle : t ≤ c
    · rw [if_pos hle]
      have hRge : r ≤ R := by
        have h1 : c ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos ht0 hle (by norm_num)
        have hc' : c ^ (-(1 / 2 : ℝ)) = r := by
          rw [show c = r ^ (-2 : ℝ) from rfl, ← Real.rpow_mul hr.le]
          norm_num
        simpa [hRdef] using hc'.symm.trans_le h1
      have hmin : min r R = r := min_eq_left hRge
      rw [hmin]
    · rw [if_neg hle]
      have hRle : R ≤ r := by
        have h1 : t ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hc (le_of_lt (lt_of_not_ge hle)) (by norm_num)
        have hc' : c ^ (-(1 / 2 : ℝ)) = r := by
          rw [show c = r ^ (-2 : ℝ) from rfl, ← Real.rpow_mul hr.le]
          norm_num
        simpa [hRdef] using h1.trans_eq hc'
      have hmin : min r R = R := min_eq_right hRle
      rw [hmin]
      have hpow : R ^ 3 = t ^ (-3 / 2 : ℝ) := by
        rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        norm_num
      rw [hpow, ENNReal.ofReal_mul (by positivity)]
  let F : ℝ → ℝ≥0∞ := fun t =>
    if t ≤ c then ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3)
    else ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (t ^ (-3 / 2 : ℝ))
  have hstep1 : ∫⁻ t : ℝ in Ioi (0 : ℝ), (volume.restrict B) {z : Pos | t ≤ ‖z‖ ^ (-2 : ℝ)}
      ≤ ∫⁻ t : ℝ in Ioi (0 : ℝ), F t ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c ∪ Set.Ioi c := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases hle : t ≤ c
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨h, _⟩ | h)
      · exact h
      · linarith
  have hpiece1 : ∫⁻ t : ℝ in Ioc (0 : ℝ) c, F t ∂volume
      = ENNReal.ofReal ((4 * Real.pi / 3) * r) := by
    have hcongr : ∫⁻ t : ℝ in Ioc (0 : ℝ) c, F t ∂volume =
        ∫⁻ _t : ℝ in Ioc (0 : ℝ) c, ENNReal.ofReal ((4 * Real.pi / 3) * r ^ 3) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [F]
      rw [if_pos ht.2]
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [show c - 0 = c by ring, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hc2 : c = r ^ (-2 : ℝ) := rfl
    rw [hc2]
    have h1 : (r : ℝ) ^ (3 : ℝ) * r ^ (-2 : ℝ) = r := by
      rw [← Real.rpow_add hr]
      norm_num
    have h2 : r ^ (3 : ℕ) = r ^ (3 : ℝ) := (Real.rpow_natCast r 3).symm
    calc (4 * Real.pi / 3) * r ^ 3 * r ^ (-2 : ℝ)
        = (4 * Real.pi / 3) * (r ^ (3 : ℝ) * r ^ (-2 : ℝ)) := by rw [h2]; ring
      _ = (4 * Real.pi / 3) * r := by rw [h1]
  have hpiece2 : ∫⁻ t : ℝ in Ioi c, F t ∂volume
      = ENNReal.ofReal ((8 * Real.pi / 3) * r) := by
    have hcongr : ∫⁻ t : ℝ in Ioi c, F t ∂volume =
        ∫⁻ t : ℝ in Ioi c,
          ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (t ^ (-3 / 2 : ℝ)) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [F]
      rw [if_neg (not_le.mpr ht)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      trkL_lintegral_Ioi_rpow_neg_three_halves c hc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hc' : c ^ (-(1 / 2 : ℝ)) = r := by
      rw [show c = r ^ (-2 : ℝ) from rfl, ← Real.rpow_mul hr.le]
      norm_num
    rw [hc']
    ring
  have hFint : ∫⁻ t : ℝ in Ioi (0 : ℝ), F t ∂volume
      ≤ ENNReal.ofReal (4 * Real.pi / 3 * r) + ENNReal.ofReal (8 * Real.pi / 3 * r) := by
    calc ∫⁻ t : ℝ in Ioi (0 : ℝ), F t ∂volume
        = ∫⁻ t : ℝ in Set.Ioc (0 : ℝ) c ∪ Set.Ioi c, F t ∂volume := by rw [hunion]
      _ ≤ ∫⁻ t : ℝ in Ioc (0 : ℝ) c, F t ∂volume +
            ∫⁻ t : ℝ in Ioi c, F t ∂volume := by
          exact lintegral_union_le F (Set.Ioc (0 : ℝ) c) (Set.Ioi c)
      _ = _ := by rw [hpiece1, hpiece2]
  calc ∫⁻ t : ℝ in Ioi (0 : ℝ), (volume.restrict B) {z : Pos | t ≤ ‖z‖ ^ (-2 : ℝ)}
      ≤ ∫⁻ t : ℝ in Ioi (0 : ℝ), F t ∂volume := hstep1
    _ ≤ ENNReal.ofReal (4 * Real.pi / 3 * r) + ENNReal.ofReal (8 * Real.pi / 3 * r) := hFint
    _ = ENNReal.ofReal (4 * Real.pi * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (8 * Real.pi * r) := by
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_pos
        nlinarith


end VPFPChaos.Tracking
