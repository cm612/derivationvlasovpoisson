module

public import RieszChaos.ProofsB.Cut.OuterAnnulusPoint
public import RieszChaos.ProofsB.Cut.OuterAnnulusRegular
public import RieszChaos.ProofsB.IndCVar

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 450000 in
lemma cut_outer_annulus_instant_l2 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα₂ : α ≤ 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 → ∀ s ∈ profileTimeInterval T,
      ∫⁻ p : Phase × Phase, ENNReal.ofReal (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2 ^ 2)
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
        ENNReal.ofReal (K * r ^ (3 - 2 * α)) := by
  obtain ⟨K, hK, hpt⟩ := cut_outer_annulus_point hα hα₂ hbase hχ
  obtain ⟨M, hMne, hM⟩ := indc_spatial_unif hbase (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hVne : volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hWne : M * volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := ENNReal.mul_ne_top hMne hVne
  refine ⟨2 * (K) ^ 2 * 8 * (M * volume (Metric.closedBall (0 : Pos) 1)).toReal
      + 2 * (K) ^ 2, by positivity, ?_⟩
  intro a r ha har hra hr1 s hs
  have hr : 0 < r := ha.trans_le har
  have : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hs
  have hmeas := indb_fs_measurable hbase hs
  have hSm : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} := by
    have : Continuous (fun p : Phase × Phase => ‖p.1.1 - p.2.1‖) := by fun_prop
    exact measurableSet_le this.measurable measurable_const
  have hpt' : ∀ p : Phase × Phase,
      ENNReal.ofReal (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2 ^ 2) ≤
        {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}.indicator
          (fun _ => ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2)) p +
        ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2) := by
    intro p
    have h := (hpt a r ha har hra s hs p.1 p.2).1
    rw [Real.norm_eq_abs] at h
    by_cases hp : p ∈ {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
    · have hp' : ‖position p.1 - position p.2‖ ≤ 2 * r := hp
      rw [ite_eq_left hp', mul_one] at h
      rw [Set.indicator_of_mem hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h2 : |bKernel (cut_annulus_pair α χ a r f) s p.1 p.2| ≤
          K * r ^ (-α) + K * r ^ (3 - α) := by
        linarith [h]
      nlinarith [abs_nonneg (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2), sq_abs (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2),
        mul_nonneg (abs_nonneg (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2)) (abs_nonneg (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2)),
        sq_nonneg (K * r ^ (-α) - K * r ^ (3 - α))]
    · have hp' : ¬ ‖position p.1 - position p.2‖ ≤ 2 * r := hp
      rw [ite_eq_right hp', mul_zero, zero_add] at h
      rw [Set.indicator_of_notMem hp, zero_add]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [abs_nonneg (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2), sq_abs (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2),
        sq_nonneg (K * r ^ (3 - α))]
  have hint : ∫⁻ p : Phase × Phase, ENNReal.ofReal (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2 ^ 2)
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2) *
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
      + ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2) := by
    calc _ ≤ ∫⁻ p : Phase × Phase, ({p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}.indicator
          (fun _ => ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2)) p +
          ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2))
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := lintegral_mono hpt'
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hSm, lintegral_const,
          measure_univ, mul_one]
  have hball := indc_pair_ball (f := f) (s := s) M hmeas (hM s hs) r hr.le
  have hr_1 : (r ^ (-α)) ^ 2 * r ^ 3 = r ^ (3 - 2 * α) := by
    rw [← Real.rpow_natCast (r ^ (-α)) 2, ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hr_2 : (r ^ (3 - α)) ^ 2 ≤ r ^ (3 - 2 * α) := by
    rw [← Real.rpow_natCast (r ^ (3 - α)) 2, ← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by push_cast; linarith)
  set w := (M * volume (Metric.closedBall (0 : Pos) 1)).toReal with hw
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hMV : M * volume (Metric.closedBall (0 : Pos) 1) = ENNReal.ofReal w :=
    (ENNReal.ofReal_toReal hWne).symm
  have e1 : 2 * (K * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) =
      (2 * (K) ^ 2 * 8 * w) * r ^ (3 - 2 * α) := by
    rw [← hr_1]; ring
  have e2 : 2 * (K * r ^ (3 - α)) ^ 2 = (2 * (K) ^ 2) * (r ^ (3 - α)) ^ 2 := by
    ring
  have e3 : (2 * (K) ^ 2) * (r ^ (3 - α)) ^ 2 ≤ (2 * (K) ^ 2) * r ^ (3 - 2 * α) :=
    mul_le_mul_of_nonneg_left hr_2 (by positivity)
  have eK : (2 * (K) ^ 2 * 8 * w + 2 * (K) ^ 2) * r ^ (3 - 2 * α) =
      (2 * (K) ^ 2 * 8 * w) * r ^ (3 - 2 * α) +
        (2 * (K) ^ 2) * r ^ (3 - 2 * α) := by ring
  have hreal : 2 * (K * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) +
      2 * (K * r ^ (3 - α)) ^ 2 ≤
      (2 * (K) ^ 2 * 8 * w + 2 * (K) ^ 2) * r ^ (3 - 2 * α) := by
    rw [e1, e2, eK]
    linarith [e3]
  have hX : 0 ≤ 2 * (K * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) := by positivity
  have hY : 0 ≤ 2 * (K * r ^ (3 - α)) ^ 2 := by positivity
  have h2a : (0 : ℝ) ≤ 2 * (K * r ^ (-α)) ^ 2 := by positivity
  have h2r : (0 : ℝ) ≤ (2 * r) ^ 3 := by positivity
  have hfin : ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2) *
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
      + ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2) ≤
      ENNReal.ofReal ((2 * (K) ^ 2 * 8 * w + 2 * (K) ^ 2) * r ^ (3 - 2 * α)) := by
    calc _ ≤ ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2) *
            (M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1))) +
          ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hball bot_le) le_rfl
      _ = ENNReal.ofReal (2 * (K * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w)) +
            ENNReal.ofReal (2 * (K * r ^ (3 - α)) ^ 2) := by
          congr 1
          rw [show M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) =
            ENNReal.ofReal ((2 * r) ^ 3) * (M * volume (Metric.closedBall (0 : Pos) 1)) by ring,
            hMV, ENNReal.ofReal_mul h2a, ENNReal.ofReal_mul h2r]
      _ = ENNReal.ofReal ((2 * (K * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w)) +
            2 * (K * r ^ (3 - α)) ^ 2) := (ENNReal.ofReal_add hX hY).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  exact hint.trans hfin


local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 500000 in
theorem cut_outer_annulus_variance {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hdα : d ≤ 2 - α) (hχ : SmoothCutoff χ)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a r : ℝ), 0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 → ∀ s ∈ profileTimeInterval T,
      eLpNorm (fun Z : Config N => pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) 2
        (productLaw f s N) ≤ ENNReal.ofReal (C * r ^ (-1 / 2 + d)) := by
  have hR : IsRieszExponent α := ⟨hα1,by linarith⟩
  obtain ⟨K, hK0, hK⟩ := cut_outer_annulus_instant_l2 hR hα2 hbase hframe hχ
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun N a r ha har hra hr1 s hs => ?_⟩
  have hr : 0 < r := ha.trans_le har
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hs
  have hcent := cut_outer_annulus_centred hR hbase hχ ha har hs
  have hdiff := fun w => (cut_outer_annulus_hasFDerivAt hR hbase hχ ha har hs w).differentiableAt
  have hcont : Continuous (fun p : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) s p.1 p.2) :=
    continuous_iff_continuousAt.2 fun w => (hdiff w).continuousAt
  have hqm : Measurable (Function.uncurry (bKernel (cut_annulus_pair α χ a r f) s)) :=
    Continuous.measurable hcont
  have hI : Integrable (fun p : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) s p.1 p.2 ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine ⟨(hqm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]
    exact lt_of_le_of_lt (hK a r ha har hra hr1 s hs) ENNReal.ofReal_lt_top
  have hpow : r ^ (3 - 2 * α) ≤ r ^ (-1 + 2 * d) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hsq : (Real.sqrt K * r ^ (-1 / 2 + d)) ^ 2 = K * r ^ (-1 + 2 * d) := by
    rw [mul_pow, Real.sq_sqrt hK0, ← Real.rpow_natCast (r ^ (-1 / 2 + d)) 2,
      ← Real.rpow_mul hr.le]
    have e : (-1 / 2 + d) * ((2 : ℕ) : ℝ) = -1 + 2 * d := by push_cast; ring
    rw [e]
  have hK' : ∫⁻ p : Phase × Phase, ENNReal.ofReal (bKernel (cut_annulus_pair α χ a r f) s p.1 p.2 ^ 2)
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ENNReal.ofReal ((Real.sqrt K * r ^ (-1 / 2 + d)) ^ 2) := by
    refine (hK a r ha har hra hr1 s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hpow hK0
  rw [show productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s from rfl]
  exact indc_pairAvg_L2 (N := N) (vlasovMeasure f s) (bKernel (cut_annulus_pair α χ a r f) s) hqm hI
    hcent.2 hcent.1 (by positivity) hK'

end RieszChaos.ProofsB
