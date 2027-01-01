module

public import VPFPChaos.Tracking.A2.WeakGood
public import VPFPChaos.Tracking.A2.L2Measurable

/-!
# A2: the bad fields of the dyadic Calderón–Zygmund decomposition

We define the lower corner of a dyadic cube (used as the reference point in the
Hörmander tail estimate), prove the `L¹` bound `∫_{B_c} ‖b_c‖ ≤ 2 ∫_{B_c} ‖Q‖`,
and rewrite `DK_a * b_c` as an integral of the kernel difference against `b_c`,
using that `b_c` has mean zero on its cube.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The lower corner of a dyadic cube, used as a reference point in its support. -/
noncomputable def trkA2_cubeCorner {N : ℕ} (M : ℕ) (c : trkA2_Cube N) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    -((M : ℝ)) + ((c.2 i : ℕ) : ℝ) * trkA2_cubeSide M c.level)

/-- Coordinates of the cube corner. -/
lemma trkA2_cubeCorner_apply {N : ℕ} (M : ℕ) (c : trkA2_Cube N) (i : Fin 3) :
    trkA2_cubeCorner M c i =
      -((M : ℝ)) + ((c.2 i : ℕ) : ℝ) * trkA2_cubeSide M c.level := rfl

/-- A cube is contained in the ball of radius `2` times its side around its corner. -/
lemma trkA2_norm_sub_cubeCorner_le {M : ℕ} (hM : 0 < M) {N : ℕ} (c : trkA2_Cube N)
    {z : Pos} (hz : z ∈ c.set M) :
    ‖z - trkA2_cubeCorner M c‖ ≤ 2 * trkA2_cubeSide M c.level := by
  set s := trkA2_cubeSide M c.level with hsdef
  have hspos : 0 < s := trkA2_cubeSide_pos hM c.level
  have hcoord : ∀ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ≤ s := by
    intro i
    have hzi := hz i
    have hsub : (z - trkA2_cubeCorner M c) i = z i - trkA2_cubeCorner M c i := rfl
    rw [hsub, trkA2_cubeCorner_apply, Real.norm_eq_abs, abs_le]
    have hzi' : -((M : ℝ)) + ((c.2 i : ℕ) : ℝ) * s ≤ z i ∧
        z i < -((M : ℝ)) + (((c.2 i : ℕ) : ℝ) + 1) * s := by
      simpa [trkA2_Cube.set, trkA2_Cube.level, hsdef] using hzi
    constructor <;> linarith [hzi'.1, hzi'.2]
  have hsq : ∑ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ^ 2 ≤ 4 * s ^ 2 := by
    have h1 : ∀ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ^ 2 ≤ s ^ 2 := by
      intro i
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    calc ∑ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ^ 2
        ≤ ∑ _i : Fin 3, s ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * s ^ 2 := by simp
      _ ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg s]
  have hnorm : ‖z - trkA2_cubeCorner M c‖ =
      Real.sqrt (∑ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ^ 2) :=
    PiLp.norm_eq_of_L2 _
  rw [hnorm]
  calc Real.sqrt (∑ i : Fin 3, ‖(z - trkA2_cubeCorner M c) i‖ ^ 2)
      ≤ Real.sqrt (4 * s ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * s := by
        rw [show (4 : ℝ) * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Integrability of a bad field from the integrability of the ambient field. -/
lemma trkA2_bField_integrable_of_integrable {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    (hQm : Measurable Q) (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) :
    Integrable (trkA2_bField M lam Q c) (volume : Measure Pos) := by
  set Bc := c.set M with hBc
  have hCmeas : MeasurableSet Bc := trkA2_Cube_measurable M c
  have hCtop : (volume Bc) ≠ ⊤ := by
    rw [hBc, show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl,
      trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  set a := trkA2_cubeAvg M Q c with ha
  have hdom : Integrable
      (fun z : Pos => ‖Q z‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z +
        ‖a‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z) (volume : Measure Pos) := by
    have h1 : Integrable (Bc.indicator (fun z : Pos => ‖Q z‖)) (volume : Measure Pos) :=
      hQint.norm.indicator hCmeas
    have h2 : Integrable (fun z : Pos => ‖a‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z)
        (volume : Measure Pos) := by
      have hind : Integrable (Bc.indicator fun _ : Pos => (1 : ℝ)) (volume : Measure Pos) :=
        (integrable_indicator_iff hCmeas).mpr (integrableOn_const hCtop (by finiteness))
      exact hind.const_mul ‖a‖
    have hfun : (fun z : Pos => ‖Q z‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z +
        ‖a‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z) =
        fun z : Pos => Bc.indicator (fun z => ‖Q z‖) z +
          ‖a‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z := by
      funext z
      by_cases hz : z ∈ Bc <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    rw [hfun]
    exact h1.add h2
  have hbmeas : AEStronglyMeasurable (trkA2_bField M lam Q c) (volume : Measure Pos) :=
    (trkA2_bField_measurable hQm c).aestronglyMeasurable
  refine hdom.mono' hbmeas (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Bc
  · have hb : trkA2_bField M lam Q c z = Q z - a := trkA2_bField_eq_of_mem hz
    have hnorm : ‖trkA2_bField M lam Q c z‖ ≤ ‖Q z‖ + ‖a‖ := by
      rw [hb]
      exact norm_sub_le _ _
    calc ‖trkA2_bField M lam Q c z‖ ≤ ‖Q z‖ + ‖a‖ := hnorm
      _ = ‖Q z‖ * 1 + ‖a‖ * 1 := by ring
      _ = ‖Q z‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z +
            ‖a‖ * Bc.indicator (fun _ : Pos => (1 : ℝ)) z := by
          simp [Set.indicator_of_mem hz]
  · have hb0 : trkA2_bField M lam Q c z = 0 := trkA2_bField_eq_zero_of_notMem hz
    rw [hb0, norm_zero]
    simp [Set.indicator_of_notMem hz]

/-- The `L¹` norm of a bad field on its cube is at most twice that of `Q`. -/
lemma trkA2_bField_integral_norm_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    (hQm : Measurable Q) (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) :
    ∫ z in c.set M, ‖trkA2_bField M lam Q c z‖ ≤ 2 * ∫ z in c.set M, ‖Q z‖ := by
  set Bc := c.set M with hBc
  have hCmeas : MeasurableSet Bc := trkA2_Cube_measurable M c
  have hCtop : (volume Bc) ≠ ⊤ := by
    rw [hBc, show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl,
      trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  set a := trkA2_cubeAvg M Q c with ha
  have hb_int : Integrable (trkA2_bField M lam Q c) (volume : Measure Pos) :=
    trkA2_bField_integrable_of_integrable hM hQm hQint c
  have hbound_int : IntegrableOn (fun z : Pos => ‖Q z‖ + ‖a‖) Bc (volume : Measure Pos) :=
    (hQint.norm.integrableOn).add (integrableOn_const hCtop (by finiteness))
  have hmono : (∫ z in Bc, ‖trkA2_bField M lam Q c z‖) ≤
      ∫ z in Bc, (‖Q z‖ + ‖a‖) := by
    refine setIntegral_mono_on hb_int.norm.integrableOn hbound_int hCmeas ?_
    intro z hz
    rw [trkA2_bField_eq_of_mem hz]
    exact norm_sub_le _ _
  have hsplit : (∫ z in Bc, (‖Q z‖ + ‖a‖)) =
      (∫ z in Bc, ‖Q z‖) + volume.real Bc * ‖a‖ := by
    rw [integral_add hQint.norm.integrableOn (integrableOn_const hCtop (by finiteness))]
    congr 1
    rw [setIntegral_const, smul_eq_mul]
  have hvolpos : 0 < volume.real Bc := by
    rw [Measure.real_def, hBc, show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl,
      trkA2_dyadicCube_volume_toReal hM]
    exact pow_pos (trkA2_cubeSide_pos hM c.level) 3
  have hvolne : volume.real Bc ≠ 0 := hvolpos.ne'
  have havg_bound : ‖a‖ ≤ (volume.real Bc)⁻¹ * ∫ z in Bc, ‖Q z‖ := by
    have havg_eq : a = (volume.real Bc)⁻¹ • ∫ z in Bc, Q z ∂(volume : Measure Pos) := by
      rw [ha, trkA2_cubeAvg, setAverage_eq]
    have hinvnn : 0 ≤ (volume.real Bc)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    rw [havg_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinvnn]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hinvnn
  have hmul_avg : volume.real Bc * ‖a‖ ≤ ∫ z in Bc, ‖Q z‖ := by
    calc volume.real Bc * ‖a‖
        ≤ volume.real Bc * ((volume.real Bc)⁻¹ * ∫ z in Bc, ‖Q z‖) :=
          mul_le_mul_of_nonneg_left havg_bound hvolpos.le
      _ = ∫ z in Bc, ‖Q z‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hvolne, one_mul]
  have hfinal : (∫ z in Bc, ‖Q z‖) + volume.real Bc * ‖a‖ ≤
      2 * ∫ z in Bc, ‖Q z‖ := by linarith [hmul_avg]
  exact hmono.trans (hsplit.trans_le hfinal)

/-- Mean-zero cancellation: `DK_a * b_c` is the integral of the kernel difference against
the reference point at the cube corner. -/
lemma trkA2_DKQ_bField_eq_diff {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) (y : Pos) :
    trkA2_DKQ φ a (trkA2_bField M lam Q c) y =
      ∫ z in c.set M,
        (trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c))
            (trkA2_bField M lam Q c z) := by
  set b := trkA2_bField M lam Q c with hbdef
  set r := trkA2_cubeCorner M c with hrdef
  have hb_int : Integrable b (volume : Measure Pos) :=
    trkA2_bField_integrable_of_integrable hM hQm hQint c
  have hbmeas : Measurable b := trkA2_bField_measurable hQm c
  have hzero : ∀ z : Pos, z ∉ c.set M →
      trkA2_DKernelCLM φ a (y - z) (b z) = 0 := by
    intro z hz
    have hb0 : b z = 0 := by
      rw [hbdef]
      exact trkA2_bField_eq_zero_of_notMem hz
    rw [hb0]
    exact map_zero _
  have hglob : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (b z))
      (volume : Measure Pos) :=
    trkA2_DKQ_integrand_integrable_L1 hφ ha hbmeas hb_int y
  have hset1 : (∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (b z)) =
      ∫ z in c.set M, trkA2_DKernelCLM φ a (y - z) (b z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  -- integrability of the constant-kernel term on the cube
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_DKernelCLM_bound_global hφ ha
  have hconst_meas : AEStronglyMeasurable
      (fun z : Pos => trkA2_DKernelCLM φ a (y - r) (b z)) (volume : Measure Pos) := by
    have hcont : Continuous (fun v : Pos => trkA2_DKernelCLM φ a (y - r) v) :=
      (trkA2_DKernelCLM φ a (y - r)).continuous
    exact (hcont.measurable.comp hbmeas).aestronglyMeasurable
  have hconst_int : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - r) (b z))
      (volume : Measure Pos) := by
    refine (hb_int.norm.const_mul Ck).mono' hconst_meas (Filter.Eventually.of_forall fun z => ?_)
    calc ‖trkA2_DKernelCLM φ a (y - r) (b z)‖
        ≤ ‖trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖ :=
          (trkA2_DKernelCLM φ a (y - r)).le_opNorm (b z)
      _ ≤ Ck * ‖b z‖ := mul_le_mul_of_nonneg_right (hCk (y - r)) (norm_nonneg _)
  have hconst_zero : (∫ z in c.set M, trkA2_DKernelCLM φ a (y - r) (b z)) = 0 := by
    rw [ContinuousLinearMap.integral_comp_comm _ hb_int.integrableOn]
    have hbzero : (∫ z in c.set M, b z ∂(volume : Measure Pos)) = 0 := by
      rw [hbdef]
      exact trkA2_bField_integral_zero hM hQint c
    rw [hbzero]
    exact map_zero _
  have hdiff : (∫ z in c.set M, trkA2_DKernelCLM φ a (y - z) (b z)) =
      ∫ z in c.set M,
        (trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)) (b z) := by
    have hsub : (∫ z in c.set M,
        (trkA2_DKernelCLM φ a (y - z) (b z) -
          trkA2_DKernelCLM φ a (y - r) (b z))) =
        (∫ z in c.set M, trkA2_DKernelCLM φ a (y - z) (b z)) -
          ∫ z in c.set M, trkA2_DKernelCLM φ a (y - r) (b z) :=
      integral_sub hglob.integrableOn hconst_int.integrableOn
    rw [hconst_zero, sub_zero] at hsub
    rw [← hsub]
    refine setIntegral_congr_fun (trkA2_Cube_measurable M c) ?_
    intro z _
    simp
  calc trkA2_DKQ φ a b y
      = ∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (b z) :=
        trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := b) y
    _ = ∫ z in c.set M, trkA2_DKernelCLM φ a (y - z) (b z) := hset1
    _ = ∫ z in c.set M,
        (trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - r)) (b z) := hdiff

end VPFPChaos.Tracking.A2
