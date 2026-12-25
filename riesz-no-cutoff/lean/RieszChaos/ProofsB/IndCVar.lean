module

public import RieszChaos.ProofsB.IndCDefs
public import RieszChaos.ProofsB.IndA0
public import RieszChaos.ProofsB.IndBPair
public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.ProofsB.ShlCentre
public import RieszChaos.ProofsB.ShlPointB
public import RieszChaos.ProofsB.MshKernel

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

/-- A slab bound: if the spatial marginal of `vlasovMeasure f s` has density at most `M`
in `x`, then the mass of `{z | z.1 ∈ A}` is at most `M · vol A`. -/
lemma indc_mu_slab (f : ℝ → Phase → ℝ) (s : ℝ) (M : ℝ≥0∞)
    (hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f s z)))
    (hρ : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M) {A : Set Pos}
    (hA : MeasurableSet A) :
    vlasovMeasure f s {z : Phase | z.1 ∈ A} ≤ M * volume A := by
  have hS : MeasurableSet {z : Phase | z.1 ∈ A} := measurable_fst hA
  unfold vlasovMeasure
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod Pos Pos,
    lintegral_prod _ (hmeas.indicator hS).aemeasurable]
  calc ∫⁻ x : Pos, ∫⁻ y : Pos, {z : Phase | z.1 ∈ A}.indicator
          (fun z => ENNReal.ofReal (f s z)) (x, y)
      ≤ ∫⁻ x : Pos, A.indicator (fun _ => M) x := by
        refine lintegral_mono (fun x => ?_)
        by_cases hx : x ∈ A
        · simp only [Set.indicator, hx, Set.mem_setOf_eq, if_true]
          exact hρ x
        · simp [Set.indicator, hx]
    _ = M * volume A := lintegral_indicator_const hA M

/-- The pointwise bound of the shell kernel: the score is bounded and the centring field is
`O(r^{3-α})`, the Riesz kernel `K_r` is bounded by `2^α r^{-α}` on `|x| ≤ 2r`. The constants
do not depend on `r`, `s`, `z`, `z'`. -/
lemma indc_shell_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} (hα : 0 < α)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      |shellSymmetrisedKernel α χ r f s z z'| ≤
        2 * B * (2 ^ α * r ^ (-α)) * (if ‖position z - position z'‖ ≤ 2 * r then 1 else 0)
          + 2 * B * C * r ^ (3 - α) := by
  obtain ⟨B, hB0, -, -, hBs, -⟩ := shl_score_facts hbase
  obtain ⟨C, hC0, hC⟩ := shl_centre_field_le hα hbase hχ
  refine ⟨B, C, hB0, hC0, ?_⟩
  intro r hr s hs z z'
  rw [shl_shell_symm_eq]
  have hK := shl_shell_kernel_le hα hχ hr (position z - position z')
  have hKb : ‖shellRieszKernel α χ r (position z - position z')‖ ≤
      2 ^ α * r ^ (-α) * (if ‖position z - position z'‖ ≤ 2 * r then 1 else 0) := by
    refine hK.trans ?_; split_ifs <;> simp
  have hd : ‖velocityScore f s z - velocityScore f s z'‖ ≤ 2 * B := by
    have := norm_sub_le (velocityScore f s z) (velocityScore f s z')
    linarith [hBs s hs z, hBs s hs z']
  have t1 : |⟪velocityScore f s z - velocityScore f s z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ| ≤
      2 * B * (2 ^ α * r ^ (-α) * (if ‖position z - position z'‖ ≤ 2 * r then 1 else 0)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hd hKb (norm_nonneg _) (by positivity)
  have t2 : ∀ w : Phase, |⟪velocityScore f s w, shellRieszField α χ r f s (position w)⟫_ℝ| ≤
      B * (C * r ^ (3 - α)) := by
    intro w
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hBs s hs w) (hC r hr s hs _) (norm_nonneg _) hB0
  have e1 := abs_sub (⟪velocityScore f s z - velocityScore f s z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ -
      ⟪velocityScore f s z, shellRieszField α χ r f s (position z)⟫_ℝ)
      ⟪velocityScore f s z', shellRieszField α χ r f s (position z')⟫_ℝ
  have e2 := abs_sub (⟪velocityScore f s z - velocityScore f s z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ)
      ⟪velocityScore f s z, shellRieszField α χ r f s (position z)⟫_ℝ
  have e3 : 2 * B * C * r ^ (3 - α) = B * (C * r ^ (3 - α)) + B * (C * r ^ (3 - α)) := by ring
  have h1 := t1
  have h2 := t2 z
  have h3 := t2 z'
  linarith

/-- Uniform in time: the spatial marginal density of `vlasovMeasure` is bounded by one constant. -/
lemma indc_spatial_unif {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 4
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (volume : Measure Pos) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have hrp : ∀ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    intro v
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hbound : ∀ t ∈ profileTimeInterval T, ∀ x v : Pos, f t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro t ht x v
    have h := hC t ht (x, v)
    rw [norm_iteratedFDeriv_zero] at h
    have hJ : japaneseBracket (x, v) ^ 4 = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      unfold japaneseBracket phaseNormSq
      have hsq : Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 = 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) :=
        Real.sq_sqrt (by positivity)
      calc Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4
          = (Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 := by ring
        _ = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by rw [hsq]
    rw [hJ] at h
    have hP : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
    have hle : (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg ‖x‖]
    have hfnn : 0 ≤ ‖f t (x, v)‖ := norm_nonneg _
    have hprod : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2 ≤ C := by
      have h2 : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2
          ≤ ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hfnn
      have h3 : ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 ≤ C := by
        rw [mul_comm]; exact h
      exact h2.trans h3
    rw [hrp v]
    have hfle : f t (x, v) ≤ ‖f t (x, v)‖ := Real.le_norm_self _
    have : ‖f t (x, v)‖ ≤ C * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP]
      linarith [hprod]
    linarith [this, mul_comm C (((1 + ‖v‖ ^ 2) ^ 2)⁻¹)]
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)), ?_, fun t ht x => ?_⟩
  · exact (hg.const_mul C).lintegral_lt_top.ne
  · exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hbound t ht x v)

/-- Mass of the pair set `{|x - x'| ≤ 2r}` under the product of two Vlasov densities. -/
lemma indc_pair_ball {f : ℝ → Phase → ℝ} {s : ℝ} (M : ENNReal)
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f s z)))
    (hρ : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M) (r : ℝ) (hr : 0 ≤ r) :
    ((vlasovMeasure f s).prod (vlasovMeasure f s))
        {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} ≤
      M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) := by
  have hS : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} := by
    have : Continuous (fun p : Phase × Phase => ‖p.1.1 - p.2.1‖) := by fun_prop
    exact measurableSet_le this.measurable measurable_const
  rw [Measure.prod_apply hS]
  calc ∫⁻ z, (vlasovMeasure f s) (Prod.mk z ⁻¹' {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r})
          ∂(vlasovMeasure f s)
      ≤ ∫⁻ _z, M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1))
          ∂(vlasovMeasure f s) := by
        refine lintegral_mono (fun z => ?_)
        have hset : Prod.mk z ⁻¹' {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} =
            {w : Phase | w.1 ∈ Metric.closedBall z.1 (2 * r)} := by
          ext w
          simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        rw [hset]
        refine (indc_mu_slab f s M hmeas hρ measurableSet_closedBall).trans (le_of_eq ?_)
        rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin,
          Measure.addHaar_closedBall_eq_addHaar_ball]
    _ = M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Second moment of the shell kernel under the product of the Vlasov densities:
`∫ β² d(μ⊗μ) ≤ K r^{3-2α}` for `0 < r ≤ 1`, with `K` independent of `r` and `s`. -/
lemma indc_shell_L2 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : 1 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s ∈ profileTimeInterval T,
      ∫⁻ p : Phase × Phase, ENNReal.ofReal (shellSymmetrisedKernel α χ r f s p.1 p.2 ^ 2)
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
        ENNReal.ofReal (K * r ^ (3 - 2 * α)) := by
  obtain ⟨B, C, hB0, hC0, hpt⟩ := indc_shell_pointwise (by linarith : (0 : ℝ) < α) hbase hχ
  obtain ⟨M, hMne, hM⟩ := indc_spatial_unif hbase (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hVne : volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hWne : M * volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := ENNReal.mul_ne_top hMne hVne
  refine ⟨2 * (2 * B * 2 ^ α) ^ 2 * 8 * (M * volume (Metric.closedBall (0 : Pos) 1)).toReal
      + 2 * (2 * B * C) ^ 2, by positivity, ?_⟩
  intro r hr hr1 s hs
  have : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hs
  have hmeas := indb_fs_measurable hbase hs
  have hSm : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r} := by
    have : Continuous (fun p : Phase × Phase => ‖p.1.1 - p.2.1‖) := by fun_prop
    exact measurableSet_le this.measurable measurable_const
  have hpt' : ∀ p : Phase × Phase,
      ENNReal.ofReal (shellSymmetrisedKernel α χ r f s p.1 p.2 ^ 2) ≤
        {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}.indicator
          (fun _ => ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2)) p +
        ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2) := by
    intro p
    have h := hpt r hr s hs p.1 p.2
    by_cases hp : p ∈ {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
    · have hp' : ‖position p.1 - position p.2‖ ≤ 2 * r := hp
      rw [if_pos hp', mul_one] at h
      rw [Set.indicator_of_mem hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h2 : |shellSymmetrisedKernel α χ r f s p.1 p.2| ≤
          2 * B * 2 ^ α * r ^ (-α) + 2 * B * C * r ^ (3 - α) := by
        linarith [h]
      nlinarith [abs_nonneg (shellSymmetrisedKernel α χ r f s p.1 p.2), sq_abs (shellSymmetrisedKernel α χ r f s p.1 p.2),
        mul_nonneg (abs_nonneg (shellSymmetrisedKernel α χ r f s p.1 p.2)) (abs_nonneg (shellSymmetrisedKernel α χ r f s p.1 p.2)),
        sq_nonneg (2 * B * 2 ^ α * r ^ (-α) - 2 * B * C * r ^ (3 - α))]
    · have hp' : ¬ ‖position p.1 - position p.2‖ ≤ 2 * r := hp
      rw [if_neg hp', mul_zero, zero_add] at h
      rw [Set.indicator_of_notMem hp, zero_add]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [abs_nonneg (shellSymmetrisedKernel α χ r f s p.1 p.2), sq_abs (shellSymmetrisedKernel α χ r f s p.1 p.2),
        sq_nonneg (2 * B * C * r ^ (3 - α))]
  have hint : ∫⁻ p : Phase × Phase, ENNReal.ofReal (shellSymmetrisedKernel α χ r f s p.1 p.2 ^ 2)
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2) *
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
      + ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2) := by
    calc _ ≤ ∫⁻ p : Phase × Phase, ({p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}.indicator
          (fun _ => ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2)) p +
          ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2))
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
  have e1 : 2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) =
      (2 * (2 * B * 2 ^ α) ^ 2 * 8 * w) * r ^ (3 - 2 * α) := by
    rw [← hr_1]; ring
  have e2 : 2 * (2 * B * C * r ^ (3 - α)) ^ 2 = (2 * (2 * B * C) ^ 2) * (r ^ (3 - α)) ^ 2 := by
    ring
  have e3 : (2 * (2 * B * C) ^ 2) * (r ^ (3 - α)) ^ 2 ≤ (2 * (2 * B * C) ^ 2) * r ^ (3 - 2 * α) :=
    mul_le_mul_of_nonneg_left hr_2 (by positivity)
  have eK : (2 * (2 * B * 2 ^ α) ^ 2 * 8 * w + 2 * (2 * B * C) ^ 2) * r ^ (3 - 2 * α) =
      (2 * (2 * B * 2 ^ α) ^ 2 * 8 * w) * r ^ (3 - 2 * α) +
        (2 * (2 * B * C) ^ 2) * r ^ (3 - 2 * α) := by ring
  have hreal : 2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) +
      2 * (2 * B * C * r ^ (3 - α)) ^ 2 ≤
      (2 * (2 * B * 2 ^ α) ^ 2 * 8 * w + 2 * (2 * B * C) ^ 2) * r ^ (3 - 2 * α) := by
    rw [e1, e2, eK]
    linarith [e3]
  have hX : 0 ≤ 2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w) := by positivity
  have hY : 0 ≤ 2 * (2 * B * C * r ^ (3 - α)) ^ 2 := by positivity
  have h2a : (0 : ℝ) ≤ 2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 := by positivity
  have h2r : (0 : ℝ) ≤ (2 * r) ^ 3 := by positivity
  have hfin : ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2) *
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ 2 * r}
      + ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2) ≤
      ENNReal.ofReal ((2 * (2 * B * 2 ^ α) ^ 2 * 8 * w + 2 * (2 * B * C) ^ 2) * r ^ (3 - 2 * α)) := by
    calc _ ≤ ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2) *
            (M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1))) +
          ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hball bot_le) le_rfl
      _ = ENNReal.ofReal (2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w)) +
            ENNReal.ofReal (2 * (2 * B * C * r ^ (3 - α)) ^ 2) := by
          congr 1
          rw [show M * (ENNReal.ofReal ((2 * r) ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) =
            ENNReal.ofReal ((2 * r) ^ 3) * (M * volume (Metric.closedBall (0 : Pos) 1)) by ring,
            hMV, ENNReal.ofReal_mul h2a, ENNReal.ofReal_mul h2r]
      _ = ENNReal.ofReal ((2 * (2 * B * 2 ^ α * r ^ (-α)) ^ 2 * ((2 * r) ^ 3 * w)) +
            2 * (2 * B * C * r ^ (3 - α)) ^ 2) := (ENNReal.ofReal_add hX hY).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  exact hint.trans hfin

/-- The pair statistic of a square-integrable kernel is square-integrable under the product law. -/
lemma indc_pairAvg_memLp {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (q : X → X → ℝ) (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ)) :
    MemLp (fun W : Fin N → X =>
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) 2
      (Measure.pi fun _ : Fin N => μ) := by
  have hterm : ∀ i j : Fin N, MemLp (fun W : Fin N → X =>
      if i < j then q (W i) (W j) else 0) 2 (Measure.pi fun _ : Fin N => μ) := by
    intro i j
    split_ifs with hij
    · have hne : i ≠ j := ne_of_lt hij
      have hm : Measurable (fun W : Fin N → X => Function.uncurry q (W i, W j)) :=
        hqm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
      have := inda_two_integrable μ ![i, j] (inda_pair_inj hne) (fun x y => q x y ^ 2)
        (hqm.pow_const 2) hI
      simpa using this
    · exact memLp_const 0
  have hS := memLp_finsetSum' (Finset.univ : Finset (Fin N))
    (fun i _ => memLp_finsetSum' (Finset.univ : Finset (Fin N)) (fun j _ => hterm i j))
  have hS' : MemLp (fun W : Fin N → X =>
      ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) 2
      (Measure.pi fun _ : Fin N => μ) := by
    convert hS using 1
    funext W
    simp [Finset.sum_apply]
  exact hS'.const_mul _

/-- An `L²` bound from a lower integral of squares. -/
lemma indc_eLpNorm_two_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : X → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hG : AEStronglyMeasurable G μ)
    (h : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ ≤ ENNReal.ofReal (c ^ 2)) :
    eLpNorm G 2 μ ≤ ENNReal.ofReal c := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hG]
  have h2 : ENNReal.toReal 2 = 2 := by norm_num
  rw [h2]
  have hint : ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ := by
    refine lintegral_congr (fun x => ?_)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hint]
  calc (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂μ) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (c ^ 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal c := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul hc]
        norm_num

/-- Variance bound for the pair statistic of a centred symmetric-free kernel (IND-A0 with the
`L²` moment of the kernel). -/
lemma indc_pairAvg_L2 {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (q : X → X → ℝ) (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcL : ∀ y : X, ∫ x, q x y ∂μ = 0) (hcR : ∀ x : X, ∫ y, q x y ∂μ = 0) {c : ℝ} (hc : 0 ≤ c)
    (hK : ∫⁻ p : X × X, ENNReal.ofReal (q p.1 p.2 ^ 2) ∂(μ.prod μ) ≤ ENNReal.ofReal (c ^ 2)) :
    eLpNorm (fun W : Fin N → X =>
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) 2
      (Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal c := by
  have hmem := indc_pairAvg_memLp (N := N) μ q hqm hI
  have hG2 : Integrable (fun W : Fin N → X =>
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).1 hmem
  have hA0 := inda_A0 (N := N) μ q hqm hI hcL hcR
  have hint : ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) ≤ c ^ 2 := by
    have : ENNReal.ofReal (∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ ENNReal.ofReal (c ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun p => sq_nonneg _)]
      exact hK
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg c)).1 this
  refine indc_eLpNorm_two_le (Measure.pi fun _ : Fin N => μ) _ hc hmem.aestronglyMeasurable ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hG2 (ae_of_all _ fun W => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hA0.trans hint)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **Step 1 (IndCVar).** `‖B_N(β_s)‖_{L²} ≤ C r^{-1/2+d}` uniformly in `N`, `s`, `r ≤ 1`. -/
theorem indc_var_thm {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hdα : d ≤ 2 - α) (hχ : SmoothCutoff χ)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ s ∈ profileTimeInterval T,
      eLpNorm (fun Z : Config N => pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) 2
        (productLaw f s N) ≤ ENNReal.ofReal (C * r ^ (-1 / 2 + d)) := by
  obtain ⟨K, hK0, hK⟩ := indc_shell_L2 hα1 hbase hframe hχ
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun N r hr hr1 s hs => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hs
  have hR : IsRieszExponent α := ⟨hα1, by linarith⟩
  have hcent := msh_shell_separatelyCentred hR hbase hχ hr hs
  have hdiff := msh_shell_differentiableAt hR hbase hχ hr hs
  have hcont : Continuous (fun p : Phase × Phase => shellSymmetrisedKernel α χ r f s p.1 p.2) :=
    continuous_iff_continuousAt.2 fun w => (hdiff w).continuousAt
  have hqm : Measurable (Function.uncurry (shellSymmetrisedKernel α χ r f s)) :=
    Continuous.measurable hcont
  have hI : Integrable (fun p : Phase × Phase => shellSymmetrisedKernel α χ r f s p.1 p.2 ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine ⟨(hqm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]
    exact lt_of_le_of_lt (hK r hr hr1 s hs) ENNReal.ofReal_lt_top
  have hpow : r ^ (3 - 2 * α) ≤ r ^ (-1 + 2 * d) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hsq : (Real.sqrt K * r ^ (-1 / 2 + d)) ^ 2 = K * r ^ (-1 + 2 * d) := by
    rw [mul_pow, Real.sq_sqrt hK0, ← Real.rpow_natCast (r ^ (-1 / 2 + d)) 2,
      ← Real.rpow_mul hr.le]
    have e : (-1 / 2 + d) * ((2 : ℕ) : ℝ) = -1 + 2 * d := by push_cast; ring
    rw [e]
  have hK' : ∫⁻ p : Phase × Phase, ENNReal.ofReal (shellSymmetrisedKernel α χ r f s p.1 p.2 ^ 2)
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ENNReal.ofReal ((Real.sqrt K * r ^ (-1 / 2 + d)) ^ 2) := by
    refine (hK r hr hr1 s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hpow hK0
  rw [show productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s from rfl]
  exact indc_pairAvg_L2 (N := N) (vlasovMeasure f s) (shellSymmetrisedKernel α χ r f s) hqm hI
    hcent.2 hcent.1 (by positivity) hK'

end RieszChaos.ProofsB
