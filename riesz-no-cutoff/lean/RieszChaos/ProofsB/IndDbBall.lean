module

public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.IndBPair

@[expose] public section

/-!
# Uniform bounds for the bounds of `eq:independent` (`IndDb`, tasks 4 and 7 inputs)

* `inddb_lintegral_smul`, `inddb_ball_scale`, `inddb_ball_bound`: the scaling
  `∫_{|u| ≤ b} |u|^(-α) du ≤ C b^(3-α)` for `0 < b` and `1 < α < 3`;
* `inddb_spatial_unif`: the spatial marginal of `f` is bounded uniformly in `t ∈ [0, T+1]`;
* `inddb_marg_lintegral`: the spatial marginal representation of `∫ g(z.1) dμ(z)`;
* `inddb_kin_bound`: `sup_x ∫ |K^in(x - z)| dμ(z) ≤ C b^(3-α)`, uniformly in `s`;
* `inddb_mu_kernel_unif`, `inddb_field_unif`: the Riesz field is bounded uniformly in `s`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α : ℝ}

/-- Scaling of a lintegral on `Pos` under `u ↦ b • u`. -/
theorem inddb_lintegral_smul (b : ℝ) (hb : 0 < b) (g : Pos → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : Pos, g (b • u) = ENNReal.ofReal |(b ^ 3)⁻¹| * ∫⁻ u : Pos, g u := by
  have hfr : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure Pos)) hb.ne'
  rw [hfr] at hmap
  calc ∫⁻ u : Pos, g (b • u) = ∫⁻ u, g u ∂(Measure.map (b • ·) volume) :=
        (lintegral_map hg (measurable_const_smul b)).symm
    _ = ENNReal.ofReal |(b ^ 3)⁻¹| * ∫⁻ u : Pos, g u := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

/-- Pointwise scaling of the cut Riesz modulus. -/
theorem inddb_ball_pointwise {α b : ℝ} (hb : 0 < b) (v : Pos) :
    ENNReal.ofReal ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) (b • v))
      = ENNReal.ofReal (b ^ (-α)) *
        ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator (fun u : Pos => ‖u‖ ^ (-α)) v) := by
  by_cases hv : ‖v‖ ≤ 1
  · have hmem : b • v ∈ closedBall (0 : Pos) b := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      exact mul_le_of_le_one_right hb.le hv
    have hmem1 : v ∈ closedBall (0 : Pos) 1 := by
      rw [mem_closedBall_zero_iff]; exact hv
    rw [indicator_of_mem hmem, indicator_of_mem hmem1, norm_smul, Real.norm_eq_abs,
      abs_of_pos hb, Real.mul_rpow hb.le (norm_nonneg _), ENNReal.ofReal_mul
        (Real.rpow_nonneg hb.le _)]
  · have hmem : b • v ∉ closedBall (0 : Pos) b := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      push Not at hv
      exact not_le.mpr (by nlinarith)
    have hmem1 : v ∉ closedBall (0 : Pos) 1 := by
      rw [mem_closedBall_zero_iff]; push Not at hv; exact not_le.mpr hv
    rw [indicator_of_notMem hmem, indicator_of_notMem hmem1]
    simp

/-- The cut Riesz modulus on the ball of radius `b` has lintegral `b^(3-α)` times that on the
unit ball. -/
theorem inddb_ball_scale {α : ℝ} (b : ℝ) (hb : 0 < b) :
    ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)
      = ENNReal.ofReal (b ^ (3 - α)) *
        ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u) := by
  have hgm : Measurable (fun u : Pos => ENNReal.ofReal
      ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).indicator measurableSet_closedBall)
  have hI1m : Measurable (fun u : Pos => ENNReal.ofReal
      ((closedBall (0 : Pos) 1).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).indicator measurableSet_closedBall)
  have h1 := inddb_lintegral_smul b hb _ hgm
  simp_rw [inddb_ball_pointwise (α := α) hb] at h1
  rw [lintegral_const_mul _ hI1m] at h1
  have hb3 : ENNReal.ofReal (b ^ 3) * ENNReal.ofReal |(b ^ 3)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hbc : ENNReal.ofReal (b ^ 3) * ENNReal.ofReal (b ^ (-α)) = ENNReal.ofReal (b ^ (3 - α)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (3 : ℝ) - α = ((3 : ℕ) : ℝ) + -α by push_cast; ring, Real.rpow_add hb,
      Real.rpow_natCast]
  set A := ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
    (fun u : Pos => ‖u‖ ^ (-α)) u) with hA
  set B := ∫⁻ a : Pos, ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator
    (fun u : Pos => ‖u‖ ^ (-α)) a) with hBdef
  calc A = ENNReal.ofReal (b ^ 3) * ENNReal.ofReal |(b ^ 3)⁻¹| * A := by rw [hb3, one_mul]
    _ = ENNReal.ofReal (b ^ 3) * (ENNReal.ofReal (b ^ (-α)) * B) := by rw [mul_assoc, ← h1]
    _ = (ENNReal.ofReal (b ^ 3) * ENNReal.ofReal (b ^ (-α))) * B := by rw [mul_assoc]
    _ = ENNReal.ofReal (b ^ (3 - α)) * B := by rw [hbc]

/-- The cut Riesz modulus on the unit ball is integrable (`1 < α < 3`). -/
theorem inddb_ball_lintegral_lt_top {α : ℝ} (hα3 : α < 3) :
    ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u) < ⊤ := by
  have hfr : (Module.finrank ℝ Pos : ℝ) = 3 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hI : IntegrableOn (fun u : Pos => ‖u‖ ^ (-α)) (ball (0 : Pos) 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (by
        rw [finrank_euclideanSpace_fin]; norm_num) (by rw [hfr]; exact hα3) ?_
      (indb_kernel_norm_measurable α).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  have hInt : Integrable ((ball (0 : Pos) 2).indicator (fun u : Pos => ‖u‖ ^ (-α))) :=
    hI.integrable_indicator Metric.isOpen_ball.measurableSet
  have hle : ∀ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u) ≤ ENNReal.ofReal ((ball (0 : Pos) 2).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u) := by
    intro u
    refine ENNReal.ofReal_le_ofReal (indicator_le_indicator_of_subset ?_ ?_ u)
    · exact Metric.closedBall_subset_ball (by norm_num)
    · intro a; exact Real.rpow_nonneg (norm_nonneg _) _
  exact (lintegral_mono hle).trans_lt hInt.lintegral_lt_top

/-- Uniform bound: `∫_{|u| ≤ b} |u|^(-α) du ≤ C b^(3-α)` for all `b > 0`. -/
theorem inddb_ball_bound {α : ℝ} (hα3 : α < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b →
      ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) u) ≤ ENNReal.ofReal (C * b ^ (3 - α)) := by
  set B : ENNReal := ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u) with hB
  have hfin : B < ⊤ := inddb_ball_lintegral_lt_top hα3
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun b hb => ?_⟩
  have key : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x * B = ENNReal.ofReal (B.toReal * x) := by
    intro x hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne, mul_comm]
  rw [inddb_ball_scale (α := α) b hb]
  exact (key _ (Real.rpow_nonneg hb.le _)).le

/-- Uniform spatial marginal bound on `[0, T+1]`. -/
theorem inddb_spatial_unif {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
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

/-- Marginal representation: `∫ g(z.1) dμ_s(z) = ∫ ρ_s(x') g(x') dx'`. -/
theorem inddb_marg_lintegral {T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} (hbase : BaseProfile α T f)
    (hs : s ∈ profileTimeInterval T) (g : Pos → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z : Phase, g z.1 ∂(vlasovMeasure f s) =
      ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * g x' := by
  have hfm := indb_fs_measurable hbase hs
  have hgm : Measurable (fun z : Phase => g z.1) := hg.comp measurable_fst
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm hgm, Measure.volume_eq_prod]
  rw [lintegral_prod _ ((hfm.mul hgm).aemeasurable)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply]
  have hae : AEMeasurable (fun v' : Pos => ENNReal.ofReal (f s (x', v'))) volume :=
    (hfm.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_mul_const'' _ hae]

/-- The cut kernel modulus: `‖ind_Kin α b v‖ = 1_{|v| ≤ b} |v|^(-α)`. -/
theorem inddb_ind_Kin_norm {α : ℝ} (hα0 : 0 < α) (b : ℝ) (v : Pos) :
    ‖ind_Kin α b v‖ = (closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) v := by
  unfold ind_Kin
  by_cases h : ‖v‖ ≤ b
  · have hm : v ∈ closedBall (0 : Pos) b := by rw [mem_closedBall_zero_iff]; exact h
    rw [if_pos h, indicator_of_mem hm, indb_kernel_norm_eq hα0]
  · have hm : v ∉ closedBall (0 : Pos) b := by rw [mem_closedBall_zero_iff]; exact h
    rw [if_neg h, indicator_of_notMem hm, norm_zero]

/-- **Kin bound.** `∫ |K^in(x - z)| dμ_s(z) ≤ C b^(3-α)` uniformly in `s ∈ [0,T+1]`, `x`, `b > 0`. -/
theorem inddb_kin_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, s ∈ profileTimeInterval T → ∀ b : ℝ, 0 < b → ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position z)‖) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal (C * b ^ (3 - α)) := by
  have hα0 : 0 < α := by linarith [hα.1]
  obtain ⟨M, hMne, hMx⟩ := inddb_spatial_unif hbase
  obtain ⟨Cb, hCb0, hCb⟩ := inddb_ball_bound (α := α) hα.2
  refine ⟨M.toReal * Cb, mul_nonneg ENNReal.toReal_nonneg hCb0, fun s hs b hb x => ?_⟩
  have hGm : Measurable (fun u : Pos => ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).indicator measurableSet_closedBall)
  have hpt : ∀ z : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position z)‖) =
      ENNReal.ofReal ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) (x - position z)) := by
    intro z; rw [inddb_ind_Kin_norm hα0]
  simp_rw [hpt]
  have hm := inddb_marg_lintegral (s := s) hbase hs
    (fun x' : Pos => ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) (x - x'))) (hGm.comp (measurable_const.sub measurable_id))
  refine le_trans (le_of_eq hm) ?_
  have hmono : ∀ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v'))) * ENNReal.ofReal
      ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) (x - x'))
      ≤ M * ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (x - x')) := fun x' =>
    by gcongr; exact hMx s hs x'
  calc _ ≤ ∫⁻ x' : Pos, M * ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) (x - x')) := lintegral_mono hmono
    _ = M * ∫⁻ u : Pos, ENNReal.ofReal ((closedBall (0 : Pos) b).indicator
        (fun u : Pos => ‖u‖ ^ (-α)) u) := by
        rw [lintegral_const_mul' M _ hMne]
        congr 1
        exact lintegral_sub_left_eq_self (fun u : Pos => ENNReal.ofReal
          ((closedBall (0 : Pos) b).indicator (fun u : Pos => ‖u‖ ^ (-α)) u)) x
    _ ≤ M * ENNReal.ofReal (Cb * b ^ (3 - α)) := by gcongr; exact hCb b hb
    _ = ENNReal.ofReal M.toReal * ENNReal.ofReal (Cb * b ^ (3 - α)) := by
        rw [ENNReal.ofReal_toReal hMne]
    _ = ENNReal.ofReal (M.toReal * (Cb * b ^ (3 - α))) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ = ENNReal.ofReal (M.toReal * Cb * b ^ (3 - α)) := by rw [mul_assoc]

/-- The kernel `|K(x - z)|` has a uniform `L¹(μ_s)` bound. -/
theorem inddb_mu_kernel_unif {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, s ∈ profileTimeInterval T → ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  obtain ⟨M, hMne, hMx⟩ := inddb_spatial_unif hbase
  have hL : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne (indb_loc_lintegral_lt_top hα.2).ne,
      ENNReal.one_ne_top⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1).toReal, ENNReal.toReal_nonneg, fun s hs x => ?_⟩
  rw [ENNReal.ofReal_toReal hL]
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  have hgm : Measurable (fun x' : Pos => ENNReal.ofReal (‖x - x'‖ ^ (-α))) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).comp (measurable_const.sub measurable_id))
  rw [inddb_marg_lintegral (s := s) hbase hs _ hgm]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')))
          (fun x' => hMx s hs x') x
    _ = _ := by rw [indb_R_lintegral_eq_one hbase hframe hs]

/-- Uniform field bound `sup_{s,x} |E_s(x)| ≤ C`. -/
theorem inddb_field_unif {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, s ∈ profileTimeInterval T → ∀ x : Pos,
      ‖rieszField α f s x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := inddb_mu_kernel_unif hα hbase hframe
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  rw [indd_marginal hα hbase hframe hs x]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hmeasK.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 (hC s hs x)


end RieszChaos.ProofsB
