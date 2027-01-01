module

public import VPFPChaos.Tracking.A2.WeakTools
public import VPFPChaos.Tracking.A2.Interp
public import VPFPChaos.Tracking.A2.DKQMeasurable

/-!
# A2: weak `(1,1)` for bounded fields supported in a box

We combine the dyadic Calderón–Zygmund decomposition with the `L²` bound and the integrated
Hörmander tail estimate.  The bad tail term tends to zero with the depth of the finite
dyadic grid, so the limiting inequality holds with a constant independent of the support
box, the height bound, and the mollifier scale `a`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The weak `(1,1)` constant obtained from a uniform Hörmander tail bound `C_T`. -/
noncomputable def trkA2_weakConst (CT : ℝ) : ℝ :=
  4160 * Real.pi ^ 2 + (4 * Real.pi / 3) * 64 ^ 3 + 4 * CT

/-- The weak `(1,1)` constant is positive when the tail constant is nonnegative. -/
lemma trkA2_weakConst_pos {CT : ℝ} (hCT : 0 ≤ CT) : 0 < trkA2_weakConst CT := by
  unfold trkA2_weakConst
  positivity

/-- The geometric constant `(4π/3) 64³` of the dilated union. -/
noncomputable def trkA2_dilConst : ℝ := 4 * Real.pi / 3 * 64 ^ 3

/-- The dilation constant is nonnegative. -/
lemma trkA2_dilConst_nonneg : 0 ≤ trkA2_dilConst := by
  unfold trkA2_dilConst
  positivity

/-- **Weak `(1,1)` on bounded box-supported fields** with uniform constant depending only
on the mollifier `φ`. -/
theorem trkA2_weak11_bounded_box {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (a : ℝ), 0 < a → ∀ (Q : Pos → Pos) (M0 : ℕ) (B : ℝ),
        0 < M0 → Measurable Q → (∀ z : Pos, ‖Q z‖ ≤ B) →
        (∀ z : Pos, z ∉ trkA2_box M0 → Q z = 0) →
        ∀ t : ℝ, 0 < t →
          volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ≤
            ENNReal.ofReal (A / t) * trkA2_lp 1 Q := by
  obtain ⟨CT, hCT0, hUnif⟩ := trkA2_DKernelCLM_tail_uniform hφ
  refine ⟨trkA2_weakConst CT, trkA2_weakConst_pos hCT0, ?_⟩
  intro a ha Q M0 B hM0 hQm hQbdd hQbox t ht
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  have hlam : 0 < t := ht
  have hQbox0 := hQbox
  -- choose a large box so that the top cube is not good
  have hQint0 : Integrable Q (volume : Measure Pos) :=
    trkA2_integrable_of_bounded_box hM0 hQm hQbdd hQbox0
  have hQint_all : (∫ z : Pos, ‖Q z‖) = ∫ z : Pos, ‖Q z‖ := rfl
  set X : ℝ := (∫ z : Pos, ‖Q z‖) / t with hXdef
  have hX0 : 0 ≤ X := div_nonneg (integral_nonneg fun z => norm_nonneg _) hlam.le
  obtain ⟨M, hMgt⟩ := exists_nat_gt (max (max (M0 : ℝ) 1) X)
  have hM0le : M0 ≤ M := by
    have : (M0 : ℝ) ≤ (max (max (M0 : ℝ) 1) X) := le_trans (le_max_left _ _) (le_max_left _ _)
    have : (M0 : ℝ) < M := lt_of_le_of_lt this hMgt
    exact Nat.cast_le.mp (le_of_lt this)
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ (max (max (M0 : ℝ) 1) X) := le_trans (le_max_right _ _) (le_max_left _ _)
    have : (1 : ℝ) < M := lt_of_le_of_lt this hMgt
    exact le_of_lt this
  have hMpos : 0 < M := by
    have hMnat : 0 < M := by
      by_contra h
      have h0 : M = 0 := Nat.eq_zero_of_not_pos h
      rw [h0] at hM1; norm_num at hM1
    exact hMnat
  have hXM : X ≤ (2 * (M : ℝ)) ^ 3 := by
    have hXlt : X < M := lt_of_le_of_lt (le_max_right _ _) hMgt
    have hM1' : (0 : ℝ) ≤ (M : ℝ) := by positivity
    have hcube : (M : ℝ) ≤ (2 * (M : ℝ)) ^ 3 := by nlinarith [sq_nonneg ((M : ℝ) - 1), hM1]
    linarith
  have hboxsub : trkA2_box M0 ⊆ trkA2_box M := trkA2_box_subset_of_le hM0le
  have hQboxM : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0 :=
    fun z hz => hQbox0 z (fun h => hz (hboxsub h))
  have hQint : Integrable Q (volume : Measure Pos) :=
    trkA2_integrable_of_bounded_box hMpos hQm hQbdd hQboxM
  have hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_bounded_box hMpos hQm hQbdd hQboxM
  have hQboxint : (∫ y in trkA2_box M, ‖Q y‖) = ∫ y : Pos, ‖Q y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hQboxM z hz, norm_zero])
  have hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ t * (2 * (M : ℝ)) ^ 3 := by
    rw [hQboxint]
    have h1 : (∫ z : Pos, ‖Q z‖) = t * X := by
      rw [hXdef]; field_simp [hlam.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hXM hlam.le
  have hlpQ : trkA2_lp 1 Q = ∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖ :=
    trkA2_lp_one_eq_lintegral Q
  have hQ_lp : ENNReal.ofReal (∫ z : Pos, ‖Q z‖) = trkA2_lp 1 Q := by
    rw [hlpQ]
    exact ofReal_integral_eq_lintegral_ofReal hQint.norm
      (Filter.Eventually.of_forall fun z => norm_nonneg _)
  -- the tail datum for this `a`
  have htail_data := trkA2_tail_data_of_uniform hφ ha (hUnif a ha)
  have hbound_N : ∀ N : ℕ,
      volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ≤
        ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
          ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
            ENNReal.ofReal (trkA2_badTail N M t Q) := by
    intro N
    set S := trkA2_maxGoodFinset (N := N) M t Q with hS
    set g := trkA2_gField (N := N) M t Q with hgdef
    set b := trkA2_badSum N M t Q with hbdef
    set U := trkA2_goodUnion N M t Q with hUdef
    set E := trkA2_badDilation N M t Q with hEdef
    have hgm : Measurable g := by
      rw [hgdef]; exact trkA2_gField_measurable (M := M) (N := N) (lam := t) hQm
    have hbm : Measurable b := by
      rw [hbdef]; unfold trkA2_badSum
      exact Finset.measurable_sum _ fun c _ =>
        trkA2_bField_measurable (M := M) (lam := t) hQm c
    have hb_int : Integrable b (volume : Measure Pos) := by
      rw [hbdef]; unfold trkA2_badSum
      exact integrable_finsetSum _ fun c _ =>
        trkA2_bField_integrable_of_integrable hMpos hQm hQint c
    have hg_int : Integrable g (volume : Measure Pos) := by
      rw [hgdef]
      exact trkA2_gField_integrable (N := N) hMpos hlam hQm hQbdd hQint hQboxM hTop
    have hg2 : Integrable (fun z : Pos => ‖g z‖ ^ 2) (volume : Measure Pos) := by
      rw [hgdef]
      exact trkA2_gField_sq_integrable (N := N) hMpos hlam hQm hQbdd hQint hQboxM hTop
    have hQeq : (fun z : Pos => g z + b z) = Q := by
      funext z
      rw [hgdef, hbdef]
      simpa [trkA2_badSum] using
        (trkA2_gField_add_sum_bField (M := M) (N := N) (lam := t) (Q := Q) z)
    have hTlin : ∀ y : Pos,
        trkA2_DKQ φ a Q y =
          trkA2_DKQ φ a g y + trkA2_DKQ φ a b y := by
      intro y
      rw [← hQeq]
      exact trkA2_DKQ_add_L1 hφ ha hgm hbm hg_int hb_int y
    -- cover of the superlevel set at threshold `t`
    have hcover : {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ⊆
        {y : Pos | t / 2 < ‖trkA2_DKQ φ a g y‖} ∪
          {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖} := by
      intro y hy
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have h1 : ‖trkA2_DKQ φ a g y‖ ≤ t / 2 := le_of_not_gt hnot.1
      have h2 : ‖trkA2_DKQ φ a b y‖ ≤ t / 2 := le_of_not_gt hnot.2
      have hy' : t < ‖trkA2_DKQ φ a Q y‖ := hy
      have htri : ‖trkA2_DKQ φ a Q y‖ ≤
          ‖trkA2_DKQ φ a g y‖ + ‖trkA2_DKQ φ a b y‖ := by
        rw [hTlin y]
        exact norm_add_le _ _
      linarith [hy', htri, h1, h2]
    have hvol_le : volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ≤
        volume {y : Pos | t / 2 < ‖trkA2_DKQ φ a g y‖} +
          volume {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖} := by
      exact (measure_mono hcover).trans (measure_union_le _ _)
    -- good part
    have hg_meas : Measurable (trkA2_DKQ φ a g) :=
      trkA2_DKQ_measurable_of_L2 hφ ha hgm hg2
    have hmarkov_g := trkA2_lintegral_markov_sq hg_meas (s := t / 2) (by linarith)
    have hgsq := trkA2_gField_sq_integral_le (N := N) hMpos hlam hQm hQbdd hQint hQboxM hTop
    have hL2g := trkA2_l2_bound_measurable hφ ha g hgm
    have hL2g_sq : (trkA2_lp 2 (trkA2_DKQ φ a g)) ^ 2 ≤
        (ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 g) ^ 2 :=
      pow_le_pow_left hL2g 2
    have hgood_mul :
        ENNReal.ofReal (t ^ 2 / 4) * volume {y : Pos | t / 2 < ‖trkA2_DKQ φ a g y‖} ≤
          ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q +
            ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
              ENNReal.ofReal (trkA2_badTail N M t Q) := by
      have hs_eq : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
      rw [hs_eq] at hmarkov_g
      refine hmarkov_g.trans ?_
      refine hL2g_sq.trans ?_
      have hmulpow : (ENNReal.ofReal (4 * Real.pi) * trkA2_lp 2 g) ^ 2 =
          ENNReal.ofReal ((4 * Real.pi) ^ 2) * (trkA2_lp 2 g) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) 2]
      rw [hmulpow]
      have hgsq_lp : (trkA2_lp 2 g) ^ 2 = ENNReal.ofReal (∫ z : Pos, ‖g z‖ ^ 2) := by
        rw [trkA2_lp_two_sq_eq_lintegral]
        have hconv := (ofReal_integral_eq_lintegral_ofReal hg2
          (Filter.Eventually.of_forall fun z : Pos => sq_nonneg (‖g z‖))).symm
        simpa [Real.rpow_two] using hconv
      rw [hgsq_lp]
      have hgsq_of : ENNReal.ofReal (∫ z : Pos, ‖g z‖ ^ 2) ≤
          ENNReal.ofReal (65 * t * (∫ z : Pos, ‖Q z‖) +
            B * trkA2_badTail N M t Q) :=
        ENNReal.ofReal_le_ofReal hgsq
      refine mul_le_mul_of_nonneg_left hgsq_of (by positivity) |>.trans ?_
      have hnn1 : 0 ≤ 65 * t * (∫ z : Pos, ‖Q z‖) := by positivity
      have hnn2 : 0 ≤ B * trkA2_badTail N M t Q := by
        have hbt : 0 ≤ trkA2_badTail N M t Q :=
          integral_nonneg fun z => norm_nonneg _
        positivity
      rw [ENNReal.ofReal_add hnn1 hnn2]
      have hfirst : ENNReal.ofReal (65 * t * (∫ z : Pos, ‖Q z‖)) =
          ENNReal.ofReal (65 * t) * trkA2_lp 1 Q := by
        rw [← hQ_lp, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 65 * t)]
      have hsecond : ENNReal.ofReal (B * trkA2_badTail N M t Q) =
          ENNReal.ofReal B * ENNReal.ofReal (trkA2_badTail N M t Q) :=
        ENNReal.ofReal_mul hB0
      have hfirst_eq : ENNReal.ofReal ((4 * Real.pi) ^ 2) *
            (ENNReal.ofReal (65 * t) * trkA2_lp 1 Q) =
          ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ 2)]
        congr 1
        ring
      have hsecond_eq : ENNReal.ofReal ((4 * Real.pi) ^ 2) *
            (ENNReal.ofReal B * ENNReal.ofReal (trkA2_badTail N M t Q)) =
          ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
            ENNReal.ofReal (trkA2_badTail N M t Q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ 2)]
      rw [mul_add, hfirst, hsecond, hfirst_eq, hsecond_eq]
    -- bad part: the dilated union `E`
    have hEmeas : MeasurableSet E := by
      rw [hEdef]; exact trkA2_badDilation_measurable N M t Q
    have hUmeas : MeasurableSet U := by
      rw [hUdef]; exact trkA2_goodUnion_measurable N M t Q
    have hdil := trkA2_badDilation_volume_le (N := N) hMpos hlam hQint
    have hdil' : volume E ≤ ENNReal.ofReal (trkA2_dilConst / t) * trkA2_lp 1 Q := by
      rw [hEdef]
      refine hdil.trans ?_
      have hC0 : 0 ≤ trkA2_dilConst := trkA2_dilConst_nonneg
      have hprod : ENNReal.ofReal trkA2_dilConst * ENNReal.ofReal t⁻¹ *
          (∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖) =
          ENNReal.ofReal (trkA2_dilConst / t) * trkA2_lp 1 Q := by
        rw [hlpQ]
        have hdiv : ENNReal.ofReal trkA2_dilConst * ENNReal.ofReal t⁻¹ =
            ENNReal.ofReal (trkA2_dilConst / t) := by
          rw [← ENNReal.ofReal_mul hC0, div_eq_mul_inv]
        rw [hdiv]
      rw [← hprod]
      exact le_rfl
    have hEmul : ENNReal.ofReal (t ^ 2 / 4) * volume E ≤
        ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q := by
      refine (mul_le_mul_of_nonneg_left hdil' (by positivity)).trans ?_
      have hconst : ENNReal.ofReal (t ^ 2 / 4) *
          (ENNReal.ofReal (trkA2_dilConst / t) * trkA2_lp 1 Q) =
          ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)]
        congr 2
        field_simp [ht.ne']
      rw [← hconst]
    -- bad part outside `E`
    have htail_int := fun (c : trkA2_Cube N) (z : Pos) (hz : z ∈ c.set M) =>
      (htail_data (trkA2_cubeCorner M c) z (trkA2_cubeSide M c.level)
        (trkA2_cubeSide_pos hMpos c.level)
        (trkA2_norm_sub_cubeCorner_le hMpos c hz)).1
    have htail_bound := fun (c : trkA2_Cube N) (z : Pos) (hz : z ∈ c.set M) =>
      (htail_data (trkA2_cubeCorner M c) z (trkA2_cubeSide M c.level)
        (trkA2_cubeSide_pos hMpos c.level)
        (trkA2_norm_sub_cubeCorner_le hMpos c hz)).2
    have hbadlint := trkA2_badSum_lintegral_le (lam := t) hφ ha hMpos hQm hQint htail_int htail_bound
    have hbadlint' : ∫⁻ y in Eᶜ,
        ENNReal.ofReal ‖trkA2_DKQ φ a b y‖ ≤
          ENNReal.ofReal (2 * CT) * trkA2_lp 1 Q := by
      refine hbadlint.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (lintegral_mono_set (subset_univ (trkA2_goodUnion N M t Q))).trans ?_
      rw [hlpQ]
      simp [Measure.restrict_univ]
    have hb_meas : Measurable (trkA2_DKQ φ a b) :=
      (trkA2_DKQ_continuous_L1 hφ ha hbm hb_int).measurable
    have hmarkov_b := trkA2_lintegral_markov_inter hb_meas hEmeas.compl
      (s := t / 2) (by linarith)
    have hb_out_mul : ENNReal.ofReal (t ^ 2 / 4) *
        volume (Eᶜ ∩ {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖}) ≤
        ENNReal.ofReal (t * CT) * trkA2_lp 1 Q := by
      have hmul : ENNReal.ofReal (t ^ 2 / 4) =
          ENNReal.ofReal (t / 2) * ENNReal.ofReal (t / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t / 2)]
        congr 1
        ring
      rw [hmul, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hmarkov_b (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left hbadlint' (by positivity)).trans ?_
      rw [← mul_assoc]
      have hcoef : ENNReal.ofReal (t / 2) * ENNReal.ofReal (2 * CT) =
          ENNReal.ofReal (t * CT) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t / 2)]
        congr 1
        ring
      rw [hcoef]
    -- bound the bad set by `E` plus the complement part
    have hbad_mul : ENNReal.ofReal (t ^ 2 / 4) *
        volume {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖} ≤
        ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q +
          ENNReal.ofReal (t * CT) * trkA2_lp 1 Q := by
      have hsub : {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖} ⊆
          E ∪ (Eᶜ ∩ {y : Pos | t / 2 < ‖trkA2_DKQ φ a b y‖}) := by
        intro y hy
        by_cases hE : y ∈ E
        · exact Or.inl hE
        · exact Or.inr ⟨hE, hy⟩
      have hvolb := (measure_mono hsub).trans
        (measure_union_le (μ := (volume : Measure Pos)) _ _)
      have hmono := mul_le_mul_of_nonneg_left hvolb (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ 2 / 4))
      refine hmono.trans ?_
      rw [mul_add]
      exact add_le_add hEmul hb_out_mul
    -- combine good and bad, multiply by `t²/4`
    have hcombined : ENNReal.ofReal (t ^ 2 / 4) *
        volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ≤
        ENNReal.ofReal (t ^ 2 / 4) *
          (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
            ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
              ENNReal.ofReal (trkA2_badTail N M t Q)) := by
      have h1 := mul_le_mul_of_nonneg_left hvol_le
        (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (t ^ 2 / 4))
      refine h1.trans ?_
      rw [mul_add]
      have hsum := add_le_add hgood_mul hbad_mul
      refine hsum.trans ?_
      -- algebra: rearrange the constants
      have ha0 : (0 : ℝ) ≤ 65 * (4 * Real.pi) ^ 2 * t := by positivity
      have hc0 : (0 : ℝ) ≤ trkA2_dilConst * t / 4 := by
        have h := trkA2_dilConst_nonneg
        positivity
      have hd0 : (0 : ℝ) ≤ t * CT := by positivity
      have hL1 : ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q +
          (ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q +
            ENNReal.ofReal (t * CT) * trkA2_lp 1 Q) =
          ENNReal.ofReal (t * trkA2_weakConst CT / 4) * trkA2_lp 1 Q := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hc0 hd0,
          ← ENNReal.ofReal_add ha0 (by positivity)]
        congr 1
        unfold trkA2_weakConst trkA2_dilConst
        ring
      have htail_eq : ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
          ENNReal.ofReal (trkA2_badTail N M t Q) =
          ENNReal.ofReal (t ^ 2 / 4) *
            (ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
              ENNReal.ofReal (trkA2_badTail N M t Q)) := by
        symm
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)]
        congr 1
        field_simp [ht.ne']
        ring
      have hmain_eq : ENNReal.ofReal (t * trkA2_weakConst CT / 4) * trkA2_lp 1 Q =
          ENNReal.ofReal (t ^ 2 / 4) *
            (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q) := by
        symm
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ t ^ 2 / 4)]
        congr 1
        field_simp [ht.ne']
      have hEq : (ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q +
            ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
              ENNReal.ofReal (trkA2_badTail N M t Q)) +
          (ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q +
            ENNReal.ofReal (t * CT) * trkA2_lp 1 Q) =
          ENNReal.ofReal (t ^ 2 / 4) *
            (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
              ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
                ENNReal.ofReal (trkA2_badTail N M t Q)) := by
        calc (ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q +
              ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
                ENNReal.ofReal (trkA2_badTail N M t Q)) +
            (ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q +
              ENNReal.ofReal (t * CT) * trkA2_lp 1 Q)
            = (ENNReal.ofReal (65 * (4 * Real.pi) ^ 2 * t) * trkA2_lp 1 Q +
                (ENNReal.ofReal (trkA2_dilConst * t / 4) * trkA2_lp 1 Q +
                  ENNReal.ofReal (t * CT) * trkA2_lp 1 Q)) +
                ENNReal.ofReal ((4 * Real.pi) ^ 2 * B) *
                  ENNReal.ofReal (trkA2_badTail N M t Q) := by abel
          _ = ENNReal.ofReal (t ^ 2 / 4) *
                (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q) +
                ENNReal.ofReal (t ^ 2 / 4) *
                  (ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
                    ENNReal.ofReal (trkA2_badTail N M t Q)) := by
              rw [hL1, hmain_eq, htail_eq]
          _ = ENNReal.ofReal (t ^ 2 / 4) *
                (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
                  ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
                    ENNReal.ofReal (trkA2_badTail N M t Q)) := by
              rw [mul_add]
      rw [hEq]
    -- cancel the positive factor `t²/4`
    have hcne : ENNReal.ofReal (t ^ 2 / 4) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hctop : ENNReal.ofReal (t ^ 2 / 4) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmain : volume {y : Pos | t < ‖trkA2_DKQ φ a Q y‖} ≤
        ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
          ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
            ENNReal.ofReal (trkA2_badTail N M t Q) :=
      (ENNReal.mul_le_mul_iff_right hcne hctop).mp hcombined
    exact hmain
  -- `badTail` tends to zero with `N`
  have htend : Tendsto (fun N : ℕ => trkA2_badTail N M t Q) atTop (𝓝 0) :=
    trkA2_tendsto_badTail_zero (M := M) hMpos hlam hQm hQint hQboxM
  have hlim : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
        ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
          ENNReal.ofReal (trkA2_badTail N M t Q)) atTop
      (𝓝 (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q + 0)) := by
    refine Tendsto.add tendsto_const_nhds ?_
    have hreal : Tendsto (fun N : ℕ =>
        (64 * Real.pi ^ 2 * B / t ^ 2) * trkA2_badTail N M t Q) atTop (𝓝 0) := by
      simpa using (htend.const_mul (64 * Real.pi ^ 2 * B / t ^ 2))
    have hE := ENNReal.tendsto_ofReal hreal
    have hconst0 : (0 : ℝ) ≤ 64 * Real.pi ^ 2 * B / t ^ 2 := by positivity
    simpa only [ENNReal.ofReal_mul hconst0, ENNReal.ofReal_zero] using hE
  have hlim' : Tendsto (fun N : ℕ =>
      ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q +
        ENNReal.ofReal (64 * Real.pi ^ 2 * B / t ^ 2) *
          ENNReal.ofReal (trkA2_badTail N M t Q)) atTop
      (𝓝 (ENNReal.ofReal (trkA2_weakConst CT / t) * trkA2_lp 1 Q)) := by
    simpa using hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    (Filter.Eventually.of_forall fun N => hbound_N N)

end VPFPChaos.Tracking.A2
