module

public import VPFPChaos.Limit.Kernel
public import VPFPChaos.Hierarchy.FluxGeom

/-!
# Group F, kernel estimates for the flux estimate (blueprint `HIERARCHY.md`, F1 steps 2-3)

Estimates uniform in `N`, `k`, the labels `z`, the index `i` and the time `t`:

* `kernel_torus`, `kernel_whole`: Hölder bounds for the near kernel `d^{-2p'}` (`p' = 256/255`)
  on a measurable set, using the cell decomposition `tile_lintegral` on the torus;
* `vol_matching_le`, `vol_U_le`: the set `U = {y : rd(x_h, y) < 1/N for some h}` has volume
  `≲ N^{-2}` on a cell;
* `kernel_F`: the weighted kernel integral over the admissible set `admSet` is bounded;
* `Hk_lower_adm`, `wk_ratio_rpow`: the energy increment and the `1/255` power of the weight ratio
  `w_k / w_{k+1}` are bounded pointwise on the admissible set;
* `kernel_yu`: the Hölder kernel integral over the added point, uniform in all parameters;
* `holder_weighted`: the weighted Hölder inequality with exponents `256` and `256/255`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos


theorem cell_torus_eq : Geometry.cell Geometry.torus = {z : Pos | ∀ i, z i ∈ Set.Ico (0:ℝ) 1} := by
  ext z; simp [Geometry.cell]

theorem tile_lintegral (F : Pos → ℝ≥0∞) :
    ∫⁻ y, F y = ∑' n : latticeSub, ∫⁻ y in Geometry.cell Geometry.torus, F (y + n) := by
  have hD := box_isAddFundamentalDomain (fun _ => Set.Ico (0:ℝ) 1) (fun _ => measurableSet_Ico)
    (fun _ t => exists_unique_shift_Ico 0 1 t (by ring))
  rw [← cell_torus_eq] at hD
  rw [hD.lintegral_eq_tsum'']
  congr 1
  ext n
  congr 1
  funext y
  show F ((n : Pos) + y) = F (y + (n : Pos))
  rw [add_comm]


theorem cell_norm_le (y : Pos) (hy : y ∈ Geometry.cell Geometry.torus) : ‖y‖ ≤ 2 := by
  rw [cell_torus_eq] at hy
  have h3 : ∀ i, y i ^ 2 ≤ 1 := fun i => by
    have := hy i
    nlinarith [this.1, this.2]
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have : ∑ i : Fin 3, y i ^ 2 ≤ ∑ _i : Fin 3, (1:ℝ) := Finset.sum_le_sum (fun i _ => h3 i)
  simp at this
  nlinarith

theorem cell_measure_pos : 0 < volume (Geometry.cell Geometry.torus) := by
  have hopen : IsOpen {z : Pos | ∀ i, z i ∈ Set.Ioo (0:ℝ) 1} := by
    have e : {z : Pos | ∀ i, z i ∈ Set.Ioo (0:ℝ) 1} = ⋂ i, (fun z : Pos => z i) ⁻¹' Set.Ioo 0 1 := by
      ext z; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i => (isOpen_Ioo).preimage (by fun_prop)
  have hne : ({z : Pos | ∀ i, z i ∈ Set.Ioo (0:ℝ) 1}).Nonempty :=
    ⟨!₂[1/2, 1/2, 1/2], fun i => by fin_cases i <;> norm_num⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume hne) (by
    apply measure_mono
    intro z hz i
    exact ⟨(hz i).1.le, (hz i).2⟩)

theorem cell_measure_lt_top : volume (Geometry.cell Geometry.torus) < ⊤ := by
  have : Geometry.cell Geometry.torus ⊆ Metric.closedBall 0 2 := fun y hy => by
    rw [mem_closedBall_zero_iff]; exact cell_norm_le y hy
  exact lt_of_le_of_lt (measure_mono this) measure_closedBall_lt_top

theorem exp_bound_aux (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 4 * Real.exp (-t / 255) ≤ 255 ^ 4 * 4 ^ 4 := by
  set s := t / 255 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : (1 + s / 4) ≤ Real.exp (s / 4) := by linarith [Real.add_one_le_exp (s / 4)]
  have h2 : (1 + s) ^ 4 ≤ 4 ^ 4 * Real.exp s := by
    have h4 : (1 + s) ≤ 4 * Real.exp (s / 4) := by linarith
    have hpow : (1 + s) ^ 4 ≤ (4 * Real.exp (s / 4)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h4 4
    have : (4 * Real.exp (s / 4)) ^ 4 = 4 ^ 4 * Real.exp s := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    linarith
  have ht' : 1 + t = 255 * (1 + s) - 254 := by rw [hs]; ring
  have h3 : (1 + t) ≤ 255 * (1 + s) := by rw [ht']; linarith
  have h5 : (1 + t) ^ 4 ≤ 255 ^ 4 * (1 + s) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h3 4
    nlinarith
  have hexp : Real.exp (-t / 255) = Real.exp (-s) := by rw [hs]; ring_nf
  rw [hexp]
  have h6 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  calc (1 + t) ^ 4 * Real.exp (-s) ≤ 255 ^ 4 * (1 + s) ^ 4 * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ ≤ 255 ^ 4 * (4 ^ 4 * Real.exp s) * Real.exp (-s) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 255 ^ 4 * 4 ^ 4 := by
        have : 255 ^ 4 * (4 ^ 4 * Real.exp s) * Real.exp (-s) = 255 ^ 4 * 4 ^ 4 * (Real.exp (-s) * Real.exp s) := by ring
        rw [this, h6, mul_one]

theorem exp_integrable_lt_top : ∫⁻ z : Pos, ENNReal.ofReal (Real.exp (-‖z‖ / 255)) < ⊤ := by
  have hint : Integrable (fun z : Pos => (1 + ‖z‖) ^ (-(4:ℝ))) volume := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]; norm_num
  have hle : ∀ z : Pos, Real.exp (-‖z‖ / 255) ≤ (255 ^ 4 * 4 ^ 4) * (1 + ‖z‖) ^ (-(4:ℝ)) := by
    intro z
    have hb := exp_bound_aux ‖z‖ (norm_nonneg z)
    have hpos : 0 < (1 + ‖z‖) ^ (4:ℕ) := by positivity
    have e4 : (1 + ‖z‖) ^ (4:ℝ) = (1 + ‖z‖) ^ (4:ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [Real.rpow_neg (by positivity), e4]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith [Real.exp_pos (-‖z‖ / 255)]
  calc ∫⁻ z : Pos, ENNReal.ofReal (Real.exp (-‖z‖ / 255))
      ≤ ∫⁻ z : Pos, ENNReal.ofReal ((255 ^ 4 * 4 ^ 4) * (1 + ‖z‖) ^ (-(4:ℝ))) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hle z)
    _ = ENNReal.ofReal (255 ^ 4 * 4 ^ 4 : ℝ) * ∫⁻ z : Pos, ENNReal.ofReal ((1 + ‖z‖) ^ (-(4:ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr; intro z
        rw [ENNReal.ofReal_mul (by positivity)]
    _ < ⊤ := by
        apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        exact hint.lintegral_lt_top


theorem lattice_exp_tsum_lt_top :
    ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) < ⊤ := by
  set F : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-‖z‖ / 255)) with hFdef
  have htile := tile_lintegral F
  have hfin : ∫⁻ y, F y < ⊤ := exp_integrable_lt_top
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 / 255)) * volume (Geometry.cell Geometry.torus)
    with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (by simpa using Real.exp_pos _) cell_measure_pos.ne'
  have hctop : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top cell_measure_lt_top.ne
  have hFm : Measurable F := by
    simp only [hFdef]; fun_prop
  have hterm : ∀ n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) * c ≤
      ∫⁻ y in Geometry.cell Geometry.torus, F (y + n) := by
    intro n
    have hmeas : Measurable (fun y : Pos => F (y + (n : Pos))) := hFm.comp (measurable_add_const _)
    calc ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) * c
        = ∫⁻ y in Geometry.cell Geometry.torus,
            ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) * ENNReal.ofReal (Real.exp (-2 / 255)) := by
          rw [hcdef, setLIntegral_const]
          ring
      _ ≤ ∫⁻ y in Geometry.cell Geometry.torus, F (y + n) := by
          apply setLIntegral_mono hmeas
          intro y hy
          have hyn : ‖y + (n : Pos)‖ ≤ ‖(n : Pos)‖ + 2 := by
            have := norm_add_le y (n : Pos)
            linarith [cell_norm_le y hy]
          simp only [hFdef]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          linarith
  have hsum : (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) * c ≤ ∫⁻ y, F y := by
    rw [← ENNReal.tsum_mul_right]
    rw [htile]
    exact ENNReal.tsum_le_tsum hterm
  by_contra hcon
  push Not at hcon
  have htop : (∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) = ⊤ := top_unique hcon
  rw [htop, ENNReal.top_mul hc0] at hsum
  exact absurd (lt_of_le_of_lt hsum hfin) (lt_irrefl _)


/-! ## Local kernel majorant and Hölder on cells -/

/-- Real exponent `p' = 256/255` (`p' = p/(p-1)` for `p = 256`). -/
noncomputable def near_exp : ℝ := 2 * (256 / 255 : ℝ)

/-- The kernel majorant `d^{-2p'}` on the set `d < 1/2`, `d = dper(x - y)`. -/
noncomputable def nearK (G : Geometry) (x y : Pos) : ℝ :=
  if dper G (x - y) < 1 / 2 then dper G (x - y) ^ (-near_exp) else 0

/-- The majorant `|z|^{-t}` on the ball of radius `1/2`, as an `ℝ≥0∞`-valued function. -/
noncomputable def ballE (t : ℝ) (z : Pos) : ℝ≥0∞ :=
  if ‖z‖ < 1 / 2 then ENNReal.ofReal (‖z‖ ^ (-t)) else 0

theorem dper_whole (z : Pos) : dper Geometry.whole z = ‖z‖ := by
  unfold dper
  simp [Geometry.periods, Metric.infDist_singleton, dist_zero_right]

theorem nearK_nonneg (G : Geometry) (x y : Pos) : 0 ≤ nearK G x y := by
  unfold nearK
  split_ifs
  · exact Real.rpow_nonneg (Metric.infDist_nonneg) _
  · exact le_rfl

theorem measurable_dper (G : Geometry) : Measurable (fun z : Pos => dper G z) := by
  unfold dper
  exact (Metric.continuous_infDist_pt _).measurable

theorem measurable_nearK (G : Geometry) (x : Pos) : Measurable (fun y => nearK G x y) := by
  unfold nearK
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt ((measurable_dper G).comp (measurable_const.sub measurable_id)) measurable_const
  · exact ((measurable_dper G).comp (measurable_const.sub measurable_id)).pow_const _

theorem measurable_ballE (t : ℝ) : Measurable (ballE t) := by
  unfold ballE
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_norm measurable_const
  · exact ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)

theorem ballE_lintegral_lt_top {t : ℝ} (ht : t < 3) : ∫⁻ z, ballE t z < ⊤ := by
  have hint : IntegrableOn (fun z : Pos => ‖z‖ ^ (-t)) (Metric.ball 0 (1 / 2)) volume := by
    apply integrableOn_ball_of_norm_le_rpow (α := t) (C := 1) (r := 1 / 2) (by rw [finrank_euclideanSpace_fin]; norm_num)
    · rw [finrank_euclideanSpace_fin]; exact_mod_cast ht
    · exact Filter.Eventually.of_forall fun z => by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hind : Integrable (fun z : Pos => (Metric.ball (0 : Pos) (1 / 2)).indicator (fun z => ‖z‖ ^ (-t)) z) volume :=
    hint.integrable_indicator measurableSet_ball
  have heq : ∀ z : Pos, ballE t z = ENNReal.ofReal ((Metric.ball (0 : Pos) (1 / 2)).indicator (fun z => ‖z‖ ^ (-t)) z) := by
    intro z
    unfold ballE
    by_cases hz : ‖z‖ < 1 / 2
    · rw [Set.indicator_of_mem (by simpa using hz), if_pos hz]
    · rw [Set.indicator_of_notMem (by simpa using hz), if_neg hz, ENNReal.ofReal_zero]
  simp_rw [heq]
  exact hind.lintegral_lt_top

theorem ballE_tile (t : ℝ) (x : Pos) :
    ∫⁻ y, ballE t (x - y) = ∫⁻ z, ballE t z := by
  have := (Measure.measurePreserving_sub_left volume x).lintegral_comp (measurable_ballE t)
  exact this


theorem holder_cell (f : Pos → ℝ≥0∞) (hf : Measurable f) (S T : Set Pos)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∫⁻ y in T, f y * S.indicator 1 y ≤
      (∫⁻ y in T, f y ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) * (volume (S ∩ T)) ^ (1 / 6 : ℝ) := by
  have hpq : (6 / 5 : ℝ).HolderConjugate 6 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hgm : Measurable (S.indicator (1 : Pos → ℝ≥0∞)) := measurable_const.indicator hS
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict T) hpq hf.aemeasurable
    hgm.aemeasurable
  have hg6 : ∫⁻ y in T, (S.indicator (1 : Pos → ℝ≥0∞) y) ^ (6 : ℝ) = volume (S ∩ T) := by
    have : ∀ y, (S.indicator (1 : Pos → ℝ≥0∞) y) ^ (6 : ℝ) = S.indicator 1 y := by
      intro y
      by_cases hy : y ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
    simp_rw [this]
    rw [lintegral_indicator_one hS, Measure.restrict_apply hS]
  rw [hg6] at h
  have e1 : (1 / (6 / 5 : ℝ)) = 5 / 6 := by norm_num
  rw [e1] at h
  simpa [Pi.mul_apply] using h

theorem nearK_pow_torus_le (x y : Pos) :
    ENNReal.ofReal (nearK Geometry.torus x y) ^ (6 / 5 : ℝ) ≤
      ∑' n : latticeSub, ballE ((6 / 5) * near_exp) (x - y - n) := by
  by_cases hd : dper Geometry.torus (x - y) < 1 / 2
  · obtain ⟨n0, hn0, hdist⟩ := (isClosed_periods Geometry.torus).exists_infDist_eq_dist
      ⟨0, (show (0 : Pos) ∈ Geometry.lattice from fun i => ⟨0, by simp⟩)⟩ (x - y)
    have hn0' : n0 ∈ latticeSub := hn0
    have hle := ENNReal.le_tsum (f := fun n : latticeSub => ballE ((6 / 5) * near_exp) (x - y - n))
      ⟨n0, hn0'⟩
    refine le_trans ?_ hle
    have hdn : ‖(x - y) - n0‖ = dper Geometry.torus (x - y) := by
      unfold dper
      rw [hdist, dist_eq_norm]
    have hxy : x - y - n0 = (x - y) - n0 := rfl
    have hlt : ‖x - y - n0‖ < 1 / 2 := by rw [hdn]; exact hd
    have hnn : 0 ≤ dper Geometry.torus (x - y) := Metric.infDist_nonneg
    have key : ENNReal.ofReal (dper Geometry.torus (x - y) ^ (-near_exp)) ^ (6 / 5 : ℝ) =
        ENNReal.ofReal (dper Geometry.torus (x - y) ^ (-((6 / 5) * near_exp))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) (by norm_num),
        ← Real.rpow_mul hnn]
      congr 2
      ring
    unfold nearK
    rw [if_pos hd, key]
    show _ ≤ ballE _ (x - y - n0)
    unfold ballE
    rw [if_pos hlt, hdn]
  · unfold nearK
    rw [if_neg hd, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le


theorem measurableSet_cell_torus : MeasurableSet (Geometry.cell Geometry.torus) := by
  rw [cell_torus_eq]
  have e : {z : Pos | ∀ i, z i ∈ Set.Ico (0:ℝ) 1} = ⋂ i, (fun z : Pos => z i) ⁻¹' Set.Ico 0 1 := by
    ext z; simp
  rw [e]
  exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) measurableSet_Ico

theorem nearK_pow_whole_le (x y : Pos) :
    ENNReal.ofReal (nearK Geometry.whole x y) ^ (6 / 5 : ℝ) ≤ ballE ((6 / 5) * near_exp) (x - y) := by
  unfold nearK ballE
  rw [dper_whole]
  by_cases hd : ‖x - y‖ < 1 / 2
  · rw [if_pos hd, if_pos hd]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
      ← Real.rpow_mul (norm_nonneg _)]
    apply le_of_eq
    congr 2
    ring
  · rw [if_neg hd, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le

theorem Ct_torus_le (x : Pos) :
    ∫⁻ y in Geometry.cell Geometry.torus, ENNReal.ofReal (nearK Geometry.torus x y) ^ (6 / 5 : ℝ) ≤
      ∫⁻ z, ballE ((6 / 5) * near_exp) z := by
  calc ∫⁻ y in Geometry.cell Geometry.torus, ENNReal.ofReal (nearK Geometry.torus x y) ^ (6 / 5 : ℝ)
      ≤ ∫⁻ y in Geometry.cell Geometry.torus,
          ∑' n : latticeSub, ballE ((6 / 5) * near_exp) (x - y - n) :=
        setLIntegral_mono' measurableSet_cell_torus fun y _ => nearK_pow_torus_le x y
    _ = ∑' n : latticeSub, ∫⁻ y in Geometry.cell Geometry.torus,
          ballE ((6 / 5) * near_exp) (x - y - n) := by
        apply lintegral_tsum
        intro n
        exact ((measurable_ballE _).comp (measurable_const.sub measurable_id |>.sub measurable_const)).aemeasurable
    _ = ∫⁻ y, ballE ((6 / 5) * near_exp) (x - y) := by
        rw [tile_lintegral (fun y => ballE ((6 / 5) * near_exp) (x - y))]
        congr 1
        ext n
        congr 1
        ext y
        simp only [sub_sub]
    _ = ∫⁻ z, ballE ((6 / 5) * near_exp) z := ballE_tile _ x


/-- The constant of the torus kernel bound. -/
noncomputable def KTconst : ℝ≥0∞ :=
  (∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) *
    (ENNReal.ofReal (Real.exp (2 / 255)) * ∑' n : latticeSub, ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))

theorem KTconst_lt_top : KTconst < ⊤ := by
  unfold KTconst
  apply ENNReal.mul_lt_top
  · apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    exact (ballE_lintegral_lt_top (t := (6 / 5) * near_exp) (by unfold near_exp; norm_num)).ne
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact lattice_exp_tsum_lt_top

theorem nearK_add_lattice (x y : Pos) {n : Pos} (hn : n ∈ latticeSub) :
    nearK Geometry.torus x (y + n) = nearK Geometry.torus x y := by
  unfold nearK
  have : x - (y + n) = (x - y) + -n := by abel
  rw [this, dper_torus_add_lattice (neg_mem hn) (x - y)]

theorem kernel_torus (x : Pos) (S : Set Pos) (hS : MeasurableSet S)
    (hper : ∀ n : Pos, n ∈ latticeSub → ∀ y : Pos, y + n ∈ S ↔ y ∈ S) :
    ∫⁻ y, ENNReal.ofReal (nearK Geometry.torus x y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
        S.indicator 1 y ≤
      KTconst * (volume (S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) := by
  set F : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (nearK Geometry.torus x y) *
    ENNReal.ofReal (Real.exp (-‖y‖ / 255)) * S.indicator 1 y with hF
  rw [tile_lintegral F]
  set V := (volume (S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) with hV
  set Ct := ∫⁻ z, ballE ((6 / 5) * near_exp) z with hCt
  have hHold : ∫⁻ y in Geometry.cell Geometry.torus, ENNReal.ofReal (nearK Geometry.torus x y) * S.indicator 1 y
      ≤ Ct ^ (5 / 6 : ℝ) * V := by
    have h1 := holder_cell (fun y => ENNReal.ofReal (nearK Geometry.torus x y))
      (ENNReal.measurable_ofReal.comp (measurable_nearK _ x)) S (Geometry.cell Geometry.torus)
      hS measurableSet_cell_torus
    have h2 : (∫⁻ y in Geometry.cell Geometry.torus,
        ENNReal.ofReal (nearK Geometry.torus x y) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤ Ct ^ (5 / 6 : ℝ) :=
      ENNReal.rpow_le_rpow (Ct_torus_le x) (by norm_num)
    exact le_trans h1 (by gcongr)
  have hterm : ∀ n : latticeSub, ∫⁻ y in Geometry.cell Geometry.torus, F (y + n) ≤
      (ENNReal.ofReal (Real.exp (2 / 255)) * ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) *
        ∫⁻ y in Geometry.cell Geometry.torus, ENNReal.ofReal (nearK Geometry.torus x y) * S.indicator 1 y := by
    intro n
    have hnmem : (n : Pos) ∈ latticeSub := n.2
    have hpt : ∀ y ∈ Geometry.cell Geometry.torus,
        F (y + n) ≤ (ENNReal.ofReal (Real.exp (2 / 255)) * ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) *
          (ENNReal.ofReal (nearK Geometry.torus x y) * S.indicator 1 y) := by
      intro y hy
      have hyn : ‖y + (n : Pos)‖ ≥ ‖(n : Pos)‖ - 2 := by
        have := norm_sub_le (y + (n : Pos)) y
        rw [add_sub_cancel_left] at this
        linarith [cell_norm_le y hy, norm_sub_le (y + (n : Pos)) y]
      have hw : ENNReal.ofReal (Real.exp (-‖y + (n : Pos)‖ / 255)) ≤
          ENNReal.ofReal (Real.exp (2 / 255)) * ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        linarith
      show ENNReal.ofReal (nearK Geometry.torus x (y + n)) *
          ENNReal.ofReal (Real.exp (-‖y + (n : Pos)‖ / 255)) * S.indicator 1 (y + n) ≤ _
      rw [nearK_add_lattice x y hnmem]
      have hind : S.indicator (1 : Pos → ℝ≥0∞) (y + n) = S.indicator 1 y := by
        by_cases h : y ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hper n hnmem y).2 h)]; rfl
        · rw [Set.indicator_of_notMem h,
            Set.indicator_of_notMem (fun hh => h ((hper n hnmem y).1 hh))]
      rw [hind]
      calc ENNReal.ofReal (nearK Geometry.torus x y) * ENNReal.ofReal (Real.exp (-‖y + (n : Pos)‖ / 255))
            * S.indicator 1 y
          ≤ ENNReal.ofReal (nearK Geometry.torus x y) *
              (ENNReal.ofReal (Real.exp (2 / 255)) * ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255)))
              * S.indicator 1 y := by gcongr
        _ = _ := by ring
    calc ∫⁻ y in Geometry.cell Geometry.torus, F (y + n)
        ≤ ∫⁻ y in Geometry.cell Geometry.torus,
            (ENNReal.ofReal (Real.exp (2 / 255)) * ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) *
              (ENNReal.ofReal (nearK Geometry.torus x y) * S.indicator 1 y) :=
          setLIntegral_mono' measurableSet_cell_torus hpt
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  calc ∑' n : latticeSub, ∫⁻ y in Geometry.cell Geometry.torus, F (y + n)
      ≤ ∑' n : latticeSub, (ENNReal.ofReal (Real.exp (2 / 255)) *
            ENNReal.ofReal (Real.exp (-‖(n : Pos)‖ / 255))) * (Ct ^ (5 / 6 : ℝ) * V) :=
        ENNReal.tsum_le_tsum fun n => le_trans (hterm n) (by gcongr)
    _ = KTconst * V := by
        unfold KTconst
        rw [← hCt, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        ring


theorem kernel_whole (x : Pos) (S : Set Pos) (hS : MeasurableSet S) :
    ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x y) * S.indicator 1 y ≤
      (∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) * (volume (S ∩ Geometry.cell Geometry.whole)) ^ (1 / 6 : ℝ) := by
  have hcell : Geometry.cell Geometry.whole = Set.univ := rfl
  have h1 := holder_cell (fun y => ENNReal.ofReal (nearK Geometry.whole x y))
    (ENNReal.measurable_ofReal.comp (measurable_nearK _ x)) S (Geometry.cell Geometry.whole)
    hS MeasurableSet.univ
  have h2 : (∫⁻ y in Geometry.cell Geometry.whole,
      ENNReal.ofReal (nearK Geometry.whole x y) ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) ≤
      (∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) := by
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    rw [hcell, Measure.restrict_univ]
    calc ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x y) ^ (6 / 5 : ℝ)
        ≤ ∫⁻ y, ballE ((6 / 5) * near_exp) (x - y) := lintegral_mono fun y => nearK_pow_whole_le x y
      _ = ∫⁻ z, ballE ((6 / 5) * near_exp) z := ballE_tile _ x
  have hint : ∫⁻ y in Geometry.cell Geometry.whole, ENNReal.ofReal (nearK Geometry.whole x y) * S.indicator 1 y
      = ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x y) * S.indicator 1 y := by
    rw [hcell, Measure.restrict_univ]
  rw [← hint]
  exact le_trans h1 (by gcongr)


/-! ## Volume of the matching set -/

theorem finrank_pos_eq : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin

theorem vol_ball_scale (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
  rw [Measure.addHaar_ball volume x hr, finrank_pos_eq]

theorem indicator_rd_le_tsum (x y : Pos) (r : ℝ) :
    (if rd Geometry.torus x y < r then (1 : ℝ≥0∞) else 0) ≤
      ∑' n : latticeSub, (Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞) (x - y - n) := by
  split_ifs with h
  · have hne : (Geometry.periods Geometry.torus).Nonempty := ⟨0, fun i => ⟨0, by simp⟩⟩
    have hd : Metric.infDist (x - y) Geometry.torus.periods < r := h
    obtain ⟨p, hp, hdist⟩ := (Metric.infDist_lt_iff hne).1 hd
    have hpL : p ∈ latticeSub := hp
    refine le_trans ?_ (ENNReal.le_tsum (⟨p, hpL⟩ : latticeSub))
    have hmem : x - y - p ∈ Metric.ball (0 : Pos) r := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [dist_eq_norm] at hdist
      exact hdist
    simp [Set.indicator_of_mem hmem]
  · exact bot_le

theorem vol_rd_cell_le_torus (x : Pos) (r : ℝ) (hr : 0 ≤ r) :
    volume ({y : Pos | rd Geometry.torus x y < r} ∩ Geometry.cell Geometry.torus) ≤
      ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
  set A := {y : Pos | rd Geometry.torus x y < r} with hA
  have hAm : MeasurableSet A := by
    have hc : Continuous (fun y : Pos => rd Geometry.torus x y) := by
      unfold rd
      exact Metric.continuous_infDist_pt _ |>.comp (continuous_const.sub continuous_id)
    exact measurableSet_lt hc.measurable measurable_const
  have hB : Measurable ((Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  have hcell := measurableSet_cell_torus
  have hcellpos : volume (A ∩ Geometry.cell Geometry.torus) =
      ∫⁻ y in Geometry.cell Geometry.torus, A.indicator (1 : Pos → ℝ≥0∞) y := by
    rw [lintegral_indicator_one hAm, Measure.restrict_apply hAm, Set.inter_comm]
  rw [hcellpos]
  calc ∫⁻ y in Geometry.cell Geometry.torus, A.indicator (1 : Pos → ℝ≥0∞) y
      ≤ ∫⁻ y in Geometry.cell Geometry.torus,
          ∑' n : latticeSub, (Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞) (x - y - n) := by
        apply lintegral_mono
        intro y
        refine le_trans ?_ (le_trans (indicator_rd_le_tsum x y r) le_rfl)
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy]
          have : rd Geometry.torus x y < r := hy
          rw [if_pos this]
          exact le_rfl
        · rw [Set.indicator_of_notMem hy]; exact bot_le
    _ = ∑' n : latticeSub, ∫⁻ y in Geometry.cell Geometry.torus,
          (Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞) (x - y - n) := by
        apply lintegral_tsum
        intro n
        exact (hB.comp (by fun_prop)).aemeasurable
    _ = ∫⁻ y, (Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞) (x - y) := by
        rw [tile_lintegral (fun y => (Metric.ball (0 : Pos) r).indicator (1 : Pos → ℝ≥0∞) (x - y))]
        congr 1; ext n; congr 1; ext y
        simp only [sub_sub]
    _ = volume (Metric.ball (0 : Pos) r) := by
        have h1 := (Measure.measurePreserving_sub_left volume x).lintegral_comp hB
        rw [h1, lintegral_indicator_one measurableSet_ball]
    _ = ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
        rw [Measure.addHaar_ball volume (0 : Pos) hr, finrank_pos_eq]


theorem rd_whole_eq (x y : Pos) : rd Geometry.whole x y = dist y x := by
  have h : rd Geometry.whole x y = ‖x - y‖ := dper_whole (x - y)
  rw [h, dist_comm, dist_eq_norm]

theorem vol_rd_cell_le_whole (x : Pos) (r : ℝ) (hr : 0 ≤ r) :
    volume ({y : Pos | rd Geometry.whole x y < r} ∩ Geometry.cell Geometry.whole) ≤
      ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
  have hset : {y : Pos | rd Geometry.whole x y < r} = Metric.ball x r := by
    ext y
    simp only [Set.mem_setOf_eq, Metric.mem_ball, rd_whole_eq]
  have hcell : Geometry.cell Geometry.whole = Set.univ := rfl
  rw [hset, hcell, Set.inter_univ, vol_ball_scale x hr]

theorem vol_matching_le (G : Geometry) {k : ℕ} (x : Fin k → Pos) (r : ℝ) (hr : 0 ≤ r) :
    volume ({y : Pos | ∃ h : Fin k, rd G (x h) y < r} ∩ Geometry.cell G) ≤
      (k : ℝ≥0∞) * (ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1)) := by
  have hU : {y : Pos | ∃ h : Fin k, rd G (x h) y < r} ∩ Geometry.cell G =
      ⋃ h : Fin k, ({y : Pos | rd G (x h) y < r} ∩ Geometry.cell G) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨h, hh⟩, hc⟩; exact ⟨h, hh, hc⟩
    · rintro ⟨h, hh, hc⟩; exact ⟨⟨h, hh⟩, hc⟩
  rw [hU]
  refine le_trans (measure_iUnion_fintype_le _ _) ?_
  have hb : ∀ h : Fin k, volume ({y : Pos | rd G (x h) y < r} ∩ Geometry.cell G) ≤
      ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1) := by
    intro h
    cases G with
    | whole => exact vol_rd_cell_le_whole (x h) r hr
    | torus => exact vol_rd_cell_le_torus (x h) r hr
  calc ∑ h : Fin k, volume ({y : Pos | rd G (x h) y < r} ∩ Geometry.cell G)
      ≤ ∑ _h : Fin k, (ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1)) :=
        Finset.sum_le_sum fun h _ => hb h
    _ = (k : ℝ≥0∞) * (ENNReal.ofReal (r ^ 3) * volume (Metric.ball (0 : Pos) 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


/-! ## Periodicity of the matching set, the volume bound and the flux kernel integral -/

theorem rd_add_lattice (x y : Pos) {n : Pos} (hn : n ∈ latticeSub) :
    rd Geometry.torus x (y + n) = rd Geometry.torus x y := by
  have hn' : -n ∈ latticeSub := neg_mem hn
  have e : x - (y + n) = (x - y) + (-n) := by abel
  show dper Geometry.torus (x - (y + n)) = dper Geometry.torus (x - y)
  rw [e, dper_torus_add_lattice hn']

theorem Uset_add_lattice {k : ℕ} (xs : Fin k → Pos) (r : ℝ) {n : Pos} (hn : n ∈ latticeSub) (y : Pos) :
    (y + n ∈ {y : Pos | ∃ h : Fin k, rd Geometry.torus (xs h) y < r}) ↔
      (y ∈ {y : Pos | ∃ h : Fin k, rd Geometry.torus (xs h) y < r}) := by
  simp only [Set.mem_setOf_eq, rd_add_lattice _ _ hn]

theorem aux_N_bound (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 255 : ℝ) * (((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ) ≤ 1 := by
  have hx : (0 : ℝ) < N := by exact_mod_cast hN
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  apply Real.rpow_le_one_of_one_le_of_nonpos hx1
  norm_num

theorem vol_U_le (G : Geometry) {k : ℕ} (xs : Fin k → Pos) (N : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) :
    volume ({y : Pos | ∃ h : Fin k, rd G (xs h) y < 1 / (N : ℝ)} ∩ Geometry.cell G) ≤
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * volume (Metric.ball (0 : Pos) 1) := by
  have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  refine le_trans (vol_matching_le G xs _ hN0) ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (k : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hk
  have hc : (N : ℝ≥0∞) * ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  calc (k : ℝ≥0∞) * (ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) * volume (Metric.ball (0 : Pos) 1))
      ≤ (N : ℝ≥0∞) * (ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) * volume (Metric.ball (0 : Pos) 1)) := by
        gcongr
    _ = (N : ℝ≥0∞) * ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) * volume (Metric.ball (0 : Pos) 1) := by ring
    _ = _ := by rw [hc]


/-- The matching set `{y : ∃ h, rd(x_h, y) < r}`. -/
def Uset (G : Geometry) {k : ℕ} (xs : Fin k → Pos) (r : ℝ) : Set Pos :=
  {y : Pos | ∃ h : Fin k, rd G (xs h) y < r}

theorem measurableSet_Uset (G : Geometry) {k : ℕ} (xs : Fin k → Pos) (r : ℝ) :
    MeasurableSet (Uset G xs r) := by
  have hm : ∀ x : Pos, Measurable (fun y : Pos => rd G x y) := fun x => by
    unfold rd
    exact (Metric.continuous_infDist_pt _).measurable.comp (measurable_const.sub measurable_id)
  have e : Uset G xs r = ⋃ h : Fin k, {y : Pos | rd G (xs h) y < r} := by
    ext y; simp [Uset]
  rw [e]
  exact MeasurableSet.iUnion fun h => measurableSet_lt (hm _) measurable_const

theorem measurable_expW : Measurable (fun y : Pos => ENNReal.ofReal (Real.exp (-‖y‖ / 255))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_norm.neg).div_const _))

open Classical in
theorem kernel_F_torus (x0 : Pos) {k : ℕ} (xs : Fin k → Pos) (N : ℕ) (hN : 1 ≤ N) (hk : k ≤ N)
    (S : Set Pos) (hS : MeasurableSet S)
    (hSper : ∀ n : Pos, n ∈ latticeSub → ∀ y : Pos, y + n ∈ S ↔ y ∈ S) :
    ∫⁻ y, ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
      S.indicator (fun y => ENNReal.ofReal (if y ∈ Uset Geometry.torus xs (1 / (N : ℝ))
        then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y ≤
      KTconst * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) +
        KTconst * (volume (Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) := by
  set U := Uset Geometry.torus xs (1 / (N : ℝ)) with hU
  set V := volume (Metric.ball (0 : Pos) 1) with hV
  set Nf : ℝ := (N : ℝ) ^ (1 / 255 : ℝ) with hNf
  have hUm : MeasurableSet U := measurableSet_Uset _ _ _
  have hUper : ∀ n : Pos, n ∈ latticeSub → ∀ y : Pos, y + n ∈ U ↔ y ∈ U := fun n hn y =>
    Uset_add_lattice xs _ hn y
  have hnear : Measurable (fun y : Pos => ENNReal.ofReal (nearK Geometry.torus x0 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_nearK _ _)
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
        S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y ≤
      ENNReal.ofReal Nf * ((U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
          (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))) +
        (S.indicator (1 : Pos → ℝ≥0∞) y *
          (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))) := by
    intro y
    set f := ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) with hf
    by_cases hyS : y ∈ S
    · by_cases hyU : y ∈ U
      · have h1 : (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem (Set.mem_inter hyU hyS) _
        have h2 : S.indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem hyS _
        have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y
            = ENNReal.ofReal Nf := by
          rw [Set.indicator_of_mem hyS, if_pos hyU]
        rw [h1, h2, h3, one_mul]
        exact (le_of_eq (mul_comm _ _)).trans le_self_add
      · have h1 : (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y = 0 :=
          Set.indicator_of_notMem (show y ∉ U ∩ S from fun h => hyU h.1) _
        have h2 : S.indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem hyS _
        have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y = 1 := by
          rw [Set.indicator_of_mem hyS, if_neg hyU, ENNReal.ofReal_one]
        rw [h1, h2, h3]
        simp
    · have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y = 0 :=
        Set.indicator_of_notMem hyS _
      rw [h3, mul_zero]
      exact bot_le
  have hf : Measurable (fun y : Pos => ENNReal.ofReal (nearK Geometry.torus x0 y) *
      ENNReal.ofReal (Real.exp (-‖y‖ / 255))) := hnear.mul measurable_expW
  have hm1 : Measurable (fun y : Pos => (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))) :=
    (measurable_const.indicator (hUm.inter hS)).mul hf
  have hm2 : Measurable (fun y : Pos => S.indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))) :=
    (measurable_const.indicator hS).mul hf
  -- the two kernel integrals
  have h2 : ∫⁻ y, S.indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))
      ≤ KTconst * (volume (Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) := by
    calc _ = ∫⁻ y, ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
          S.indicator (1 : Pos → ℝ≥0∞) y := lintegral_congr fun y => by ring
      _ ≤ KTconst * (volume (S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) :=
          kernel_torus x0 S hS hSper
      _ ≤ KTconst * (volume (Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (measure_mono Set.inter_subset_right) (by norm_num))
  have h1 : ∫⁻ y, (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))
      ≤ KTconst * (volume (U ∩ S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) := by
    calc _ = ∫⁻ y, ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
          (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y := lintegral_congr fun y => by ring
      _ ≤ _ := kernel_torus x0 (U ∩ S) (hUm.inter hS) (fun n hn y => by
          simp only [Set.mem_inter_iff, hUper n hn y, hSper n hn y])
  have hvU : volume (U ∩ S ∩ Geometry.cell Geometry.torus) ≤
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * V :=
    le_trans (measure_mono (show U ∩ S ∩ Geometry.cell Geometry.torus ⊆ U ∩ Geometry.cell Geometry.torus from fun y hy => ⟨hy.1.1, hy.2⟩)) (vol_U_le Geometry.torus xs N hN hk)
  have hq6 : (volume (U ∩ S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) * V ^ (1 / 6 : ℝ) := by
    calc _ ≤ (ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * V) ^ (1 / 6 : ℝ) := ENNReal.rpow_le_rpow hvU (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have hNq : ENNReal.ofReal Nf * ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.2 (aux_N_bound N hN)
  have h1b : ENNReal.ofReal Nf * (KTconst * (volume (U ∩ S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ))
      ≤ KTconst * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) := by
    calc _ ≤ ENNReal.ofReal Nf * (KTconst * (ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) * V ^ (1 / 6 : ℝ))) := by
          gcongr
      _ = KTconst * V ^ (1 / 6 : ℝ) * (ENNReal.ofReal Nf * ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ))) := by
          ring
      _ ≤ KTconst * V ^ (1 / 6 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  have hm3 : Measurable (fun y : Pos => ENNReal.ofReal Nf * ((U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255))))) :=
    measurable_const.mul hm1
  have hsplit : ∫⁻ y, ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)) *
      S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y ≤
      (∫⁻ y, ENNReal.ofReal Nf * ((U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
          (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255))))) +
        ∫⁻ y, S.indicator (1 : Pos → ℝ≥0∞) y *
          (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255))) := by
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    rw [lintegral_add_left hm3]
  have hcm : ∫⁻ y, ENNReal.ofReal Nf * ((U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))) =
      ENNReal.ofReal Nf * ∫⁻ y, (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255))) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hcm] at hsplit
  have h1c : ENNReal.ofReal Nf * ∫⁻ y, (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y *
      (ENNReal.ofReal (nearK Geometry.torus x0 y) * ENNReal.ofReal (Real.exp (-‖y‖ / 255)))
      ≤ KTconst * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) := by
    calc _ ≤ ENNReal.ofReal Nf * (KTconst * (volume (U ∩ S ∩ Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ)) := by
          gcongr
      _ ≤ _ := h1b
  exact hsplit.trans (add_le_add h1c h2)


/-- The weight `ω(y)^{-1/255}` on the cell: `1` on `ℝ³`, `e^{-|y|/255}` on the torus. -/
noncomputable def Wt (G : Geometry) (y : Pos) : ℝ≥0∞ :=
  if G = .whole then 1 else ENNReal.ofReal (Real.exp (-‖y‖ / 255))

theorem Wt_whole (y : Pos) : Wt Geometry.whole y = 1 := by simp [Wt]

theorem Wt_torus (y : Pos) : Wt Geometry.torus y = ENNReal.ofReal (Real.exp (-‖y‖ / 255)) := by
  simp [Wt]

theorem nearK_le_ballE_whole (x0 y : Pos) :
    ENNReal.ofReal (nearK Geometry.whole x0 y) ≤ ballE near_exp (x0 - y) := by
  unfold nearK ballE
  rw [dper_whole]
  by_cases h : ‖x0 - y‖ < 1 / 2
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, ENNReal.ofReal_zero]


open Classical in
theorem kernel_F_whole (x0 : Pos) {k : ℕ} (xs : Fin k → Pos) (N : ℕ) (hN : 1 ≤ N) (hk : k ≤ N)
    (S : Set Pos) (hS : MeasurableSet S) :
    ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) * S.indicator (fun y => ENNReal.ofReal (if y ∈ Uset Geometry.whole xs (1 / (N : ℝ))
        then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y ≤
      (∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) +
        ∫⁻ z, ballE near_exp z := by
  set U := Uset Geometry.whole xs (1 / (N : ℝ)) with hU
  set V := volume (Metric.ball (0 : Pos) 1) with hV
  set Nf : ℝ := (N : ℝ) ^ (1 / 255 : ℝ) with hNf
  set Cw : ℝ≥0∞ := (∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) with hCw
  have hUm : MeasurableSet U := measurableSet_Uset _ _ _
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (nearK Geometry.whole x0 y) *
        S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y ≤
      ENNReal.ofReal Nf * (ENNReal.ofReal (nearK Geometry.whole x0 y) *
          (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y) +
        ENNReal.ofReal (nearK Geometry.whole x0 y) * S.indicator (1 : Pos → ℝ≥0∞) y := by
    intro y
    by_cases hyS : y ∈ S
    · by_cases hyU : y ∈ U
      · have h1 : (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem (Set.mem_inter hyU hyS) _
        have h2 : S.indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem hyS _
        have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y
            = ENNReal.ofReal Nf := by
          rw [Set.indicator_of_mem hyS, if_pos hyU]
        rw [h1, h2, h3, mul_one]
        exact (le_of_eq (mul_comm _ _)).trans le_self_add
      · have h1 : (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y = 0 :=
          Set.indicator_of_notMem (show y ∉ U ∩ S from fun h => hyU h.1) _
        have h2 : S.indicator (1 : Pos → ℝ≥0∞) y = 1 := Set.indicator_of_mem hyS _
        have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y = 1 := by
          rw [Set.indicator_of_mem hyS, if_neg hyU, ENNReal.ofReal_one]
        rw [h1, h2, h3]
        simp
    · have h3 : S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y = 0 :=
        Set.indicator_of_notMem hyS _
      rw [h3, mul_zero]
      exact bot_le
  have hnear : Measurable (fun y : Pos => ENNReal.ofReal (nearK Geometry.whole x0 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_nearK _ _)
  have hm1 : Measurable (fun y : Pos => ENNReal.ofReal (nearK Geometry.whole x0 y) *
      (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y) :=
    hnear.mul (measurable_const.indicator (hUm.inter hS))
  have hm2 : Measurable (fun y : Pos => ENNReal.ofReal (nearK Geometry.whole x0 y) *
      S.indicator (1 : Pos → ℝ≥0∞) y) :=
    hnear.mul (measurable_const.indicator hS)
  have h1 : ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) * (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y
      ≤ Cw * (volume (U ∩ S ∩ Geometry.cell Geometry.whole)) ^ (1 / 6 : ℝ) :=
    kernel_whole x0 (U ∩ S) (hUm.inter hS)
  have hvU : volume (U ∩ S ∩ Geometry.cell Geometry.whole) ≤
      ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * V :=
    le_trans (measure_mono (show U ∩ S ∩ Geometry.cell Geometry.whole ⊆ U ∩ Geometry.cell Geometry.whole from
      fun y hy => ⟨hy.1.1, hy.2⟩)) (vol_U_le Geometry.whole xs N hN hk)
  have hq6 : (volume (U ∩ S ∩ Geometry.cell Geometry.whole)) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) * V ^ (1 / 6 : ℝ) := by
    calc _ ≤ (ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) * V) ^ (1 / 6 : ℝ) := ENNReal.rpow_le_rpow hvU (by norm_num)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have hNq : ENNReal.ofReal Nf * ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.2 (aux_N_bound N hN)
  have h1b : ENNReal.ofReal Nf * (Cw * (volume (U ∩ S ∩ Geometry.cell Geometry.whole)) ^ (1 / 6 : ℝ))
      ≤ Cw * V ^ (1 / 6 : ℝ) := by
    calc _ ≤ ENNReal.ofReal Nf * (Cw * (ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ)) * V ^ (1 / 6 : ℝ))) := by
          gcongr
      _ = Cw * V ^ (1 / 6 : ℝ) * (ENNReal.ofReal Nf * ENNReal.ofReal ((((N : ℝ) ^ 2)⁻¹) ^ (1 / 6 : ℝ))) := by
          ring
      _ ≤ Cw * V ^ (1 / 6 : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  have h2 : ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) * S.indicator (1 : Pos → ℝ≥0∞) y
      ≤ ∫⁻ z, ballE near_exp z := by
    rw [← ballE_tile near_exp x0]
    refine lintegral_mono fun y => ?_
    by_cases hyS : y ∈ S
    · rw [Set.indicator_of_mem hyS, Pi.one_apply, mul_one]
      exact nearK_le_ballE_whole x0 y
    · rw [Set.indicator_of_notMem hyS, mul_zero]
      exact bot_le
  have hcm : ∫⁻ y, ENNReal.ofReal Nf * (ENNReal.ofReal (nearK Geometry.whole x0 y) *
      (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y) =
      ENNReal.ofReal Nf * ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) *
        (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hsplit : ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) *
      S.indicator (fun y => ENNReal.ofReal (if y ∈ U then Nf else 1)) y ≤
      (∫⁻ y, ENNReal.ofReal Nf * (ENNReal.ofReal (nearK Geometry.whole x0 y) *
          (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y)) +
        ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) * S.indicator (1 : Pos → ℝ≥0∞) y := by
    have hm3 : Measurable (fun y : Pos => ENNReal.ofReal Nf * (ENNReal.ofReal (nearK Geometry.whole x0 y) *
        (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y)) := measurable_const.mul hm1
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    rw [lintegral_add_left hm3]
  rw [hcm] at hsplit
  have h1c : ENNReal.ofReal Nf * ∫⁻ y, ENNReal.ofReal (nearK Geometry.whole x0 y) *
        (U ∩ S).indicator (1 : Pos → ℝ≥0∞) y ≤ Cw * V ^ (1 / 6 : ℝ) := by
    calc _ ≤ ENNReal.ofReal Nf * (Cw * (volume (U ∩ S ∩ Geometry.cell Geometry.whole)) ^ (1 / 6 : ℝ)) := by
          gcongr
      _ ≤ _ := h1b
  exact hsplit.trans (add_le_add h1c h2)


open Classical in
/-- Uniform bound for the weighted near-kernel integral over the matching set. -/
theorem kernel_F (G : Geometry) : ∃ CF : ℝ≥0∞, CF < ⊤ ∧
    ∀ (x0 : Pos) (N : ℕ) (hN : 1 ≤ N) {k : ℕ} (xs : Fin k → Pos) (hk : k ≤ N) (S : Set Pos)
      (hS : MeasurableSet S)
      (hSper : G = .torus → ∀ n : Pos, n ∈ latticeSub → ∀ y : Pos, y + n ∈ S ↔ y ∈ S),
      ∫⁻ y, ENNReal.ofReal (nearK G x0 y) * Wt G y * S.indicator (fun y => ENNReal.ofReal
        (if y ∈ Uset G xs (1 / (N : ℝ)) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y ≤ CF := by
  cases G with
  | whole =>
    have hne : near_exp < 3 := by unfold near_exp; norm_num
    have hne2 : (6 / 5) * near_exp < 3 := by unfold near_exp; norm_num
    refine ⟨(∫⁻ z, ballE ((6 / 5) * near_exp) z) ^ (5 / 6 : ℝ) * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) +
        ∫⁻ z, ballE near_exp z, ?_, ?_⟩
    · refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ?_ ?_, ballE_lintegral_lt_top hne⟩
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ballE_lintegral_lt_top hne2).ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ball_lt_top).ne
    · intro x0 N hN k xs hk S hS _
      simp only [Wt_whole, mul_one]
      exact kernel_F_whole x0 xs N hN hk S hS
  | torus =>
    refine ⟨KTconst * (volume (Metric.ball (0 : Pos) 1)) ^ (1 / 6 : ℝ) +
        KTconst * (volume (Geometry.cell Geometry.torus)) ^ (1 / 6 : ℝ), ?_, ?_⟩
    · refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top KTconst_lt_top ?_, ENNReal.mul_lt_top KTconst_lt_top ?_⟩
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ball_lt_top).ne
      · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (cell_measure_lt_top).ne
    · intro x0 N hN k xs hk S hS hSper
      simp only [Wt_torus]
      exact kernel_F_torus x0 xs N hN hk S hS (hSper rfl)


/-! ## Admissible set and weight ratio -/

/-- Admissible added points over the labels `z` (the three conditions of the flux hypothesis). -/
def admSet (I : Interaction) (A : ℝ) (N : ℕ) {k : ℕ} (z : Fin k → Phase) : Set Pos :=
  {y : Pos | (∀ h, rStarE N I.ε < rd I.geom (z h).1 y) ∧
    ∑ h, Qf N (rd I.geom (z h).1 y) < A * N ∧
    ∀ h h', rd I.geom (z h).1 y ≤ Rr N → rd I.geom (z h').1 y ≤ Rr N → h = h'}

theorem measurable_Qf (N : ℕ) : Measurable (fun r : ℝ => Qf N r) := by
  unfold Qf
  exact (measurable_id.max measurable_const).pow_const _

theorem measurable_rd (G : Geometry) (x : Pos) : Measurable (fun y : Pos => rd G x y) := by
  unfold rd
  exact (Metric.continuous_infDist_pt _).measurable.comp (measurable_const.sub measurable_id)

theorem measurableSet_admSet (I : Interaction) (A : ℝ) (N : ℕ) {k : ℕ} (z : Fin k → Phase) :
    MeasurableSet (admSet I A N z) := by
  have h1 : MeasurableSet {y : Pos | ∀ h, rStarE N I.ε < rd I.geom (z h).1 y} := by
    have e : {y : Pos | ∀ h, rStarE N I.ε < rd I.geom (z h).1 y} =
        ⋂ h : Fin k, {y : Pos | rStarE N I.ε < rd I.geom (z h).1 y} := by
      ext y; simp
    rw [e]
    exact MeasurableSet.iInter fun h => measurableSet_lt measurable_const (measurable_rd _ _)
  have h2 : MeasurableSet {y : Pos | ∑ h, Qf N (rd I.geom (z h).1 y) < A * N} :=
    measurableSet_lt (Finset.measurable_sum _ fun h _ => (measurable_Qf N).comp (measurable_rd _ _))
      measurable_const
  have h3 : MeasurableSet {y : Pos | ∀ h h', rd I.geom (z h).1 y ≤ Rr N → rd I.geom (z h').1 y ≤ Rr N → h = h'} := by
    have e : {y : Pos | ∀ h h', rd I.geom (z h).1 y ≤ Rr N → rd I.geom (z h').1 y ≤ Rr N → h = h'} =
        ⋂ h : Fin k, ⋂ h' : Fin k, {y : Pos | rd I.geom (z h).1 y ≤ Rr N → rd I.geom (z h').1 y ≤ Rr N → h = h'} := by
      ext y; simp
    rw [e]
    refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun h' => ?_
    by_cases hh : h = h'
    · subst hh
      simp
    · have e2 : {y : Pos | rd I.geom (z h).1 y ≤ Rr N → rd I.geom (z h').1 y ≤ Rr N → h = h'} =
          {y : Pos | rd I.geom (z h).1 y ≤ Rr N}ᶜ ∪ {y : Pos | rd I.geom (z h').1 y ≤ Rr N}ᶜ := by
        ext y
        by_cases hA : rd I.geom (z h).1 y ≤ Rr N <;> by_cases hB : rd I.geom (z h').1 y ≤ Rr N <;>
          simp only [hA, hB, hh, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, not_true_eq_false,
            imp_false, imp_true_iff, not_false_eq_true, true_implies, false_implies, implies_true, or_true, true_or,
            not_le, false_or, or_false, forall_const, not_forall]
        all_goals first | exact not_le.2 ‹_› | exact absurd ‹_› (by assumption) | simp_all
      rw [e2]
      exact ((measurableSet_le (measurable_rd _ _) measurable_const).compl).union
        ((measurableSet_le (measurable_rd _ _) measurable_const).compl)
  exact h1.inter (h2.inter h3)


/-! ## Lower bounds for the attractive potential and the energy increment -/

theorem g_lower_attr (I : Interaction) (hε : I.ε = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 0 < Metric.infDist x I.geom.periods →
      -(I.c / Metric.infDist x I.geom.periods) - C ≤ I.g x := by
  by_cases hG : I.geom = .whole
  · refine ⟨0, le_rfl, fun x hx => ?_⟩
    have hp : I.geom.periods = {0} := by rw [hG]; rfl
    rw [hp, Metric.infDist_singleton, dist_zero_right] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [hp, Metric.infDist_singleton, dist_zero_right, I.g_whole hG x hx0, hε]
    linarith [show -1 * I.c / ‖x‖ = -(I.c / ‖x‖) by ring]
  · have hT : I.geom = .torus := by
      cases h : I.geom
      · exact absurd h hG
      · rfl
    exact g_lower_torus I hT

theorem omegaFac_snoc_whole {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1) (z : Fin k → Phase) (yu : Phase) :
    omegaFac Geometry.whole hk' (Fin.snoc (α := fun _ => Phase) z yu) = omegaFac Geometry.whole hk z := by
  unfold omegaFac
  rw [if_pos rfl, if_pos rfl]
  congr 1
  have e : (⟨0, hk'⟩ : Fin (k + 1)) = Fin.castSucc (⟨0, hk⟩ : Fin k) := Fin.ext rfl
  rw [e, Fin.snoc_castSucc]

theorem omegaFac_snoc_torus {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1) (z : Fin k → Phase) (yu : Phase) :
    omegaFac Geometry.torus hk' (Fin.snoc (α := fun _ => Phase) z yu) =
      omegaFac Geometry.torus hk z * omegaW yu.1 := by
  unfold omegaFac
  rw [if_neg (by simp), if_neg (by simp), Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The energy increment lower bound, uniform over admissible added points. -/
theorem Hk_lower_adm (I : Interaction) (A : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (hN : 2 ≤ N) {k : ℕ}
    (hkN : k < N) (z : Fin k → Phase) (yu : Phase), yu.1 ∈ admSet I A N z →
      ‖yu.2‖ ^ 2 - B - 2 * I.c * (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then Lg N else 0)
        ≤ Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z := by
  have hc := I.c_pos
  rcases I.ε_eq with hε | hε
  · obtain ⟨C, hC0, hC⟩ := g_lower_rep I hε
    refine ⟨2 * C, by positivity, fun N hN k hkN z yu hadm => ?_⟩
    haveI : NeZero N := ⟨by omega⟩
    have hpos : ∀ h, rStarE N I.ε < rd I.geom (z h).1 yu.1 := hadm.1
    have h1 := Hk_diff_lower_pos I hε N (by omega) C hC0 hC hkN z yu hpos
    have hX : 0 ≤ (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then Lg N else 0) := by
      split_ifs
      · unfold Lg
        exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      · exact le_rfl
    nlinarith [mul_nonneg hc.le hX]
  · obtain ⟨C, hC0, hC⟩ := g_lower_attr I hε
    refine ⟨|2 * I.c * (A + 2)| + 2 * C, by positivity, fun N hN k hkN z yu hadm => ?_⟩
    haveI : NeZero N := ⟨by omega⟩
    have h1 := Hk_diff_lower_neg I hε N hN A C hC0 hC hkN z yu hadm.1 hadm.2.1 hadm.2.2
    have habs : 2 * I.c * (A + 2) ≤ |2 * I.c * (A + 2)| := le_abs_self _
    linarith


/-! ## Pointwise weight ratio -/

/-- Real-valued spatial factor of the ratio `w_k / w_{k+1}` after taking the `1/255` power. -/
noncomputable def Wr (G : Geometry) (y : Pos) : ℝ :=
  if G = .whole then 1 else Real.exp (-‖y‖ / 255)

theorem omegaFac_pos (G : Geometry) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) :
    0 < omegaFac G hk z := by
  unfold omegaFac omegaW
  split_ifs
  · exact Real.exp_pos _
  · exact Finset.prod_pos fun i _ => Real.exp_pos _

theorem wk_ratio_eq (I : Interaction) (N : ℕ) (l0 κ t : ℝ) {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1)
    (z : Fin k → Phase) (yu : Phase) :
    wk I N hk l0 κ t z / wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu) =
      (omegaFac I.geom hk z / omegaFac I.geom hk' (Fin.snoc (α := fun _ => Phase) z yu)) *
        Real.exp (-(lam l0 κ t * (Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z))) := by
  unfold wk
  have ha := omegaFac_pos I.geom hk z
  have hb := omegaFac_pos I.geom hk' (Fin.snoc (α := fun _ => Phase) z yu)
  rw [show -(lam l0 κ t * (Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z)) =
      lam l0 κ t * Hk I N z - lam l0 κ t * Hk I N (Fin.snoc (α := fun _ => Phase) z yu) by ring,
    Real.exp_sub]
  have hb' := hb.ne'
  have ha' := ha.ne'
  field_simp

theorem Wr_whole (y : Pos) : Wr Geometry.whole y = 1 := by simp [Wr]

theorem Wr_torus (y : Pos) : Wr Geometry.torus y = Real.exp (-‖y‖ / 255) := by simp [Wr]

theorem omega_ratio_rpow_le (I : Interaction) {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1)
    (z : Fin k → Phase) (yu : Phase) :
    (omegaFac I.geom hk z / omegaFac I.geom hk' (Fin.snoc (α := fun _ => Phase) z yu)) ^ (1 / 255 : ℝ) ≤
      Wr I.geom yu.1 := by
  by_cases hG : I.geom = .whole
  · rw [hG, omegaFac_snoc_whole hk hk', div_self (omegaFac_pos _ hk z).ne', Real.one_rpow, Wr_whole]
  · have hT : I.geom = .torus := by
      cases h : I.geom
      · exact absurd h hG
      · rfl
    rw [hT, omegaFac_snoc_torus hk hk', Wr_torus]
    have ha := omegaFac_pos Geometry.torus hk z
    have hom : omegaW yu.1 = Real.exp (Real.sqrt (1 + ‖yu.1‖ ^ 2)) := rfl
    have hsq : ‖yu.1‖ ≤ Real.sqrt (1 + ‖yu.1‖ ^ 2) :=
      ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith))
    have hfrac : omegaFac Geometry.torus hk z / (omegaFac Geometry.torus hk z * omegaW yu.1) =
        Real.exp (-Real.sqrt (1 + ‖yu.1‖ ^ 2)) := by
      rw [hom, Real.exp_neg]
      field_simp
    rw [hfrac, ← Real.exp_mul]
    apply Real.exp_le_exp.2
    nlinarith [hsq]

theorem wk_ratio_rpow (I : Interaction) (N : ℕ) (hN : 2 ≤ N) (l0 κ t B : ℝ) (hl0 : 0 < l0)
    (hc2 : 2 * I.c * l0 ≤ 1) (hB0 : 0 ≤ B) (hlo : l0 / 2 ≤ lam l0 κ t) (hhi : lam l0 κ t ≤ l0)
    {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1) (z : Fin k → Phase) (yu : Phase)
    (hΔ : ‖yu.2‖ ^ 2 - B - 2 * I.c * (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then Lg N else 0)
      ≤ Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z) :
    (wk I N hk l0 κ t z / wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu)) ^ (1 / 255 : ℝ) ≤
      Wr I.geom yu.1 * (Real.exp (l0 * B / 255) * Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2) *
        (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) := by
  have hc := I.c_pos
  have hlam0 : 0 ≤ lam l0 κ t := le_trans (by positivity) hlo
  have hX0 : 0 ≤ (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then Lg N else 0) := by
    split_ifs
    · unfold Lg
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    · exact le_rfl
  set X := (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then Lg N else 0) with hXdef
  set lm := lam l0 κ t with hlm
  set Hd := Hk I N (Fin.snoc (α := fun _ => Phase) z yu) - Hk I N z with hHd
  have hΔ2 := mul_le_mul_of_nonneg_left hΔ hlam0
  have f1 : lm * B ≤ l0 * B := mul_le_mul_of_nonneg_right hhi hB0
  have f2 : l0 / 2 * ‖yu.2‖ ^ 2 ≤ lm * ‖yu.2‖ ^ 2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
  have h2cl : 2 * I.c * lm ≤ 1 := by nlinarith
  have f3 : 2 * I.c * lm * X ≤ X := mul_le_of_le_one_left hX0 h2cl
  have hexp : Real.exp (-(lm * Hd) * (1 / 255)) ≤
      Real.exp (l0 * B / 255) * Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2) * Real.exp (X / 255) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hΔ2, f1, f2, f3]
  rw [wk_ratio_eq, Real.mul_rpow (by have := omegaFac_pos I.geom hk z; have := omegaFac_pos I.geom hk' (Fin.snoc (α := fun _ => Phase) z yu); positivity) (Real.exp_pos _).le]
  rw [← Real.exp_mul]
  have hw := omega_ratio_rpow_le I hk hk' z yu
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hite : (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)
      = Real.exp (X / 255) := by
    by_cases hU : ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ)
    · rw [if_pos hU, hXdef, if_pos hU, Real.rpow_def_of_pos hNpos]
      congr 1
      unfold Lg
      ring
    · rw [if_neg hU, hXdef, if_neg hU]
      simp
  have hWr0 : 0 ≤ Wr I.geom yu.1 := by
    unfold Wr
    split_ifs <;> positivity
  rw [hite]
  calc _ ≤ Wr I.geom yu.1 * Real.exp (-(lm * Hd) * (1 / 255)) :=
        mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
    _ ≤ Wr I.geom yu.1 * (Real.exp (l0 * B / 255) * Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2) *
        Real.exp (X / 255)) := mul_le_mul_of_nonneg_left hexp hWr0


/-! ## Gaussian bound in the velocity variable and the majorant of the kernel -/

theorem gauss_lintegral_lt_top (b : ℝ) (hb : 0 < b) :
    ∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)) < ⊤ := by
  have key : ∀ s : ℝ, -b * s ^ 2 ≤ -(1 / 255) * s + (1 / 255) ^ 2 / (4 * b) := by
    intro s
    have h := mul_nonneg hb.le (sq_nonneg (s - (1 / 255) / (2 * b)))
    have e : b * (s - (1 / 255) / (2 * b)) ^ 2 = b * s ^ 2 - (1 / 255) * s + (1 / 255) ^ 2 / (4 * b) := by
      field_simp
      ring
    nlinarith [h, e]
  have hbound : ∀ u : Pos, ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp ((1 / 255) ^ 2 / (4 * b))) * ENNReal.ofReal (Real.exp (-‖u‖ / 255)) := by
    intro u
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := key ‖u‖
    linarith [show -‖u‖ / 255 = -(1 / 255) * ‖u‖ by ring]
  calc ∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))
      ≤ ∫⁻ u : Pos, ENNReal.ofReal (Real.exp ((1 / 255) ^ 2 / (4 * b))) *
          ENNReal.ofReal (Real.exp (-‖u‖ / 255)) := lintegral_mono hbound
    _ = ENNReal.ofReal (Real.exp ((1 / 255) ^ 2 / (4 * b))) *
          ∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-‖u‖ / 255)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top exp_integrable_lt_top

/-- The real majorant `d^{-2}` of the kernel on `d = dper(x - y) < 1/2`. -/
noncomputable def nearM (G : Geometry) (x y : Pos) : ℝ :=
  if dper G (x - y) < 1 / 2 then dper G (x - y) ^ (-2 : ℝ) else 0

theorem dper_nonneg' (G : Geometry) (z : Pos) : 0 ≤ dper G z :=
  Metric.infDist_nonneg

theorem nearM_nonneg (G : Geometry) (x y : Pos) : 0 ≤ nearM G x y := by
  unfold nearM
  split_ifs
  · exact Real.rpow_nonneg (dper_nonneg' _ _) _
  · exact le_rfl

theorem nearM_rpow (G : Geometry) (x y : Pos) :
    (nearM G x y) ^ (256 / 255 : ℝ) = nearK G x y := by
  unfold nearM nearK
  split_ifs with h
  · rw [← Real.rpow_mul (dper_nonneg' _ _)]
    congr 1
    unfold near_exp
    ring
  · exact Real.zero_rpow (by norm_num)

theorem K_majorant (I : Interaction) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ x y : Pos, x - y ∉ I.geom.periods →
    ENNReal.ofReal ‖I.K (x - y)‖ ≤
      ENNReal.ofReal (CK * nearM I.geom x y) + (if 1 / 2 ≤ dper I.geom (x - y) then ENNReal.ofReal (4 * CK) else 0) := by
  obtain ⟨CK, hCK0, hCKb⟩ := kernel_bounds I
  refine ⟨CK, hCK0, fun x y hy => ?_⟩
  have hb := (hCKb (x - y) hy).1
  by_cases h : dper I.geom (x - y) < 1 / 2
  · have hnear : nearM I.geom x y = dper I.geom (x - y) ^ (-2 : ℝ) := by
      unfold nearM; rw [if_pos h]
    rw [if_neg (not_le.2 h), add_zero, hnear]
    exact ENNReal.ofReal_le_ofReal hb
  · have hnear : nearM I.geom x y = 0 := by
      unfold nearM; rw [if_neg h]
    have hd : 1 / 2 ≤ dper I.geom (x - y) := not_lt.1 h
    have hp : dper I.geom (x - y) ^ (-2 : ℝ) ≤ 4 := by
      have hpos : (0 : ℝ) < dper I.geom (x - y) := by linarith
      rw [Real.rpow_neg hpos.le, Real.rpow_two]
      calc (dper I.geom (x - y) ^ 2)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by nlinarith)
        _ = 4 := by norm_num
    rw [if_pos hd, hnear, mul_zero, ENNReal.ofReal_zero, zero_add]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hb, hp, hCK0]


theorem Wt_eq_ofReal_Wr (G : Geometry) (y : Pos) : Wt G y = ENNReal.ofReal (Wr G y) := by
  cases G
  · simp [Wt, Wr]
  · simp [Wt, Wr]

theorem admSet_add_lattice (I : Interaction) (A : ℝ) (N : ℕ) {k : ℕ} (z : Fin k → Phase)
    (hG : I.geom = .torus) {n : Pos} (hn : n ∈ latticeSub) (y : Pos) :
    y + n ∈ admSet I A N z ↔ y ∈ admSet I A N z := by
  unfold admSet
  simp only [Set.mem_setOf_eq]
  have key : ∀ h, rd I.geom (z h).1 (y + n) = rd I.geom (z h).1 y := fun h => by
    rw [hG]; exact rd_add_lattice (z h).1 y hn
  simp only [key]


theorem lam_le_l0 (l0 κ t : ℝ) (hl0 : 0 ≤ l0) (hκ : 0 ≤ κ) (ht : 0 ≤ t) : lam l0 κ t ≤ l0 := by
  unfold lam
  have h1 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact mul_le_of_le_one_right hl0 h1

open Classical in
theorem ite_Uset_eq {k : ℕ} (G : Geometry) (xs : Fin k → Pos) (r : ℝ) {α : Type*} (a b : α) (y : Pos) :
    (if ∃ h : Fin k, rd G (xs h) y < r then a else b) = (if y ∈ Uset G xs r then a else b) := by
  unfold Uset
  simp only [Set.mem_setOf_eq]

theorem measurable_Wt (G : Geometry) : Measurable (fun y : Pos => Wt G y) := by
  cases G
  · simp only [Wt_whole]; exact measurable_const
  · simp only [Wt_torus]; exact measurable_expW

/-- Kernel integral over the added point, uniform in `N, k, t, z, i` (the Hölder weight factor). -/
theorem kernel_yu (I : Interaction) (A l0 κ : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1)
    (hκ : 0 ≤ κ) (CK : ℝ) (hCK : 0 ≤ CK) :
    ∃ CY : ℝ≥0∞, CY < ⊤ ∧ ∀ (N : ℕ) (hN : 2 ≤ N) {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1) (hkN : k < N)
      (t : ℝ) (ht : 0 ≤ t) (hlam : l0 / 2 ≤ lam l0 κ t) (z : Fin k → Phase) (i : Fin k),
      ∫⁻ yu : Phase,
        (ENNReal.ofReal (CK * nearM I.geom (z i).1 yu.1) *
            (admSet I A N z).indicator (1 : Pos → ℝ≥0∞) yu.1) ^ (256 / 255 : ℝ) *
          (ENNReal.ofReal (wk I N hk l0 κ t z) /
            ENNReal.ofReal (wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu))) ^ (1 / 255 : ℝ) ≤ CY := by
  obtain ⟨B, hB0, hΔ⟩ := Hk_lower_adm I A
  obtain ⟨CF, hCF, hKF⟩ := kernel_F I.geom
  have hCg : ∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖u‖ ^ 2)) < ⊤ :=
    gauss_lintegral_lt_top (l0 / 510) (by positivity)
  refine ⟨ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal (Real.exp (l0 * B / 255)) * CF *
    (∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖u‖ ^ 2))), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hCF)
      hCg
  intro N hN k hk hk' hkN t ht hlam z i
  set E1 := Real.exp (l0 * B / 255) with hE1def
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hhi : lam l0 κ t ≤ l0 := lam_le_l0 l0 κ t hl0.le hκ ht
  set Fy : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 *
      (ENNReal.ofReal (nearK I.geom (z i).1 y) * Wt I.geom y *
        (admSet I A N z).indicator (fun y => ENNReal.ofReal (if ∃ h : Fin k, rd I.geom (z h).1 y < 1 / (N : ℝ)
          then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y) with hFy
  set Gu : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖u‖ ^ 2)) with hGu
  have hpt : ∀ yu : Phase,
      (ENNReal.ofReal (CK * nearM I.geom (z i).1 yu.1) *
          (admSet I A N z).indicator (1 : Pos → ℝ≥0∞) yu.1) ^ (256 / 255 : ℝ) *
        (ENNReal.ofReal (wk I N hk l0 κ t z) /
          ENNReal.ofReal (wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu))) ^ (1 / 255 : ℝ) ≤
      Fy yu.1 * Gu yu.2 := by
    intro yu
    by_cases hS : yu.1 ∈ admSet I A N z
    · have hpos : 0 < wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu) := by
        unfold wk; exact mul_pos (omegaFac_pos _ _ _) (Real.exp_pos _)
      have hR0 : 0 ≤ wk I N hk l0 κ t z / wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu) := by
        apply div_nonneg _ hpos.le
        unfold wk; exact (mul_pos (omegaFac_pos _ _ _) (Real.exp_pos _)).le
      have hrho : (ENNReal.ofReal (wk I N hk l0 κ t z) /
          ENNReal.ofReal (wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu))) ^ (1 / 255 : ℝ) =
          ENNReal.ofReal ((wk I N hk l0 κ t z / wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu)) ^ (1 / 255 : ℝ)) := by
        rw [← ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num)]
      have hρle := ENNReal.ofReal_le_ofReal (wk_ratio_rpow I N hN l0 κ t B hl0 h2c hB0 hlam hhi hk hk'
        z yu (hΔ N hN hkN z yu hS))
      have hMq : (ENNReal.ofReal (CK * nearM I.geom (z i).1 yu.1) *
          (admSet I A N z).indicator (1 : Pos → ℝ≥0∞) yu.1) ^ (256 / 255 : ℝ) =
          ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal (nearK I.geom (z i).1 yu.1) := by
        rw [Set.indicator_of_mem hS, Pi.one_apply, mul_one, ENNReal.ofReal_mul hCK,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hCK (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (nearM_nonneg _ _ _) (by norm_num), nearM_rpow]
      rw [hMq, hrho]
      have hWr0 : 0 ≤ Wr I.geom yu.1 := by
        unfold Wr; split_ifs <;> positivity
      have hG0 : 0 ≤ Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2) := (Real.exp_pos _).le
      have hite0 : 0 ≤ (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1) := by
        split_ifs <;> positivity
      have hnear0 : 0 ≤ nearK I.geom (z i).1 yu.1 := nearK_nonneg _ _ _
      have hFyv : Fy yu.1 * Gu yu.2 = ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 *
          (ENNReal.ofReal (nearK I.geom (z i).1 yu.1) * ENNReal.ofReal (Wr I.geom yu.1) *
            (ENNReal.ofReal (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) *
            ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2))) := by
        rw [hFy, hGu]
        simp only
        rw [Set.indicator_of_mem hS, Wt_eq_ofReal_Wr]
        ring
      rw [hFyv]
      have key : ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal (nearK I.geom (z i).1 yu.1) *
          ENNReal.ofReal (Wr I.geom yu.1 * (E1 * Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2) *
            (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1))) =
          ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 *
          (ENNReal.ofReal (nearK I.geom (z i).1 yu.1) * ENNReal.ofReal (Wr I.geom yu.1) *
            (ENNReal.ofReal (if ∃ h : Fin k, rd I.geom (z h).1 yu.1 < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) *
            ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖yu.2‖ ^ 2))) := by
        rw [ENNReal.ofReal_mul hWr0, ENNReal.ofReal_mul (mul_nonneg hE1 hG0), ENNReal.ofReal_mul hE1]
        ring
      rw [← key]
      exact mul_le_mul' le_rfl hρle
    · rw [Set.indicator_of_notMem hS, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact bot_le
  have hFm : Measurable (fun y : Pos => Fy y) := by
    have hX : Measurable (fun y : Pos => ENNReal.ofReal (nearK I.geom (z i).1 y)) :=
      ENNReal.measurable_ofReal.comp (measurable_nearK _ _)
    have hite : Measurable (fun y : Pos => ENNReal.ofReal (if ∃ h : Fin k, rd I.geom (z h).1 y < 1 / (N : ℝ)
        then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) :=
      ENNReal.measurable_ofReal.comp (Measurable.ite
        (measurableSet_Uset I.geom (fun h => (z h).1) (1 / (N : ℝ))) measurable_const measurable_const)
    have hZ : Measurable (fun y : Pos => (admSet I A N z).indicator (fun y => ENNReal.ofReal (if ∃ h : Fin k,
        rd I.geom (z h).1 y < 1 / (N : ℝ) then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y) :=
      hite.indicator (measurableSet_admSet I A N z)
    simp only [hFy]
    exact ((hX.mul (measurable_Wt I.geom)).mul hZ).const_mul _
  have hGm : Measurable (fun u : Pos => Gu u) := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2)))
  have hFint : ∫⁻ y, Fy y ≤ ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 * CF := by
    have hKF' := hKF (z i).1 N (by omega) (fun h => (z h).1) hkN.le (admSet I A N z)
      (measurableSet_admSet I A N z) (fun hG n hn y => admSet_add_lattice I A N z hG hn y)
    have hc : ∫⁻ y, Fy y = ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 *
        ∫⁻ y, ENNReal.ofReal (nearK I.geom (z i).1 y) * Wt I.geom y *
          (admSet I A N z).indicator (fun y => ENNReal.ofReal (if ∃ h : Fin k, rd I.geom (z h).1 y < 1 / (N : ℝ)
            then (N : ℝ) ^ (1 / 255 : ℝ) else 1)) y :=
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    rw [hc]
    gcongr
    simp only [ite_Uset_eq]
    exact hKF'
  calc ∫⁻ yu : Phase, _ ≤ ∫⁻ yu : Phase, Fy yu.1 * Gu yu.2 := lintegral_mono hpt
    _ = (∫⁻ y, Fy y) * ∫⁻ u, Gu u := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hFm.aemeasurable hGm.aemeasurable
    _ ≤ (ENNReal.ofReal (CK ^ (256 / 255 : ℝ)) * ENNReal.ofReal E1 * CF) *
          ∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-(l0 / 510) * ‖u‖ ^ 2)) :=
        mul_le_mul' hFint le_rfl
    _ = _ := by rw [mul_assoc]

/-- Weighted Hölder inequality with exponents `256` and `256/255`, in the form used for the flux. -/
theorem holder_weighted {α : Type*} [MeasurableSpace α] (μ : Measure α) (M g w : α → ℝ≥0∞)
    (c : ℝ≥0∞) (hM : AEMeasurable M μ) (hg : AEMeasurable g μ) (hw : AEMeasurable w μ)
    (hw0 : ∀ a, w a ≠ 0) (hwt : ∀ a, w a ≠ ⊤) (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    (∫⁻ a, M a * g a ∂μ) ^ (256 : ℝ) * c ≤
      (∫⁻ a, g a ^ (256 : ℝ) * w a ∂μ) *
        (∫⁻ a, M a ^ (256 / 255 : ℝ) * (c / w a) ^ (1 / 255 : ℝ) ∂μ) ^ (255 : ℝ) := by
  have hpq : Real.HolderConjugate (256 : ℝ) (256 / 255 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hwr0 : ∀ a, w a ^ (1 / 256 : ℝ) ≠ 0 := fun a =>
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hw0 a)) (hwt a)).ne'
  have hwrt : ∀ a, w a ^ (1 / 256 : ℝ) ≠ ⊤ := fun a =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hwt a)
  set f : α → ℝ≥0∞ := fun a => g a * w a ^ (1 / 256 : ℝ) with hfdef
  set h : α → ℝ≥0∞ := fun a => M a * (w a ^ (1 / 256 : ℝ))⁻¹ with hhdef
  have hMg : ∀ a, M a * g a = f a * h a := fun a => by
    simp only [hfdef, hhdef]
    calc M a * g a = M a * g a * (w a ^ (1 / 256 : ℝ) * (w a ^ (1 / 256 : ℝ))⁻¹) := by
          rw [ENNReal.mul_inv_cancel (hwr0 a) (hwrt a), mul_one]
      _ = _ := by ring
  have hf_pow : ∀ a, f a ^ (256 : ℝ) = g a ^ (256 : ℝ) * w a := fun a => by
    simp only [hfdef]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hh_pow : ∀ a, h a ^ (256 / 255 : ℝ) = M a ^ (256 / 255 : ℝ) * (w a ^ (1 / 255 : ℝ))⁻¹ := fun a => by
    simp only [hhdef]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow, ← ENNReal.rpow_mul]
    norm_num
  have hfA : AEMeasurable f μ := hg.mul (hw.pow_const _)
  have hhA : AEMeasurable h μ := hM.mul (hw.pow_const _).inv
  have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfA hhA
  have e1 : ∫⁻ a, M a * g a ∂μ = ∫⁻ a, (f * h) a ∂μ :=
    lintegral_congr fun a => by simp only [Pi.mul_apply]; exact hMg a
  have e2 : ∫⁻ a, f a ^ (256 : ℝ) ∂μ = ∫⁻ a, g a ^ (256 : ℝ) * w a ∂μ :=
    lintegral_congr fun a => hf_pow a
  have hcrt : c ^ (1 / 255 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hct
  have e3 : ∫⁻ a, M a ^ (256 / 255 : ℝ) * (c / w a) ^ (1 / 255 : ℝ) ∂μ
      = c ^ (1 / 255 : ℝ) * ∫⁻ a, h a ^ (256 / 255 : ℝ) ∂μ := by
    rw [← lintegral_const_mul' _ _ hcrt]
    refine lintegral_congr fun a => ?_
    rw [hh_pow, ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
    simp only [div_eq_mul_inv]
    ring
  have hE : (∫⁻ a, M a ^ (256 / 255 : ℝ) * (c / w a) ^ (1 / 255 : ℝ) ∂μ) ^ (255 : ℝ)
      = c * (∫⁻ a, h a ^ (256 / 255 : ℝ) ∂μ) ^ (255 : ℝ) := by
    rw [e3, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rw [hE, e1, ← e2]
  have key := ENNReal.rpow_le_rpow hL (by norm_num : (0 : ℝ) ≤ 256)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at key
  rw [show (1 / (256 : ℝ)) * 256 = 1 by norm_num, show (1 / (256 / 255 : ℝ)) * 256 = 255 by norm_num,
    ENNReal.rpow_one] at key
  calc (∫⁻ a, (f * h) a ∂μ) ^ (256 : ℝ) * c
      ≤ ((∫⁻ a, f a ^ (256 : ℝ) ∂μ) * (∫⁻ a, h a ^ (256 / 255 : ℝ) ∂μ) ^ (255 : ℝ)) * c :=
        by gcongr
    _ = _ := by ring

end VPFPChaos.Hierarchy
