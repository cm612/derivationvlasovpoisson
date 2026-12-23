module

public import VPFPChaos.Hierarchy.EnergyMollId
public import VPFPChaos.Hierarchy.PowIncrement

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace VPFPChaos.Hierarchy

section mollAux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The mollification of a nonnegative function is nonnegative. -/
theorem mollConv_nonneg_real (δ : ℝ) (hδ : 0 < δ) {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (z : E) :
    0 ≤ mollConv (mollifier (E := E) δ hδ) f z :=
  integral_nonneg fun y => by
    rw [smul_eq_mul]
    exact mul_nonneg (mollifier_nonneg δ hδ _) (hf y)

/-- The mollifier is integrable. -/
theorem integrable_mollifier_sub (δ : ℝ) (hδ : 0 < δ) (z : E) :
    Integrable (fun y => mollifier (E := E) δ hδ (z - y)) := by
  have h1 : Integrable (mollifier (E := E) δ hδ) :=
    (mollifier_contDiff (E := E) 0 δ hδ).continuous.integrable_of_hasCompactSupport
      (mollifier_hasCompactSupport δ hδ)
  exact h1.comp_sub_left z

/-- A mollification of a bounded measurable nonnegative function is bounded by the bound. -/
theorem mollConv_le_real (δ : ℝ) (hδ : 0 < δ) {f : E → ℝ} (hfm : Measurable f)
    {Cg : ℝ} (hf0 : ∀ y, 0 ≤ f y) (hfb : ∀ y, f y ≤ Cg) (z : E) :
    mollConv (mollifier (E := E) δ hδ) f z ≤ Cg := by
  unfold mollConv
  have hi : Integrable (fun y => mollifier (E := E) δ hδ (z - y) * f y) := by
    refine Integrable.bdd_mul (c := max Cg 0) (integrable_mollifier_sub δ hδ z)
      hfm.aestronglyMeasurable (Eventually.of_forall fun y => ?_) |>.congr
      (Eventually.of_forall fun y => mul_comm _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    exact (hfb y).trans (le_max_left _ _)
  have hC : ∫ y, mollifier (E := E) δ hδ (z - y) * Cg = Cg := by
    rw [integral_mul_const, integral_sub_left_eq_self (mollifier (E := E) δ hδ) (volume) z,
      mollifier_integral]
    ring
  calc ∫ y, mollifier (E := E) δ hδ (z - y) • f y
      = ∫ y, mollifier (E := E) δ hδ (z - y) * f y := by simp only [smul_eq_mul]
    _ ≤ ∫ y, mollifier (E := E) δ hδ (z - y) * Cg := by
        refine integral_mono hi ?_ fun y => ?_
        · exact (integrable_mollifier_sub δ hδ z).mul_const Cg
        · exact mul_le_mul_of_nonneg_left (hfb y) (mollifier_nonneg δ hδ _)
    _ = Cg := hC

/-- A mollification vanishes outside the closed `δ`-thickening of the support of `f`. -/
theorem mollConv_eq_zero_of_far (δ : ℝ) (hδ : 0 < δ) {f : E → ℝ} {𝒦 : Set E}
    (hfs : ∀ y, y ∉ 𝒦 → f y = 0) {z : E} (hz : z ∉ cthickening δ 𝒦) :
    mollConv (mollifier (E := E) δ hδ) f z = 0 := by
  unfold mollConv
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.zero_apply]
  by_cases hy : y ∈ 𝒦
  · have hfar : δ ≤ ‖z - y‖ := by
      by_contra hlt
      push Not at hlt
      apply hz
      apply mem_cthickening_of_dist_le z y δ 𝒦 hy
      rw [dist_eq_norm]
      exact hlt.le
    rw [mollifier_eq_zero δ hδ hfar, zero_smul]
  · rw [hfs y hy, smul_zero]

/-- A mollification of a bounded measurable function supported in `𝒦` has compact support. -/
theorem hasCompactSupport_mollConv_real (δ : ℝ) (hδ : 0 < δ) {f : E → ℝ} {𝒦 : Set E}
    (h𝒦 : IsCompact 𝒦) (hfs : ∀ y, y ∉ 𝒦 → f y = 0) :
    HasCompactSupport (mollConv (mollifier (E := E) δ hδ) f) :=
  HasCompactSupport.intro (h𝒦.cthickening) fun z hz =>
    mollConv_eq_zero_of_far δ hδ hfs hz

end mollAux


section fdelMeas

variable {k : ℕ}

/-- The kernel `(z, y) ↦ genK(φ(z - ·))(y) (b y) - Wf y φ(z - y)` is measurable. -/
theorem measurable_kernel_Fdel {Lb : ℝ≥0} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf)
    (δ : ℝ) (hδ : 0 < δ) :
    Measurable (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      genK σ (fun y' : Fin k → Phase => mollifier δ hδ (q.1 - y')) q.2 (b q.2)
        - Wf q.2 * mollifier δ hδ (q.1 - q.2)) := by
  have hφ2 : ContDiff ℝ 2 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 2 δ hδ
  have hD : Continuous (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ)) :=
    hφ2.continuous_fderiv (by norm_num)
  have hTc : Continuous (Tfield b) := continuous_Tfield hb
  have hφc : Continuous (mollifier (E := Fin k → Phase) δ hδ) := hφ2.continuous
  have hχ : ∀ c : Fin k → Phase, ContDiff ℝ 1 (fun w => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w c) :=
    fun c => (hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have c1 : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1 - q.2) (Tfield b q.2)) :=
    (hD.comp (continuous_fst.sub continuous_snd)).clm_apply (hTc.comp continuous_snd)
  have c2 : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      ∑ i : Fin k, ∑ j : Fin 3,
        fderiv ℝ (fun w => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (q.1 - q.2)
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((hχ (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).comp (continuous_fst.sub continuous_snd)
  have c3 : Continuous (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      mollifier (E := Fin k → Phase) δ hδ (q.1 - q.2)) :=
    hφc.comp (continuous_fst.sub continuous_snd)
  have hKeq : (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      genK σ (fun y' : Fin k → Phase => mollifier δ hδ (q.1 - y')) q.2 (b q.2)
        - Wf q.2 * mollifier δ hδ (q.1 - q.2)) =
      fun q => (-fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1 - q.2) (Tfield b q.2)
        + σ * ∑ i : Fin k, ∑ j : Fin 3,
          fderiv ℝ (fun w => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (q.1 - q.2)
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) - Wf q.2 * mollifier δ hδ (q.1 - q.2) := by
    funext q
    rw [genK_shift σ hφ2 q.1 q.2 (b q.2)]
    rfl
  rw [hKeq]
  have hm1 : Measurable (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.1 - q.2) (Tfield b q.2)) := c1.measurable
  have hm2 : Measurable (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      ∑ i : Fin k, ∑ j : Fin 3,
        fderiv ℝ (fun w => fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) w
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) (q.1 - q.2)
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) := c2.measurable
  have hm3 : Measurable (fun q : (Fin k → Phase) × (Fin k → Phase) =>
      mollifier (E := Fin k → Phase) δ hδ (q.1 - q.2)) := c3.measurable
  exact ((hm1.neg.add (hm2.const_mul σ))).sub ((hWm.comp measurable_snd).mul hm3)


/-- Joint measurability in `(u, z)` of the flux term `∫ ⟨J_u i y, ∇ψ_z⟩`. -/
theorem measurable_flux_param (δ : ℝ) (hδ : 0 < δ) (i : Fin k)
    {J : ℝ → Fin k → (Fin k → Phase) → Pos} (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2) :
    Measurable (fun q : ℝ × (Fin k → Phase) => ∫ y : Fin k → Phase,
      inner ℝ (J q.1 i y)
        (gradient (fun v => mollifier δ hδ (q.2 - Function.update y i ((y i).1, v))) (y i).2)) := by
  have hφ1 : ContDiff ℝ 1 (mollifier (E := Fin k → Phase) δ hδ) := mollifier_contDiff 1 δ hδ
  have hD : Continuous (fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ)) :=
    (mollifier_contDiff (E := Fin k → Phase) 2 δ hδ).continuous_fderiv (by norm_num)
  have hΦ : Continuous (fun c : (Fin k → Phase) × Pos =>
      fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) c.1 (linV i c.2)) :=
    (hD.comp continuous_fst).clm_apply ((linV i).continuous.comp continuous_snd)
  have hF : Measurable (fun X : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
      -fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (X.1.2 - X.2) (linV i (J X.1.1 i X.2))) := by
    have hpair : Measurable (fun X : (ℝ × (Fin k → Phase)) × (Fin k → Phase) =>
        ((X.1.2 - X.2, J X.1.1 i X.2) : (Fin k → Phase) × Pos)) :=
      ((measurable_snd.comp measurable_fst).sub measurable_snd).prodMk
        ((hJm i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (hΦ.measurable.comp hpair).neg
  have hfun : (fun q : ℝ × (Fin k → Phase) => ∫ y : Fin k → Phase,
      inner ℝ (J q.1 i y)
        (gradient (fun v => mollifier δ hδ (q.2 - Function.update y i ((y i).1, v))) (y i).2))
      = fun q => ∫ y : Fin k → Phase,
        -fderiv ℝ (mollifier (E := Fin k → Phase) δ hδ) (q.2 - y) (linV i (J q.1 i y)) := by
    funext q
    congr 1
    funext y
    exact inner_grad_shift_eq hφ1 q.2 y i (J q.1 i y)
  rw [hfun]
  exact measurable_integral_param hF

/-- Joint measurability in `(u, z)` of the right-hand side `F_δ` of the energy inequality. -/
theorem measurable_Fdel_param {Lb : ℝ≥0} (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf)
    (δ : ℝ) (hδ : 0 < δ) {J : ℝ → Fin k → (Fin k → Phase) → Pos}
    (hJm : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    {g : ℝ → (Fin k → Phase) → ℝ} (hgm : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2) :
    Measurable (fun q : ℝ × (Fin k → Phase) => Fdel σ b Wf δ hδ (g q.1) (J q.1) q.2) := by
  unfold Fdel
  refine Measurable.add ?_ ?_
  · exact measurable_param_integral_mul (α := ℝ)
      (K := fun z y : Fin k → Phase => genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
        - Wf y * mollifier δ hδ (z - y))
      (measurable_kernel_Fdel σ b hb Wf hWm δ hδ) hgm
  · exact Finset.measurable_sum _ fun i _ => measurable_flux_param δ hδ i hJm

end fdelMeas

section fdelBound

variable {k : ℕ}

/-- A uniform bound on `F_δ` for a fixed family of constants `CJ`, uniform over the slices `J`. -/
theorem exists_bound_Fdel_unif (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos)
    (hb : LipschitzWith Lb b) (Wf : (Fin k → Phase) → ℝ) {CW0 : ℝ} (hWb : ∀ y, |Wf y| ≤ CW0)
    (δ : ℝ) (hδ : 0 < δ) {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (Cg : ℝ)
    (CJ : Fin k → ℝ) (hCJ0 : ∀ i, 0 ≤ CJ i) :
    ∃ C : ℝ, ∀ (J : Fin k → (Fin k → Phase) → Pos),
      (∀ i, ∫⁻ y, (‖J i y‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal (CJ i)) →
      ∀ (z : Fin k → Phase) (f : (Fin k → Phase) → ℝ), Measurable f → (∀ y, |f y| ≤ Cg) →
        (∀ y, y ∉ 𝒦 → f y = 0) → |Fdel σ b Wf δ hδ f J z| ≤ C := by
  obtain ⟨C1, hC1⟩ := exists_bound_first_term (k := k) σ b hb Wf hWb δ hδ h𝒦 Cg
  obtain ⟨K1, hK1⟩ := exists_bound_fderiv_mollifier (E := Fin k → Phase) δ hδ
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  set CL : ℝ := ∑ i : Fin k, ‖linV (k := k) i‖ with hCLdef
  have hCL0 : 0 ≤ CL := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL : ∀ i : Fin k, ‖linV (k := k) i‖ ≤ CL := fun i =>
    Finset.single_le_sum (f := fun i => ‖linV (k := k) i‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
  refine ⟨C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i),
    fun J hJ z f hfm hfb hfs => ?_⟩
  unfold Fdel
  have hA := hC1 z f hfm hfb hfs
  have hB : |∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Real.norm_eq_abs]
    exact norm_flux_integral_le δ hδ hK1 hK1' hL hCL0 z i (hCJ0 i) (hJ i)
  calc |(∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y)
          + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)|
      ≤ |∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y)
            - Wf y * mollifier δ hδ (z - y)) * f y|
        + |∑ i : Fin k, ∫ y, inner ℝ (J i y)
            (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)| :=
          abs_add_le _ _
    _ ≤ C1 + ∑ i : Fin k, (K1 * CL) * ((volume (closedBall (0 : Fin k → Phase) δ)).toReal + CJ i) :=
          add_le_add hA hB

end fdelBound


section clamp

/-- The clamp of a time to `[0, T]`. -/
noncomputable def clampT (T u : ℝ) : ℝ := max 0 (min u T)

theorem clampT_mem {T : ℝ} (hT : 0 ≤ T) (u : ℝ) : clampT T u ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clampT_mono {T : ℝ} {s t : ℝ} (hst : s ≤ t) : clampT T s ≤ clampT T t :=
  max_le_max le_rfl (min_le_min_right T hst)

theorem clampT_of_mem {T : ℝ} (hT : 0 ≤ T) {u : ℝ} (hu : u ∈ Icc 0 T) : clampT T u = u := by
  unfold clampT
  rw [min_eq_left hu.2, max_eq_right hu.1]

theorem clampT_of_le_zero {T : ℝ} {u : ℝ} (hu : u ≤ 0) : clampT T u = 0 := by
  unfold clampT
  exact max_eq_left (le_trans (min_le_left u T) hu)

theorem clampT_of_ge {T : ℝ} (hT : 0 ≤ T) {u : ℝ} (hu : T ≤ u) : clampT T u = T := by
  unfold clampT
  rw [min_eq_right hu, max_eq_right hT]

/-- The indicator of `(0, T]` times `Fd` has the same integral over `[s, t]` as `Fd`
over the clamped interval. -/
theorem intervalIntegral_indicator_clamp {T : ℝ} (hT : 0 ≤ T) {Fd : ℝ → ℝ} (hFm : Measurable Fd)
    {CF : ℝ} (hFb : ∀ u ∈ Icc 0 T, |Fd u| ≤ CF) {s t : ℝ} (hst : s ≤ t) :
    ∫ u in s..t, (Ioc 0 T).indicator Fd u = ∫ u in clampT T s..clampT T t, Fd u := by
  set F := (Ioc 0 T).indicator Fd with hF
  have hFm' : Measurable F := hFm.indicator measurableSet_Ioc
  have hCF : 0 ≤ CF := le_trans (abs_nonneg _) (hFb 0 (left_mem_Icc.mpr hT))
  have hFbd : ∀ u, |F u| ≤ CF := by
    intro u
    by_cases hu : u ∈ Ioc 0 T
    · rw [hF, indicator_of_mem hu]; exact hFb u (Ioc_subset_Icc_self hu)
    · rw [hF, indicator_of_notMem hu, abs_zero]; exact hCF
  have hint : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
    fun a b => intervalIntegrable_of_bdd hFm' hFbd a b
  -- the two boundary pieces vanish
  have hzero : ∀ x : ℝ, ∫ u in clampT T x..x, F u = 0 := by
    intro x
    rw [intervalIntegral.integral_symm]
    rcases le_total x 0 with hx | hx
    · rw [clampT_of_le_zero hx]
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · refine Eventually.of_forall fun u hu => ?_
        rw [uIoc_of_le hx] at hu
        simp only [hF]
        exact indicator_of_notMem (fun h : u ∈ Ioc 0 T => (not_lt.mpr hu.2) h.1) _
    · rcases le_total x T with hx' | hx'
      · rw [clampT_of_mem hT ⟨hx, hx'⟩, intervalIntegral.integral_same, neg_zero]
      · rw [clampT_of_ge hT hx']
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · refine Eventually.of_forall fun u hu => ?_
          rw [uIoc_of_ge hx'] at hu
          simp only [hF]
          exact indicator_of_notMem (fun h : u ∈ Ioc 0 T => (not_le.mpr hu.1) h.2) _
  have hzero2 : ∀ x : ℝ, ∫ u in x..clampT T x, F u = 0 := fun x => by
    have h := hzero x
    rw [intervalIntegral.integral_symm, neg_eq_zero] at h
    exact h
  have hmid : (∫ u in clampT T s..clampT T t, F u) = ∫ u in clampT T s..clampT T t, Fd u := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le (clampT_mono (T := T) hst)] at hu
    have hu' : u ∈ Ioc 0 T :=
      ⟨lt_of_le_of_lt (clampT_mem hT s).1 hu.1, hu.2.trans (clampT_mem hT t).2⟩
    simp only [hF]
    exact indicator_of_mem hu' Fd
  have h1 : (∫ u in s..clampT T s, F u) + (∫ u in clampT T s..t, F u) = ∫ u in s..t, F u :=
    intervalIntegral.integral_add_adjacent_intervals (hint s (clampT T s)) (hint (clampT T s) t)
  have h2 : (∫ u in clampT T s..clampT T t, F u) + (∫ u in clampT T t..t, F u)
      = ∫ u in clampT T s..t, F u :=
    intervalIntegral.integral_add_adjacent_intervals (hint (clampT T s) (clampT T t))
      (hint (clampT T t) t)
  rw [← h1, ← h2, hzero2 s, hzero t, hmid, zero_add, add_zero]

end clamp

end VPFPChaos.Hierarchy
