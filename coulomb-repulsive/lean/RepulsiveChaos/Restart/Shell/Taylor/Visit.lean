module
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Infra.Product.P3

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Continuity of `(u, z') ↦ φ (clamp u) t z'` where `clamp u = max a (min b (t+u))` keeps the
time inside `[a, b] ⊂ paddedWindow`; the clamp makes the flow jointly continuous on all of `ℝ × Phase`. -/
lemma clampFlow_continuous {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a b t : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (ht : t ∈ paddedWindow T pad) :
    Continuous (fun p : ℝ × Phase => φ (max a (min b (t + p.1))) t p.2) := by
  have hF := hφ.joint_continuous
  have hG : Continuous (fun p : ℝ × Phase =>
      ((max a (min b (t + p.1)), t, p.2) : ℝ × ℝ × Phase)) :=
    ((continuous_const.max (continuous_const.min (continuous_const.add continuous_fst))).prodMk
      (continuous_const.prodMk continuous_snd))
  refine hF.comp_continuous hG ?_
  intro p
  have hc : max a (min b (t + p.1)) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine ⟨?_, ht, mem_univ _⟩
  exact ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩

/-- The integrand of the shell visit weight, with the clamped flow. -/
noncomputable def visitG (φ : ℝ → ℝ → Phase → Phase) (a b t : ℝ)
    (ball r ell : ℝ) (z : Phase) (u : ℝ) (z' : Phase) : ℝ :=
  if ‖(φ (max a (min b (t + u))) t z).1 - (φ (max a (min b (t + u))) t z').1‖ ≤ ball * r then
    ell + min 1 (r + ‖(φ (max a (min b (t + u))) t z).2 - (φ (max a (min b (t + u))) t z').2‖)
  else 0

/-- Joint measurability of the clamped visit integrand in `(u, z')`. -/
lemma visitG_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b t : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (ht : t ∈ paddedWindow T pad) (ball r ell : ℝ) (z : Phase) :
    Measurable (fun p : ℝ × Phase => visitG φ a b t ball r ell z p.1 p.2) := by
  have hΦ := clampFlow_continuous hφ ha hb hab ht
  have hΨ : Continuous (fun p : ℝ × Phase => φ (max a (min b (t + p.1))) t z) :=
    hΦ.comp (continuous_fst.prodMk continuous_const)
  have hA : Measurable (fun p : ℝ × Phase =>
      ‖(φ (max a (min b (t + p.1))) t z).1 - (φ (max a (min b (t + p.1))) t p.2).1‖) :=
    (((hΨ.fst).sub (hΦ.fst)).norm).measurable
  have hB : Measurable (fun p : ℝ × Phase =>
      ell + min 1 (r + ‖(φ (max a (min b (t + p.1))) t z).2 - (φ (max a (min b (t + p.1))) t p.2).2‖)) :=
    (continuous_const.add (continuous_const.min (continuous_const.add
      (((hΨ.snd).sub (hΦ.snd)).norm)))).measurable
  have hS : MeasurableSet {p : ℝ × Phase | ‖(φ (max a (min b (t + p.1))) t z).1 -
      (φ (max a (min b (t + p.1))) t p.2).1‖ ≤ ball * r} :=
    measurableSet_le hA measurable_const
  exact Measurable.ite hS hB measurable_const

/-- Continuity in the initial point of the flow at a fixed (clamped) time. -/
lemma flow_slice_continuous {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s t : ℝ}
    (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => φ s t z) := by
  have hF := hφ.joint_continuous
  have hG : Continuous (fun z : Phase => ((s, t, z) : ℝ × ℝ × Phase)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact hF.comp_continuous hG (fun z => ⟨hs, ht, mem_univ _⟩)

/-- Pointwise bound for the visit integrand: `0 ≤ visitG ≤ 2`, since `ell ≤ 1`. -/
lemma visitG_bounds (φ : ℝ → ℝ → Phase → Phase) (a b t ball r ell : ℝ) (z z' : Phase) (u : ℝ)
    (hr : 0 < r) (h0 : 0 ≤ ell) (h1 : ell ≤ 1) :
    0 ≤ visitG φ a b t ball r ell z u z' ∧ visitG φ a b t ball r ell z u z' ≤ 2 := by
  unfold visitG
  split_ifs
  · constructor
    · have : 0 ≤ min 1 (r + ‖(φ (max a (min b (t + u))) t z).2 -
          (φ (max a (min b (t + u))) t z').2‖) :=
        le_min zero_le_one (by positivity)
      linarith
    · have : min 1 (r + ‖(φ (max a (min b (t + u))) t z).2 -
          (φ (max a (min b (t + u))) t z').2‖) ≤ 1 := min_le_left _ _
      linarith
  · constructor <;> norm_num

/-- The constant of the visit mass bound. -/
noncomputable def visitK (Cd cd ball : ℝ) : ℝ :=
  |(Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant| * ball^3

lemma visitK_nonneg (Cd cd ball : ℝ) (hball : 0 ≤ ball) : 0 ≤ visitK Cd cd ball :=
  mul_nonneg (abs_nonneg _) (pow_nonneg hball 3)

/-- Mass of one position ball: the transported measure of `{z' | ‖x_s(z) - x_s(z')‖ ≤ ball r}` is `≤ K r³`. -/
lemma visit_set_mass {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {t s : ℝ} (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (ball r : ℝ) (hball : 0 < ball) (hr : 0 < r) (z : Phase) :
    (markLaw f t).real {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r}
      ≤ visitK Cd cd ball * r ^ 3 := by
  have hcont : Continuous (fun z' : Phase => φ s t z') := flow_slice_continuous hφ.1 hs ht
  have hmeas : Measurable (fun z' : Phase => φ s t z') := hcont.measurable
  show (markLaw f t).real ((fun z' : Phase => φ s t z') ⁻¹'
    {w : Phase | ‖(φ s t z).1 - w.1‖ ≤ ball * r}) ≤ visitK Cd cd ball * r ^ 3
  have hSm : MeasurableSet {w : Phase | ‖(φ s t z).1 - w.1‖ ≤ ball * r} :=
    measurableSet_le ((measurable_const.sub measurable_fst).norm) measurable_const
  have hmass : (markLaw f t) ((fun z' : Phase => φ s t z') ⁻¹' {w : Phase | ‖(φ s t z).1 - w.1‖ ≤ ball * r})
      = markLaw f s {w : Phase | ‖(φ s t z).1 - w.1‖ ≤ ball * r} := by
    rw [← hφ.2 t ht s hs, Measure.map_apply hmeas hSm]
  have hbound : markLaw f s {w : Phase | ‖(φ s t z).1 - w.1‖ ≤ ball * r}
      ≤ ENNReal.ofReal ((Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant * (ball * r) ^ 3) :=
    repulsive_position_mass hf hs (φ s t z).1 (ball * r) (by positivity)
  have hX : (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant * (ball * r) ^ 3
      ≤ visitK Cd cd ball * r ^ 3 := by
    unfold visitK
    have h3 : 0 ≤ ball ^ 3 * r ^ 3 := by positivity
    calc (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant * (ball * r) ^ 3
        = ((Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant) * (ball ^ 3 * r ^ 3) := by ring
      _ ≤ |(Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant| * (ball ^ 3 * r ^ 3) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h3
      _ = |(Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * spatialBallConstant| * ball ^ 3 * r ^ 3 := by ring
  have hnn : 0 ≤ visitK Cd cd ball * r ^ 3 :=
    mul_nonneg (visitK_nonneg Cd cd ball hball.le) (pow_nonneg hr.le 3)
  rw [measureReal_def, hmass]
  exact ENNReal.toReal_le_of_le_ofReal hnn (hbound.trans (ENNReal.ofReal_le_ofReal hX))

/-- Mean of one lag slice of the visit integrand: `∫ g_s dμ ≤ 2 K r³`. -/
lemma visit_slice_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {t s : ℝ} (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (ball r ell : ℝ) (hball : 0 < ball) (hr : 0 < r) (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1) (z : Phase) :
    ∫ z', (if ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
        ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) ∂(markLaw f t)
      ≤ 2 * (visitK Cd cd ball * r ^ 3) := by
  have hcont : Continuous (fun z' : Phase => φ s t z') := flow_slice_continuous hφ.1 hs ht
  have hc1 : Continuous (fun z' : Phase => (φ s t z').1) := continuous_fst.comp hcont
  have hc2 : Continuous (fun z' : Phase => (φ s t z').2) := continuous_snd.comp hcont
  have hAm : MeasurableSet {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r} :=
    measurableSet_le (((continuous_const.sub hc1).norm).measurable) measurable_const
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hgm : Measurable (fun z' : Phase => if ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) := by
    refine Measurable.ite hAm ?_ measurable_const
    exact (continuous_const.add (continuous_const.min (continuous_const.add
      ((continuous_const.sub hc2).norm)))).measurable
  have hgb : ∀ z' : Phase, 0 ≤ (if ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) ∧
      (if ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
        ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0)
        ≤ 2 * (Set.indicator {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r}
            (fun _ => (1:ℝ)) z') := by
    intro z'
    by_cases h : ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r
    · have hz : z' ∈ {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r} := h
      have hmin1 := min_le_left (1:ℝ) (r + ‖(φ s t z).2 - (φ s t z').2‖)
      have hmin0 : 0 ≤ min (1:ℝ) (r + ‖(φ s t z).2 - (φ s t z').2‖) :=
        le_min zero_le_one (by positivity)
      simp only [h, ↓reduceIte, Set.indicator_of_mem hz]
      constructor <;> linarith
    · have hz : z' ∉ {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r} := h
      simp only [h, ↓reduceIte, Set.indicator_of_notMem hz]
      norm_num
  have hind : Integrable (fun z' : Phase => 2 * Set.indicator {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r} (fun _ => (1:ℝ)) z') (markLaw f t) :=
    ((integrable_const (1:ℝ)).indicator hAm).const_mul 2
  have hint : Integrable (fun z' : Phase => if ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) (markLaw f t) := by
    refine Integrable.mono' hind hgm.aestronglyMeasurable (ae_of_all _ fun z' => ?_)
    rw [Real.norm_of_nonneg (hgb z').1]
    exact (hgb z').2
  have hmean := integral_mono hint hind (fun z' => (hgb z').2)
  rw [integral_const_mul, integral_indicator_const _ hAm, smul_eq_mul, mul_one] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left (visit_set_mass hf hφ ht hs ball r hball hr z) (by norm_num))

/-- On the lag interval the clamp is the identity, so `visitG` is the unclamped visit integrand. -/
lemma visitG_on_lag (φ : ℝ → ℝ → Phase → Phase) {a b t : ℝ} (ball r ell : ℝ) (z z' : Phase) {u : ℝ}
    (ha : a ≤ t + u) (hb : t + u ≤ b) :
    visitG φ a b t ball r ell z u z' = if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
        ell + min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0 := by
  have h1 : max a (min b (t + u)) = t + u := by rw [min_eq_right hb, max_eq_right ha]
  unfold visitG
  rw [h1]

/-- Core of (ST3): the lag-averaged visit term is integrable and has mean `≤ 2 K r² (L - S)`. -/
lemma visit_mean_core {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hflow : TransportsReference T pad f φ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {S L r ball ell : ℝ} (hball : 0 < ball)
    (hS0 : 0 ≤ S) (hSL : S ≤ L) (hLp : L ≤ pad / 2) (hr : 0 < r) (hrL : r ≤ L)
    (hell : ell = r / L) (z : Phase) :
    Integrable (fun z' : Phase => r⁻¹ * ∫ u in Icc S L,
        visitG φ 0 (T + pad/2) t ball r ell z u z') (markLaw f t) ∧
    ∫ z', r⁻¹ * (∫ u in Icc S L, visitG φ 0 (T + pad/2) t ball r ell z u z') ∂(markLaw f t)
      ≤ 2 * visitK Cd cd ball * r ^ 2 * (L - S) := by
  have hP := hf.pad_pos
  have hT := hf.T_pos
  have hL0 : 0 < L := lt_of_lt_of_le hr hrL
  have hell0 : 0 ≤ ell := by rw [hell]; exact div_nonneg hr.le hL0.le
  have hell1 : ell ≤ 1 := by rw [hell]; exact (div_le_one hL0).2 hrL
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad/2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad/2 := by linarith
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hW : ∀ u ∈ Icc S L, t + u ∈ paddedWindow T pad :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hWab : ∀ u ∈ Icc S L, (0:ℝ) ≤ t + u ∧ t + u ≤ T + pad/2 :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hprob : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hJ : Measurable (fun p : Phase × ℝ => visitG φ 0 (T + pad/2) t ball r ell z p.2 p.1) :=
    Measurable.comp (g := fun q : ℝ × Phase => visitG φ 0 (T + pad/2) t ball r ell z q.1 q.2)
      (f := Prod.swap) (visitG_measurable hflow.1 ha hb hab ht ball r ell z) measurable_swap
  have hbd : ∀ (z' : Phase) (u : ℝ), 0 ≤ visitG φ 0 (T + pad/2) t ball r ell z u z' ∧
      visitG φ 0 (T + pad/2) t ball r ell z u z' ≤ 2 :=
    fun z' u => visitG_bounds φ 0 (T + pad/2) t ball r ell z z' u hr hell0 hell1
  have hJint : Integrable (fun p : Phase × ℝ => visitG φ 0 (T + pad/2) t ball r ell z p.2 p.1)
      ((markLaw f t).prod (volume.restrict (Icc S L))) :=
    Integrable.of_bound hJ.aestronglyMeasurable 2 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hbd p.1 p.2).1]; exact (hbd p.1 p.2).2)
  have hHm : Measurable (fun z' : Phase => ∫ u in Icc S L, visitG φ 0 (T + pad/2) t ball r ell z u z') :=
    (StronglyMeasurable.integral_prod_right
      (f := fun z' u => visitG φ 0 (T + pad/2) t ball r ell z u z')
      (ν := volume.restrict (Icc S L)) hJ.stronglyMeasurable).measurable
  have hHint : Integrable (fun z' : Phase => ∫ u in Icc S L,
      visitG φ 0 (T + pad/2) t ball r ell z u z') (markLaw f t) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable (2 * (L - S)) (ae_of_all _ fun z' => ?_)
    have hC : ∀ u ∈ Icc S L, ‖visitG φ 0 (T + pad/2) t ball r ell z u z'‖ ≤ 2 := fun u _ => by
      rw [Real.norm_of_nonneg (hbd z' u).1]; exact (hbd z' u).2
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun u => visitG φ 0 (T + pad/2) t ball r ell z u z') (s := Icc S L) (C := 2)
      measure_Icc_lt_top hC
    rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h
    linarith
  have hfub : ∫ z', (∫ u in Icc S L, visitG φ 0 (T + pad/2) t ball r ell z u z') ∂(markLaw f t)
      = ∫ u in Icc S L, ∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t) :=
    integral_integral_swap (f := fun z' u => visitG φ 0 (T + pad/2) t ball r ell z u z') hJint
  have hinner : ∀ u ∈ Icc S L, ∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t)
      ≤ 2 * (visitK Cd cd ball * r ^ 3) := by
    intro u hu
    have hfun : (fun z' : Phase => visitG φ 0 (T + pad/2) t ball r ell z u z')
        = fun z' => (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
            ell + min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) := by
      funext z'
      exact visitG_on_lag φ ball r ell z z' (hWab u hu).1 (hWab u hu).2
    rw [hfun]
    exact visit_slice_mean hf hflow ht (hW u hu) ball r ell hball hr hell0 hell1 z
  have hout : ∫ u in Icc S L, ∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t)
      ≤ 2 * (visitK Cd cd ball * r ^ 3) * (L - S) := by
    have hC : ∀ u ∈ Icc S L, ‖∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t)‖
        ≤ 2 * (visitK Cd cd ball * r ^ 3) := by
      intro u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun z' => (hbd z' u).1)]
      exact hinner u hu
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun u => ∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t))
      (s := Icc S L) (C := 2 * (visitK Cd cd ball * r ^ 3)) measure_Icc_lt_top hC
    rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h
    exact (Real.le_norm_self _).trans h
  have hr_inv : r⁻¹ * (2 * (visitK Cd cd ball * r ^ 3) * (L - S))
      = 2 * visitK Cd cd ball * r ^ 2 * (L - S) := by
    field_simp
  refine ⟨hHint.const_mul r⁻¹, ?_⟩
  calc ∫ z', r⁻¹ * (∫ u in Icc S L, visitG φ 0 (T + pad/2) t ball r ell z u z') ∂(markLaw f t)
      = r⁻¹ * ∫ z', (∫ u in Icc S L, visitG φ 0 (T + pad/2) t ball r ell z u z') ∂(markLaw f t) :=
        integral_const_mul _ _
    _ = r⁻¹ * ∫ u in Icc S L, ∫ z', visitG φ 0 (T + pad/2) t ball r ell z u z' ∂(markLaw f t) := by
        rw [hfub]
    _ ≤ r⁻¹ * (2 * (visitK Cd cd ball * r ^ 3) * (L - S)) :=
        mul_le_mul_of_nonneg_left hout (inv_nonneg.2 hr.le)
    _ = 2 * visitK Cd cd ball * r ^ 2 * (L - S) := hr_inv

/-- (ST3) Mean of the visit weight over the second mark: `∫ I(z,·) dμ ≤ B m/N`, `m/N = lagEnd r²`.
For each lag `u`, `z' ↦ φ(t+u) z'` pushes `markLaw f t` to `markLaw f (t+u)` (`TransportsReference.2`); then `repulsive_position_mass` gives `r³`;
`ell ≤ 1`, `min ≤ 1`; Fubini on `Icc` × Phase, measurability from `ReferenceFlow.joint_continuous`.  Integrability from the bound. -/
theorem shell_visit_mean (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 0 < ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellVisit δ N late sh.r ball φ t z) (markLaw f t) ∧
        (∫ z', shellVisit δ N late sh.r ball φ t z z' ∂markLaw f t) ≤
          B*shellMass δ N late sh.r/N := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad/2) (by linarith)
  refine ⟨1 + 2 * visitK Cdata cdata ball, ?_, N₀, ?_⟩
  · have := visitK_nonneg Cdata cdata ball hball.le
    linarith
  intro N f φ t late sh hN hS z
  have hf := hS.data
  have hflow := hS.flow
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hr0 : 0 < sh.r := hS.valid.1
  have hrR : sh.r ≤ radiusR δ N := hS.valid.2.1
  have hT0 : 0 < T := hf.T_pos
  have hP : 0 < pad := hf.pad_pos
  have ht0 : 0 ≤ t := hS.time.1
  have htT : t ≤ T := hS.time.2
  have hτ : avgTau δ N ≤ pad/2 := hN₀ N hN
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hSL : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by unfold lagEnd; split_ifs <;> linarith
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hc0 : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r ^ 2 := by
    unfold shellMass; field_simp
  have hK0 := visitK_nonneg Cdata cdata ball hball.le
  have core := visit_mean_core (ell := shellEll δ N late sh.r) hf hflow ht0 htT hball hS0 hSL hLp hr0 hrL rfl z
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t
    ⟨by linarith, by linarith⟩).1
  have hEq : shellVisit δ N late sh.r ball φ t z = fun z' : Phase =>
      shellMass δ N late sh.r / N + sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        visitG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) z u z' := by
    funext z'
    unfold shellVisit
    simp only [relRefPos, relRefVel]
    congr 1
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    exact (visitG_on_lag φ ball sh.r (shellEll δ N late sh.r) z z'
      (by linarith [hu.1]) (by linarith [hu.2])).symm
  rw [hEq]
  beta_reduce
  refine ⟨(integrable_const _).add core.1, ?_⟩
  rw [integral_add (integrable_const _) core.1, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [mul_div_assoc, hc0]
  have hSnn : 0 ≤ visitK Cdata cdata ball * sh.r ^ 2 * lagStart δ N late :=
    mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) hS0
  nlinarith [core.2, hSnn]

end RepulsiveChaos
