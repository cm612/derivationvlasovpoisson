module
public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.Average
public import RepulsiveChaos.Restart.Shell.Taylor.Visit
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Spatial mass of an arbitrary measurable set of positions: the density is at most
`C ∫ exp(-c‖v‖)` (`repulsive_density_bounds`). -/
lemma spatial_set_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {S : Set Pos} (hS : MeasurableSet S) :
    initialMeasure (f t) (Prod.fst ⁻¹' S) ≤
      ENNReal.ofReal (C*(∫ v : Pos, Real.exp (-(c*‖v‖)))) * volume S := by
  obtain ⟨hc,hdec,hint,hρ⟩ := repulsive_density_bounds hf ht
  rw [initialMeasure, withDensity_apply _ (hS.preimage measurable_fst)]
  rw [← lintegral_indicator (hS.preimage measurable_fst)]
  have hm : Measurable ((Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z))) :=
    hc.continuous.measurable.ennreal_ofReal.indicator (hS.preimage measurable_fst)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
    lintegral_prod _ hm.aemeasurable]
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c*‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hfibre : ∀ y : Pos, (∫⁻ v : Pos,
      (Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) ≤
        S.indicator (fun _ => ENNReal.ofReal (C*(∫ v : Pos, Real.exp (-(c*‖v‖))))) y := by
    intro y
    by_cases hy : y ∈ S
    · have hh : (fun v : Pos => (Prod.fst ⁻¹' S).indicator
          (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) =
          (fun v : Pos => ENNReal.ofReal (f t (y,v))) := by
        funext v; exact Set.indicator_of_mem (show (y,v) ∈ Prod.fst ⁻¹' S from hy) _
      rw [hh, Set.indicator_of_mem hy]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint y) (Filter.Eventually.of_forall
        (fun v => (hdec (y,v)).1))]
      exact ENNReal.ofReal_le_ofReal (hρ y).2
    · simp [Set.indicator, hy]
  refine (lintegral_mono hfibre).trans ?_
  rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]

/-- Lebesgue volume of a thin spherical shell, small width: `vol ≤ Cr · 8 r² s` for `s ≤ r`. -/
lemma shell_volume_small (x : Pos) {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    volume {y : Pos | |‖x - y‖ - r| ≤ s} ≤
      ENNReal.ofReal (volume.real (Metric.ball (0:Pos) 1) * (8 * r ^ 2 * s)) := by
  have hr : 0 ≤ r := le_trans hs hsr
  have hd : Module.finrank ℝ Pos = 3 := by simp [Pos, CoulombCutoff.Pos]
  have hdisj : Disjoint {y : Pos | |‖x - y‖ - r| ≤ s} (Metric.ball x (r - s)) := by
    rw [Set.disjoint_left]
    intro y hy hb
    have hy' : |‖x - y‖ - r| ≤ s := hy
    have h1 := (abs_le.1 hy').1
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hb
    linarith
  have hsub : {y : Pos | |‖x - y‖ - r| ≤ s} ∪ Metric.ball x (r - s) ⊆
      Metric.closedBall x (r + s) := by
    intro y hy
    rcases hy with hy | hy
    · have hy' : |‖x - y‖ - r| ≤ s := hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have := (abs_le.1 hy').2
      linarith
    · exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hy
  have hSsub : {y : Pos | |‖x - y‖ - r| ≤ s} ⊆ Metric.closedBall x (r + s) :=
    Set.subset_union_left.trans hsub
  have hunion : volume ({y : Pos | |‖x - y‖ - r| ≤ s} ∪ Metric.ball x (r - s)) =
      volume {y : Pos | |‖x - y‖ - r| ≤ s} + volume (Metric.ball x (r - s)) :=
    measure_union hdisj Metric.isOpen_ball.measurableSet
  have hle2 : volume {y : Pos | |‖x - y‖ - r| ≤ s} + volume (Metric.ball x (r - s)) ≤
      volume (Metric.closedBall x (r + s)) := hunion ▸ measure_mono hsub
  rw [Measure.addHaar_ball volume x (by linarith), Measure.addHaar_closedBall volume x (by linarith), hd] at hle2
  have hfin : volume (Metric.closedBall x (r + s)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hfinS : volume {y : Pos | |‖x - y‖ - r| ≤ s} ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono hSsub)
  have hXfin : ENNReal.ofReal ((r - s) ^ 3) * volume (Metric.ball (0:Pos) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hYfin : ENNReal.ofReal ((r + s) ^ 3) * volume (Metric.ball (0:Pos) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hle3 := ENNReal.toReal_mono hYfin hle2
  rw [ENNReal.toReal_add hfinS hXfin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3)] at hle3
  have hCr : 0 ≤ volume.real (Metric.ball (0:Pos) 1) := measureReal_nonneg
  have hCr' : volume.real (Metric.ball (0:Pos) 1) = (volume (Metric.ball (0:Pos) 1)).toReal := rfl
  rw [← hCr'] at hle3
  have hss : s * s ≤ r * r := mul_le_mul hsr hsr hs hr
  have h3 : s ^ 3 ≤ r ^ 2 * s := by
    have := mul_le_mul_of_nonneg_right hss hs
    have e3 : s ^ 3 = s * s * s := by ring
    have e4 : r ^ 2 * s = r * r * s := by ring
    rw [e3, e4]; exact this
  have e : ((r + s) ^ 3 - (r - s) ^ 3) * volume.real (Metric.ball (0:Pos) 1)
      = (6 * r ^ 2 * s + 2 * s ^ 3) * volume.real (Metric.ball (0:Pos) 1) := by ring
  have hbd : (volume {y : Pos | |‖x - y‖ - r| ≤ s}).toReal ≤
      volume.real (Metric.ball (0:Pos) 1) * (8 * r ^ 2 * s) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hCr]
  exact (ENNReal.le_ofReal_iff_toReal_le hfinS (mul_nonneg hCr (by positivity))).2 hbd

/-- Shell volume for every `s ≥ 0`: `vol ≤ V · 8 (r² + s²) s`, with `V = vol(ball 0 1)`. -/
lemma shell_volume_any (x : Pos) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume {y : Pos | |‖x - y‖ - r| ≤ s} ≤
      ENNReal.ofReal (volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + s ^ 2) * s)) := by
  have hV : 0 ≤ volume.real (Metric.ball (0:Pos) 1) := measureReal_nonneg
  rcases le_or_gt s r with hsr | hrs
  · refine (shell_volume_small x hs hsr).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hV
    nlinarith [pow_nonneg hs 3, sq_nonneg s, mul_nonneg (sq_nonneg r) hs]
  · have hd : Module.finrank ℝ Pos = 3 := by simp [Pos, CoulombCutoff.Pos]
    have hsub : {y : Pos | |‖x - y‖ - r| ≤ s} ⊆ Metric.closedBall x (r + s) := by
      intro y hy
      have hy' : |‖x - y‖ - r| ≤ s := hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      have := (abs_le.1 hy').2
      linarith
    have hVeq : volume (Metric.ball (0:Pos) 1) = ENNReal.ofReal (volume.real (Metric.ball (0:Pos) 1)) :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    refine (measure_mono hsub).trans ?_
    rw [Measure.addHaar_closedBall volume x (by linarith), hd, hVeq,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : (r + s) ^ 3 ≤ 8 * s ^ 3 := by
      have : r + s ≤ 2 * s := by linarith
      calc (r + s) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
        _ = 8 * s ^ 3 := by ring
    have h3 : 8 * s ^ 3 ≤ 8 * (r ^ 2 + s ^ 2) * s := by
      nlinarith [mul_nonneg (sq_nonneg r) hs]
    calc (r + s) ^ 3 * volume.real (Metric.ball (0:Pos) 1)
        ≤ 8 * s ^ 3 * volume.real (Metric.ball (0:Pos) 1) :=
          mul_le_mul_of_nonneg_right h2 hV
      _ ≤ 8 * (r ^ 2 + s ^ 2) * s * volume.real (Metric.ball (0:Pos) 1) :=
          mul_le_mul_of_nonneg_right h3 hV
      _ = volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + s ^ 2) * s) := by ring

/-- The constant of the annulus bound (absolute value keeps it nonnegative). -/
noncomputable def annK (Cd cd ball : ℝ) : ℝ :=
  |(Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖)))| *
    (volume.real (Metric.ball (0:Pos) 1) * (8 * ball * (1 + ball ^ 2)))

lemma annK_nonneg (Cd cd ball : ℝ) (hball : 0 ≤ ball) : 0 ≤ annK Cd cd ball :=
  mul_nonneg (abs_nonneg _) (mul_nonneg measureReal_nonneg (mul_nonneg (mul_nonneg (by norm_num) hball) (by positivity)))

/-- Position-annulus mass at one lag: `μ_t{z' | |‖x_s(z) - x_s(z')‖ - r| ≤ ball r w} ≤ K r³ w`, `w ∈ [0,1]`. -/
lemma annulus_set_mass {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {t s : ℝ} (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (ball r w : ℝ) (hball : 0 ≤ ball) (hr : 0 ≤ r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : Phase) :
    (markLaw f t).real {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w}
      ≤ annK Cd cd ball * r ^ 3 * w := by
  have hcont : Continuous (fun z' : Phase => φ s t z') := flow_slice_continuous hφ.1 hs ht
  have hmeas : Measurable (fun z' : Phase => φ s t z') := hcont.measurable
  have hCc : 0 ≤ Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖)) :=
    mul_nonneg hf.C_pos.le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hV : 0 ≤ volume.real (Metric.ball (0:Pos) 1) := measureReal_nonneg
  set x := (φ s t z).1 with hx
  set S : Set Pos := {y : Pos | |‖x - y‖ - r| ≤ ball * r * w} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp
      (((continuous_const.sub continuous_id).norm).sub continuous_const).measurable) measurable_const
  have hSm' : MeasurableSet {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w} :=
    measurableSet_le (continuous_abs.measurable.comp
      (((continuous_const.sub continuous_fst).norm).sub continuous_const).measurable) measurable_const
  show (markLaw f t).real ((fun z' : Phase => φ s t z') ⁻¹'
    {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w}) ≤ _
  have hmass : (markLaw f t) ((fun z' : Phase => φ s t z') ⁻¹'
      {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w}) = markLaw f s {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w} := by
    rw [← hφ.2 t ht s hs, Measure.map_apply hmeas hSm']
  have hpre : {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w} = Prod.fst ⁻¹' S := rfl
  have hbound1 : markLaw f s {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w}
      ≤ ENNReal.ofReal (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) * volume S := by
    rw [hpre]
    exact spatial_set_mass hf hs hSm
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  have hs0 : 0 ≤ ball * r * w := by positivity
  have key : (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w) ≤ ball * (1 + ball ^ 2) * r ^ 3 * w := by
    have e : (ball * r * w) ^ 2 = ball ^ 2 * r ^ 2 * w ^ 2 := by ring
    have hle : ball ^ 2 * r ^ 2 * w ^ 2 ≤ ball ^ 2 * r ^ 2 :=
      mul_le_of_le_one_right (by positivity) hw2
    have h1 : r ^ 2 + (ball * r * w) ^ 2 ≤ r ^ 2 * (1 + ball ^ 2) := by
      rw [e]; nlinarith [hle]
    calc (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w)
        ≤ r ^ 2 * (1 + ball ^ 2) * (ball * r * w) := mul_le_mul_of_nonneg_right h1 hs0
      _ = ball * (1 + ball ^ 2) * r ^ 3 * w := by ring
  have hX : volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w))
      ≤ volume.real (Metric.ball (0:Pos) 1) * (8 * ball * (1 + ball ^ 2)) * r ^ 3 * w := by
    calc volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w))
        = (8 * volume.real (Metric.ball (0:Pos) 1)) * ((r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w)) := by ring
      _ ≤ (8 * volume.real (Metric.ball (0:Pos) 1)) * (ball * (1 + ball ^ 2) * r ^ 3 * w) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = volume.real (Metric.ball (0:Pos) 1) * (8 * ball * (1 + ball ^ 2)) * r ^ 3 * w := by ring
  have hbound2 : markLaw f s {w' : Phase | |‖x - w'.1‖ - r| ≤ ball * r * w}
      ≤ ENNReal.ofReal ((Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) *
        (volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w)))) := by
    rw [ENNReal.ofReal_mul hCc]
    have hv := shell_volume_any x hr hs0
    exact hbound1.trans (by gcongr)
  have hnn : 0 ≤ annK Cd cd ball * r ^ 3 * w :=
    mul_nonneg (mul_nonneg (annK_nonneg Cd cd ball hball) (pow_nonneg hr 3)) hw0
  rw [measureReal_def, hmass]
  refine ENNReal.toReal_le_of_le_ofReal hnn (hbound2.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold annK
  rw [abs_of_nonneg hCc]
  calc (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) *
        (volume.real (Metric.ball (0:Pos) 1) * (8 * (r ^ 2 + (ball * r * w) ^ 2) * (ball * r * w)))
      ≤ (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) *
        (volume.real (Metric.ball (0:Pos) 1) * (8 * ball * (1 + ball ^ 2)) * r ^ 3 * w) :=
          mul_le_mul_of_nonneg_left hX hCc
    _ = (Cd * ∫ v : Pos, Real.exp (-(cd*‖v‖))) *
        (volume.real (Metric.ball (0:Pos) 1) * (8 * ball * (1 + ball ^ 2))) * r ^ 3 * w := by ring

/-- The annulus integrand with the clamped flow (as `visitG`). -/
noncomputable def annG (φ : ℝ → ℝ → Phase → Phase) (a b t : ℝ) (ball r ell w : ℝ) (z : Phase)
    (u : ℝ) (z' : Phase) : ℝ :=
  if |‖(φ (max a (min b (t + u))) t z).1 - (φ (max a (min b (t + u))) t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ (max a (min b (t + u))) t z).1 - (φ (max a (min b (t + u))) t z').1‖ ≤ ball * r then
    ell + min 1 (r + ‖(φ (max a (min b (t + u))) t z).2 - (φ (max a (min b (t + u))) t z').2‖)
  else 0

lemma annG_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ)
    {a b t : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (ht : t ∈ paddedWindow T pad) (ball r ell w : ℝ) (z : Phase) :
    Measurable (fun p : ℝ × Phase => annG φ a b t ball r ell w z p.1 p.2) := by
  have hΦ := clampFlow_continuous hφ ha hb hab ht
  have hΨ : Continuous (fun p : ℝ × Phase => φ (max a (min b (t + p.1))) t z) :=
    hΦ.comp (continuous_fst.prodMk continuous_const)
  have hA : Measurable (fun p : ℝ × Phase =>
      ‖(φ (max a (min b (t + p.1))) t z).1 - (φ (max a (min b (t + p.1))) t p.2).1‖) :=
    (((hΨ.fst).sub (hΦ.fst)).norm).measurable
  have hA' : Measurable (fun p : ℝ × Phase =>
      |‖(φ (max a (min b (t + p.1))) t z).1 - (φ (max a (min b (t + p.1))) t p.2).1‖ - r|) :=
    continuous_abs.measurable.comp (hA.sub_const r)
  have hB : Measurable (fun p : ℝ × Phase =>
      ell + min 1 (r + ‖(φ (max a (min b (t + p.1))) t z).2 - (φ (max a (min b (t + p.1))) t p.2).2‖)) :=
    (continuous_const.add (continuous_const.min (continuous_const.add
      (((hΨ.snd).sub (hΦ.snd)).norm)))).measurable
  have hS : MeasurableSet {p : ℝ × Phase |
      |‖(φ (max a (min b (t + p.1))) t z).1 - (φ (max a (min b (t + p.1))) t p.2).1‖ - r| ≤ ball * r * w ∧
      ‖(φ (max a (min b (t + p.1))) t z).1 - (φ (max a (min b (t + p.1))) t p.2).1‖ ≤ ball * r} :=
    (measurableSet_le hA' measurable_const).inter (measurableSet_le hA measurable_const)
  exact Measurable.ite hS hB measurable_const

lemma annG_bounds (φ : ℝ → ℝ → Phase → Phase) (a b t ball r ell w : ℝ) (z z' : Phase) (u : ℝ)
    (hr : 0 < r) (h0 : 0 ≤ ell) (h1 : ell ≤ 1) :
    0 ≤ annG φ a b t ball r ell w z u z' ∧ annG φ a b t ball r ell w z u z' ≤ 2 := by
  unfold annG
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

lemma annG_on_lag (φ : ℝ → ℝ → Phase → Phase) {a b t : ℝ} (ball r ell w : ℝ) (z z' : Phase) {u : ℝ}
    (ha : a ≤ t + u) (hb : t + u ≤ b) :
    annG φ a b t ball r ell w z u z' = if |‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ - r| ≤ ball * r * w ∧
        ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
        ell + min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0 := by
  have h1 : max a (min b (t + u)) = t + u := by rw [min_eq_right hb, max_eq_right ha]
  unfold annG
  rw [h1]

/-- Mean of one lag slice of the annulus integrand: `∫ g_s dμ ≤ 2 K r³ w`. -/
lemma annulus_slice_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {t s : ℝ} (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (ball r ell w : ℝ) (hball : 0 ≤ ball) (hr : 0 < r) (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : Phase) :
    ∫ z', (if |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
        ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
        ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) ∂(markLaw f t)
      ≤ 2 * (annK Cd cd ball * r ^ 3 * w) := by
  have hcont : Continuous (fun z' : Phase => φ s t z') := flow_slice_continuous hφ.1 hs ht
  have hc1 : Continuous (fun z' : Phase => (φ s t z').1) := continuous_fst.comp hcont
  have hc2 : Continuous (fun z' : Phase => (φ s t z').2) := continuous_snd.comp hcont
  have hAm : MeasurableSet {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w} :=
    measurableSet_le (continuous_abs.measurable.comp
      (((continuous_const.sub hc1).norm).sub continuous_const).measurable) measurable_const
  have hQm : MeasurableSet {z' : Phase | ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r} :=
    measurableSet_le (((continuous_const.sub hc1).norm).measurable) measurable_const
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hgm : Measurable (fun z' : Phase => if |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) := by
    refine Measurable.ite (hAm.inter hQm) ?_ measurable_const
    exact (continuous_const.add (continuous_const.min (continuous_const.add
      ((continuous_const.sub hc2).norm)))).measurable
  have hgb : ∀ z' : Phase, 0 ≤ (if |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) ∧
      (if |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0)
        ≤ 2 * (Set.indicator {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w}
            (fun _ => (1:ℝ)) z') := by
    intro z'
    by_cases hP : |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
        ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r
    · have hz : z' ∈ {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w} := hP.1
      have hmin1 := min_le_left (1:ℝ) (r + ‖(φ s t z).2 - (φ s t z').2‖)
      have hmin0 : 0 ≤ min (1:ℝ) (r + ‖(φ s t z).2 - (φ s t z').2‖) :=
        le_min zero_le_one (by positivity)
      simp only [hP, and_self, ↓reduceIte, Set.indicator_of_mem hz]
      constructor <;> linarith
    · by_cases hz : z' ∈ {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w}
      · simp only [hP, ↓reduceIte, Set.indicator_of_mem hz]
        norm_num
      · simp only [hP, ↓reduceIte, Set.indicator_of_notMem hz]
        norm_num
  have hind : Integrable (fun z' : Phase => 2 * Set.indicator
      {z' : Phase | |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w} (fun _ => (1:ℝ)) z') (markLaw f t) :=
    ((integrable_const (1:ℝ)).indicator hAm).const_mul 2
  have hint : Integrable (fun z' : Phase => if |‖(φ s t z).1 - (φ s t z').1‖ - r| ≤ ball * r * w ∧
      ‖(φ s t z).1 - (φ s t z').1‖ ≤ ball * r then
      ell + min 1 (r + ‖(φ s t z).2 - (φ s t z').2‖) else 0) (markLaw f t) := by
    refine Integrable.mono' hind hgm.aestronglyMeasurable (ae_of_all _ fun z' => ?_)
    rw [Real.norm_of_nonneg (hgb z').1]
    exact (hgb z').2
  have hmean := integral_mono hint hind (fun z' => (hgb z').2)
  rw [integral_const_mul, integral_indicator_const _ hAm, smul_eq_mul, mul_one] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left
    (annulus_set_mass hf hφ ht hs ball r w hball hr.le hw0 hw1 z) (by norm_num))

/-- Core of (ST4): the lag-averaged annulus term is integrable with mean `≤ 2 K r² w (L - S)`. -/
lemma annulus_mean_core {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hflow : TransportsReference T pad f φ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {S L r ball ell w : ℝ} (hball : 0 ≤ ball)
    (hS0 : 0 ≤ S) (hSL : S ≤ L) (hLp : L ≤ pad / 2) (hr : 0 < r) (hrL : r ≤ L)
    (hell : ell = r / L) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : Phase) :
    Integrable (fun z' : Phase => r⁻¹ * ∫ u in Icc S L,
        annG φ 0 (T + pad/2) t ball r ell w z u z') (markLaw f t) ∧
    ∫ z', r⁻¹ * (∫ u in Icc S L, annG φ 0 (T + pad/2) t ball r ell w z u z') ∂(markLaw f t)
      ≤ 2 * annK Cd cd ball * r ^ 2 * w * (L - S) := by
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
  have hJ : Measurable (fun p : Phase × ℝ => annG φ 0 (T + pad/2) t ball r ell w z p.2 p.1) :=
    Measurable.comp (g := fun q : ℝ × Phase => annG φ 0 (T + pad/2) t ball r ell w z q.1 q.2)
      (f := Prod.swap) (annG_measurable hflow.1 ha hb hab ht ball r ell w z) measurable_swap
  have hbd : ∀ (z' : Phase) (u : ℝ), 0 ≤ annG φ 0 (T + pad/2) t ball r ell w z u z' ∧
      annG φ 0 (T + pad/2) t ball r ell w z u z' ≤ 2 :=
    fun z' u => annG_bounds φ 0 (T + pad/2) t ball r ell w z z' u hr hell0 hell1
  have hJint : Integrable (fun p : Phase × ℝ => annG φ 0 (T + pad/2) t ball r ell w z p.2 p.1)
      ((markLaw f t).prod (volume.restrict (Icc S L))) :=
    Integrable.of_bound hJ.aestronglyMeasurable 2 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hbd p.1 p.2).1]; exact (hbd p.1 p.2).2)
  have hHm : Measurable (fun z' : Phase => ∫ u in Icc S L, annG φ 0 (T + pad/2) t ball r ell w z u z') :=
    (StronglyMeasurable.integral_prod_right
      (f := fun z' u => annG φ 0 (T + pad/2) t ball r ell w z u z')
      (ν := volume.restrict (Icc S L)) hJ.stronglyMeasurable).measurable
  have hHint : Integrable (fun z' : Phase => ∫ u in Icc S L,
      annG φ 0 (T + pad/2) t ball r ell w z u z') (markLaw f t) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable (2 * (L - S)) (ae_of_all _ fun z' => ?_)
    have hC : ∀ u ∈ Icc S L, ‖annG φ 0 (T + pad/2) t ball r ell w z u z'‖ ≤ 2 := fun u _ => by
      rw [Real.norm_of_nonneg (hbd z' u).1]; exact (hbd z' u).2
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun u => annG φ 0 (T + pad/2) t ball r ell w z u z') (s := Icc S L) (C := 2)
      measure_Icc_lt_top hC
    rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h
    linarith
  have hfub : ∫ z', (∫ u in Icc S L, annG φ 0 (T + pad/2) t ball r ell w z u z') ∂(markLaw f t)
      = ∫ u in Icc S L, ∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t) :=
    integral_integral_swap (f := fun z' u => annG φ 0 (T + pad/2) t ball r ell w z u z') hJint
  have hinner : ∀ u ∈ Icc S L, ∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t)
      ≤ 2 * (annK Cd cd ball * r ^ 3 * w) := by
    intro u hu
    have hfun : (fun z' : Phase => annG φ 0 (T + pad/2) t ball r ell w z u z')
        = fun z' => (if |‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ - r| ≤ ball * r * w ∧
            ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ ball * r then
            ell + min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) := by
      funext z'
      exact annG_on_lag φ ball r ell w z z' (hWab u hu).1 (hWab u hu).2
    rw [hfun]
    exact annulus_slice_mean hf hflow ht (hW u hu) ball r ell w hball hr hell0 hell1 hw0 hw1 z
  have hout : ∫ u in Icc S L, ∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t)
      ≤ 2 * (annK Cd cd ball * r ^ 3 * w) * (L - S) := by
    have hC : ∀ u ∈ Icc S L, ‖∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t)‖
        ≤ 2 * (annK Cd cd ball * r ^ 3 * w) := by
      intro u hu
      rw [Real.norm_of_nonneg (integral_nonneg fun z' => (hbd z' u).1)]
      exact hinner u hu
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun u => ∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t))
      (s := Icc S L) (C := 2 * (annK Cd cd ball * r ^ 3 * w)) measure_Icc_lt_top hC
    rw [Real.volume_real_Icc, max_eq_left (by linarith)] at h
    exact (Real.le_norm_self _).trans h
  have hr_inv : r⁻¹ * (2 * (annK Cd cd ball * r ^ 3 * w) * (L - S))
      = 2 * annK Cd cd ball * r ^ 2 * w * (L - S) := by
    field_simp
  refine ⟨hHint.const_mul r⁻¹, ?_⟩
  calc ∫ z', r⁻¹ * (∫ u in Icc S L, annG φ 0 (T + pad/2) t ball r ell w z u z') ∂(markLaw f t)
      = r⁻¹ * ∫ z', (∫ u in Icc S L, annG φ 0 (T + pad/2) t ball r ell w z u z') ∂(markLaw f t) :=
        integral_const_mul _ _
    _ = r⁻¹ * ∫ u in Icc S L, ∫ z', annG φ 0 (T + pad/2) t ball r ell w z u z' ∂(markLaw f t) := by
        rw [hfub]
    _ ≤ r⁻¹ * (2 * (annK Cd cd ball * r ^ 3 * w) * (L - S)) :=
        mul_le_mul_of_nonneg_left hout (inv_nonneg.2 hr.le)
    _ = 2 * annK Cd cd ball * r ^ 2 * w * (L - S) := hr_inv

/-- (ST4) Mean of the annulus term: `≤ B w m/N`, using the annulus volume bound `vol ≤ K r³ w`
(`annulus_set_mass`) in place of the ball bound of ST3, and the same Fubini/clamping argument. -/
theorem shell_annulus_mean (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 1 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ w ∈ Icc (0:ℝ) 1, ∀ z : Phase,
        Integrable (fun z' => shellAnnulus δ N late sh ball φ t z z' w) (markLaw f t) ∧
        (∫ z', shellAnnulus δ N late sh ball φ t z z' w ∂markLaw f t) ≤
          B*w*shellMass δ N late sh.r/N := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad/2) (by linarith)
  have hb0 : 0 ≤ ball := by linarith
  refine ⟨1 + 2 * annK Cdata cdata ball, ?_, N₀, ?_⟩
  · have := annK_nonneg Cdata cdata ball hb0
    linarith
  intro N f φ t late sh hN hS w hw z
  have hf := hS.data
  have hflow := hS.flow
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hr0 : 0 < sh.r := hS.valid.1
  have hrR : sh.r ≤ radiusR δ N := hS.valid.2.1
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
  have hL0 : 0 ≤ lagEnd δ N late := le_trans hr0.le hrL
  have hc0 : shellMass δ N late sh.r / N = lagEnd δ N late * sh.r ^ 2 := by
    unfold shellMass; field_simp
  have hK0 := annK_nonneg Cdata cdata ball hb0
  have hw0 : 0 ≤ w := hw.1
  have hw1 : w ≤ 1 := hw.2
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t
    ⟨by linarith, by linarith⟩).1
  rw [mul_div_assoc, hc0]
  by_cases hc : sh.crossesCore
  · have hfun : (fun z' => shellAnnulus δ N late sh ball φ t z z' w) = fun z' =>
        sh.r⁻¹ * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          annG φ 0 (T + pad/2) t ball sh.r (shellEll δ N late sh.r) w z u z' := by
      funext z'
      simp only [shellAnnulus, relRefPos, hc, ↓reduceIte]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
      exact (annG_on_lag φ ball sh.r (shellEll δ N late sh.r) w z z'
        (by linarith [hu.1]) (by linarith [hu.2])).symm
    have core := annulus_mean_core (ell := shellEll δ N late sh.r) hf hflow ht0 htT hb0 hS0 hSL
      hLp hr0 hrL rfl hw0 hw1 z
    rw [hfun]
    refine ⟨core.1, ?_⟩
    have hwL : 0 ≤ w * (lagEnd δ N late * sh.r ^ 2) :=
      mul_nonneg hw0 (mul_nonneg hL0 (sq_nonneg _))
    have hA : 0 ≤ 2 * annK Cdata cdata ball * sh.r ^ 2 * w :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)) hw0
    have hle : 2 * annK Cdata cdata ball * sh.r ^ 2 * w * (lagEnd δ N late - lagStart δ N late)
        ≤ 2 * annK Cdata cdata ball * sh.r ^ 2 * w * lagEnd δ N late :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    calc _ ≤ 2 * annK Cdata cdata ball * sh.r ^ 2 * w * (lagEnd δ N late - lagStart δ N late) := core.2
      _ ≤ 2 * annK Cdata cdata ball * sh.r ^ 2 * w * lagEnd δ N late := hle
      _ ≤ (1 + 2 * annK Cdata cdata ball) * w * (lagEnd δ N late * sh.r ^ 2) := by
          nlinarith [hwL]
  · have hc' : sh.crossesCore = false := by simpa using hc
    have hz0 : ∀ z', shellAnnulus δ N late sh ball φ t z z' w = 0 := fun z' => by
      simp only [shellAnnulus, hc', Bool.false_eq_true, ↓reduceIte]
    have hfun0 : (fun z' => shellAnnulus δ N late sh ball φ t z z' w) = fun _ => (0:ℝ) := funext hz0
    rw [hfun0]
    refine ⟨integrable_const (0:ℝ), ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact mul_nonneg (mul_nonneg (by linarith) hw0) (mul_nonneg hL0 (sq_nonneg _))

end RepulsiveChaos
