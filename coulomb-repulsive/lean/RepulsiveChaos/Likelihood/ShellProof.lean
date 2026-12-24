module

public import RepulsiveChaos.Likelihood.VisitProof
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Shell estimates for the primitive kernels (node A03, part 1).

The score of a repulsive datum is bounded by `C` and Lipschitz with constant `C` on phase
space, by the field-score derivative bounds. Combined with the visit bound (A02), a pair score
with a shell kernel is bounded by a constant times `min 1 (r + |relative velocity|)` on the
visit set.
-/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- The score is bounded by the constant `C`. -/
theorem shell_score_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) : ‖score f t z‖ ≤ C := by
  have h := hf.field_score_derivatives t ht z 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero] at h
  linarith [norm_nonneg (E f t z.1)]

/-- The score is differentiable on phase space. -/
theorem shell_score_differentiable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Differentiable ℝ (score f t) := by
  set S : Set (ℝ × Phase) := paddedWindow T pad ×ˢ (univ : Set Phase) with hS
  have hopen : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hL : ContDiffOn ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) S :=
    hf.smooth.log (fun p hp => (hf.positive p.1 hp.1 p.2).ne')
  have hFD : ContDiffOn ℝ 1 (fun y => fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) y) S :=
    hL.fderiv_of_isOpen hopen (by norm_num)
  have hdiffG : ∀ w : Phase, DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, w) :=
    fun w => (hL.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ w⟩)).differentiableAt (by norm_num)
  have hform : score f t = fun w : Phase => -((InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, w)).comp tp_velInj)) := by
    funext w
    exact tp_score_eq_fderiv f t w (hdiffG w)
  rw [hform]
  intro z
  have hdiffF : DifferentiableAt ℝ (fun y => fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) y)
      (t, z) := (hFD.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ (fun w : Phase => fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      (t, w)) z :=
    hdiffF.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB : DifferentiableAt ℝ (fun w : Phase => (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      (t, w)).comp tp_velInj) z :=
    hA.clm_comp (differentiableAt_const _)
  let L : StrongDual ℝ Pos →L[ℝ] Pos :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.differentiableAt.comp z hB).neg

/-- The score is Lipschitz on phase space with constant `C`. -/
theorem shell_score_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a b : Phase) :
    ‖score f t a - score f t b‖ ≤ C * ‖a - b‖ := by
  have hd := shell_score_differentiable hf ht
  have hb : ∀ z : Phase, ‖fderiv ℝ (score f t) z‖ ≤ C := by
    intro z
    have h := hf.field_score_derivatives t ht z 1 (by norm_num)
    simp only [norm_iteratedFDeriv_one] at h
    linarith [norm_nonneg (fderiv ℝ (E f t) z.1)]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) (fun x _ => hb x)
    convex_univ (mem_univ b) (mem_univ a)

/-- Elementary inequality behind the `min 1 (r + |V|)` factor. -/
theorem shell_min_aux {Cball r V : ℝ} (hC : 0 ≤ Cball) (hr : 0 ≤ r) (hV : 0 ≤ V) :
    min 2 (Cball * r + V) ≤ 2 * (1 + Cball) * min 1 (r + V) := by
  rcases le_total (r + V) 1 with h | h
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg hC hr, mul_nonneg hC hV]
  · rw [min_eq_left h]
    have : (2:ℝ) ≤ 2 * (1 + Cball) := by linarith
    exact (min_le_left _ _).trans (by linarith)

/-- Norm of a difference of phase points, controlled by the two components. -/
theorem shell_phase_norm_sub_le (a b : Phase) : ‖a - b‖ ≤ ‖a.1 - b.1‖ + ‖a.2 - b.2‖ := by
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Pointwise shell bound for the pair score: the kernel is supported in the ball of radius
`Cball r` and the score difference contributes the factor `min 1 (r + |V|)`. -/
theorem shell_pair_bound {T pad C c Cball CK r : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (a b : Phase) :
    ‖pairScore f K t a b‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖a.1 - b.1‖ ≤ Cball * r then min 1 (r + ‖a.2 - b.2‖) else 0) := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hKC : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  unfold pairScore
  by_cases hx : ‖a.1 - b.1‖ ≤ Cball * r
  · rw [if_pos hx, Real.norm_eq_abs]
    have hK := hKb (a.1 - b.1)
    have hS1 := shell_score_norm_le hf ht a
    have hS2 := shell_score_norm_le hf ht b
    have hL := shell_score_lip hf ht a b
    have hab := shell_phase_norm_sub_le a b
    have hV : 0 ≤ ‖a.2 - b.2‖ := norm_nonneg _
    have hΔ1 : ‖score f t a - score f t b‖ ≤ 2 * C := by
      have := norm_sub_le (score f t a) (score f t b); linarith
    have hΔ2 : ‖score f t a - score f t b‖ ≤ C * (Cball * r + ‖a.2 - b.2‖) := by
      have h1 : ‖a - b‖ ≤ Cball * r + ‖a.2 - b.2‖ := by linarith
      calc ‖score f t a - score f t b‖ ≤ C * ‖a - b‖ := hL
        _ ≤ C * (Cball * r + ‖a.2 - b.2‖) := mul_le_mul_of_nonneg_left h1 hC
    have hmin : C * min 2 (Cball * r + ‖a.2 - b.2‖) = min (C * 2) (C * (Cball * r + ‖a.2 - b.2‖)) :=
      mul_min_of_nonneg _ _ hC
    have hΔ : ‖score f t a - score f t b‖ ≤ C * min 2 (Cball * r + ‖a.2 - b.2‖) := by
      rw [hmin]; exact le_min (by linarith) hΔ2
    have hm0 : 0 ≤ min 2 (Cball * r + ‖a.2 - b.2‖) :=
      le_min (by norm_num) (add_nonneg (mul_nonneg hb hr.le) hV)
    have hmn := shell_min_aux (r := r) (V := ‖a.2 - b.2‖) hb hr.le hV
    calc |inner ℝ (score f t a - score f t b) (K (a.1 - b.1))|
        ≤ ‖score f t a - score f t b‖ * ‖K (a.1 - b.1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (C * min 2 (Cball * r + ‖a.2 - b.2‖)) * (CK / r ^ 2) :=
          mul_le_mul hΔ hK (norm_nonneg _) (mul_nonneg hC hm0)
      _ ≤ (C * (2 * (1 + Cball) * min 1 (r + ‖a.2 - b.2‖))) * (CK / r ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn hC) hKC
      _ = 2 * C * (1 + Cball) * (CK / r ^ 2) * min 1 (r + ‖a.2 - b.2‖) := by ring
  · rw [if_neg hx]
    have hz : K (a.1 - b.1) = 0 := hKs _ (lt_of_not_ge hx)
    simp [hz]

/-- Indicator of a closed ball in position space. -/
noncomputable def shellInd (x : Pos) (ρ : ℝ) (y : Pos) : ℝ :=
  (Metric.closedBall x ρ).indicator (fun _ => (1:ℝ)) y

theorem shellInd_nonneg (x : Pos) (ρ : ℝ) (y : Pos) : 0 ≤ shellInd x ρ y :=
  indicator_nonneg (fun _ _ => zero_le_one) y

theorem shellInd_le_one (x : Pos) (ρ : ℝ) (y : Pos) : shellInd x ρ y ≤ 1 := by
  unfold shellInd
  by_cases h : y ∈ Metric.closedBall x ρ
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le_one

theorem shellInd_measurable (x : Pos) (ρ : ℝ) : Measurable (shellInd x ρ) :=
  measurable_const.indicator measurableSet_closedBall

theorem shellInd_integrable (x : Pos) (ρ : ℝ) : Integrable (shellInd x ρ) volume :=
  (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := ρ)).ne).integrable_indicator
    measurableSet_closedBall

/-- Volume of a closed ball in phase position space: `ρ³` times the unit ball volume. -/
theorem shell_closedBall_real (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (Metric.closedBall x ρ) = ρ ^ 3 * volume.real (Metric.ball (0:Pos) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume x hρ,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ 3)]

/-- The density-weighted shell integral in position `y` is at most the ball volume times the
exponential moment of the velocity. -/
theorem shell_density_ball_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ w : Phase, f s w * shellInd x ρ w.1 ≤
      C * (ρ ^ 3 * volume.real (Metric.ball (0:Pos) 1) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 ≤ C := hf.C_pos.le
  have hE : Integrable (fun y : Pos => Real.exp (-c * ‖y‖)) volume := by
    have h := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
    simpa only [neg_mul] using h
  have hpt : ∀ w : Phase, f s w * shellInd x ρ w.1 ≤
      C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) := by
    intro w
    have hb1 := tp_dens_bounds hf hs w
    have hi := shellInd_nonneg x ρ w.1
    have he : Real.exp (-c * (‖w.1‖ + ‖w.2‖)) ≤ Real.exp (-c * ‖w.2‖) := by
      apply Real.exp_le_exp.2
      nlinarith [norm_nonneg w.1, norm_nonneg w.2]
    calc f s w * shellInd x ρ w.1 ≤ C * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) * shellInd x ρ w.1 :=
          mul_le_mul_of_nonneg_right hb1.2 hi
      _ ≤ C * Real.exp (-c * ‖w.2‖) * shellInd x ρ w.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) hi
      _ = C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) := by ring
  have hprod : Integrable (fun w : Phase => shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) volume := by
    rw [Measure.volume_eq_prod]
    exact (shellInd_integrable x ρ).mul_prod hE
  have hmain : ∫ w : Phase, f s w * shellInd x ρ w.1 ≤
      ∫ w : Phase, C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_) (hprod.const_mul C)
      (ae_of_all _ hpt)
    exact mul_nonneg (hf.positive s hs w).le (shellInd_nonneg x ρ w.1)
  have hfac : ∫ w : Phase, C * (shellInd x ρ w.1 * Real.exp (-c * ‖w.2‖)) =
      C * ((∫ y : Pos, shellInd x ρ y) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
    rw [integral_const_mul, Measure.volume_eq_prod]
    congr 1
    exact integral_prod_mul (fun y : Pos => shellInd x ρ y) (fun y : Pos => Real.exp (-c * ‖y‖))
  have hind : ∫ y : Pos, shellInd x ρ y = ρ ^ 3 * volume.real (Metric.ball (0:Pos) 1) := by
    unfold shellInd
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      shell_closedBall_real x hρ]
  rw [hfac, hind] at hmain
  exact hmain

/-- Row bound for the pair score: the `μ_s`-integral of its absolute value is `O(C_K r)`. -/
theorem shell_row_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (a : Phase) :
    ∫ w, ‖pairScore f K s a w‖ ∂(markLaw f s) ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) *
        (C * (Cball * r) ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
  have hC : 0 ≤ C := hf.C_pos.le
  haveI : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hs).1
  have hKp0 : 0 ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith)) (div_nonneg hCK (sq_nonneg r))
  have hpt : ∀ w : Phase, ‖pairScore f K s a w‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) * shellInd a.1 (Cball * r) w.1 := by
    intro w
    refine (shell_pair_bound hf hb hr hCK hKb hKs hs a w).trans ?_
    apply mul_le_mul_of_nonneg_left _ hKp0
    unfold shellInd
    by_cases hx : ‖a.1 - w.1‖ ≤ Cball * r
    · rw [if_pos hx]
      have hmem : w.1 ∈ Metric.closedBall a.1 (Cball * r) := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hx
      rw [indicator_of_mem hmem]
      exact min_le_left _ _
    · rw [if_neg hx]
      have hnmem : w.1 ∉ Metric.closedBall a.1 (Cball * r) := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hx
      rw [indicator_of_notMem hnmem]
  have hII : Integrable (fun w : Phase => 2 * C * (1 + Cball) * (CK / r ^ 2) *
      shellInd a.1 (Cball * r) w.1) (markLaw f s) := by
    refine (integrable_const (2 * C * (1 + Cball) * (CK / r ^ 2))).mono' ?_ (ae_of_all _ fun w => ?_)
    · exact (measurable_const.mul ((shellInd_measurable _ _).comp measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg hKp0 (shellInd_nonneg _ _ _))]
      exact mul_le_of_le_one_right hKp0 (shellInd_le_one _ _ _)
  have hdens := shell_density_ball_bound hf hs a.1 (mul_nonneg hb hr.le)
  calc ∫ w, ‖pairScore f K s a w‖ ∂(markLaw f s)
      ≤ ∫ w, 2 * C * (1 + Cball) * (CK / r ^ 2) * shellInd a.1 (Cball * r) w.1 ∂(markLaw f s) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hII (ae_of_all _ hpt)
    _ = 2 * C * (1 + Cball) * (CK / r ^ 2) * ∫ w, shellInd a.1 (Cball * r) w.1 ∂(markLaw f s) :=
        integral_const_mul _ _
    _ = 2 * C * (1 + Cball) * (CK / r ^ 2) * ∫ w : Phase, f s w * shellInd a.1 (Cball * r) w.1 := by
        rw [tp_markLaw_integral_eq hf hs (fun w : Phase => shellInd a.1 (Cball * r) w.1)]
    _ ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) *
        (C * ((Cball * r) ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-c * ‖y‖))) :=
        mul_le_mul_of_nonneg_left hdens hKp0
    _ = 2 * C * (1 + Cball) * (CK / r ^ 2) *
        (C * (Cball * r) ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
          ∫ y : Pos, Real.exp (-c * ‖y‖)) := by ring

/-- The row constant of the shell estimates: `O(C_K r)` for the pair kernel. -/
noncomputable def shellD (C c Cball CK r : ℝ) : ℝ :=
  2 * C * (1 + Cball) * (CK / r ^ 2) *
    (C * (Cball * r) ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
      ∫ y : Pos, Real.exp (-c * ‖y‖))

theorem shell_row_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (a : Phase) :
    ∫ w, ‖pairScore f K s a w‖ ∂(markLaw f s) ≤ shellD C c Cball CK r :=
  shell_row_bound hf hb hr hCK hKb hKs hs a

theorem shell_meanA_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (a : Phase) :
    ‖tp_meanA f K s a‖ ≤ shellD C c Cball CK r := by
  unfold tp_meanA
  calc ‖∫ w, f s w * pairScore f K s a w‖ ≤ ∫ w, ‖f s w * pairScore f K s a w‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ w, ‖pairScore f K s a w‖ ∂(markLaw f s) := by
        rw [tp_markLaw_integral_eq hf hs (fun w => ‖pairScore f K s a w‖)]
        congr 1; funext w
        rw [norm_mul, Real.norm_of_nonneg (hf.positive s hs w).le]
    _ ≤ shellD C c Cball CK r := shell_row_bound' hf hb hr hCK hKb hKs hs a

theorem shell_meanM_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    ‖tp_meanM f K s‖ ≤ shellD C c Cball CK r := by
  unfold tp_meanM
  have hmass : ∫ a, f s a = 1 := (hf.probability s hs).2
  calc ‖∫ a, f s a * tp_meanA f K s a‖ ≤ ∫ a, ‖f s a * tp_meanA f K s a‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ a, f s a * ‖tp_meanA f K s a‖ := by
        congr 1; funext a
        rw [norm_mul, Real.norm_of_nonneg (hf.positive s hs a).le]
    _ ≤ ∫ a, f s a * shellD C c Cball CK r :=
        integral_mono_of_nonneg (ae_of_all _ fun a => mul_nonneg (hf.positive s hs a).le (norm_nonneg _))
          ((hf.probability s hs).1.mul_const _)
          (ae_of_all _ fun a => mul_le_mul_of_nonneg_left
            (shell_meanA_bound hf hb hr hCK hKb hKs hs a) (hf.positive s hs a).le)
    _ = shellD C c Cball CK r := by rw [integral_mul_const, hmass, one_mul]

/-- The centred pair score is bounded by the pair score plus three row constants. -/
theorem shell_centred_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (a b : Phase) :
    ‖centredScore f K s a b‖ ≤ ‖pairScore f K s a b‖ + 3 * shellD C c Cball CK r := by
  rw [tp_centredScore_eq_pieces hf hKodd hs a b]
  have h1 := shell_meanA_bound hf hb hr hCK hKb hKs hs a
  have h2 := shell_meanA_bound hf hb hr hCK hKb hKs hs b
  have h3 := shell_meanM_bound hf hb hr hCK hKb hKs hs
  have h4 := tp_four_norm (pairScore f K s a b) (tp_meanA f K s a) (tp_meanA f K s b)
    (tp_meanM f K s)
  linarith

/-- The visit integrand is integrable on `[0, τ]`. -/
theorem shell_visit_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X V : ℝ → E} {τ ρ r : ℝ} (hr : 0 ≤ r)
    (hX : ContinuousOn X (Icc 0 τ)) (hV : ContinuousOn V (Icc 0 τ)) :
    IntegrableOn (fun u => if ‖X u‖ ≤ ρ then min 1 (r + ‖V u‖) else 0) (Icc 0 τ) := by
  have hclosed : IsClosed (Icc (0:ℝ) τ ∩ (fun u => ‖X u‖) ⁻¹' Iic ρ) :=
    hX.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hh : ContinuousOn (fun u => min 1 (r + ‖V u‖)) (Icc 0 τ) :=
    (show Continuous (fun x : ℝ => min 1 (r + x)) by fun_prop).comp_continuousOn hV.norm
  have hmeas := (hh.aestronglyMeasurable (μ := volume) measurableSet_Icc).indicator
    hclosed.measurableSet
  have hI : Integrable ((Icc (0:ℝ) τ ∩ (fun u => ‖X u‖) ⁻¹' Iic ρ).indicator
      (fun u => min 1 (r + ‖V u‖))) (volume.restrict (Icc 0 τ)) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) hmeas (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Icc (0:ℝ) τ ∩ (fun u => ‖X u‖) ⁻¹' Iic ρ
    · rw [indicator_of_mem hu, Real.norm_of_nonneg (le_min zero_le_one (add_nonneg hr (norm_nonneg _)))]
      exact min_le_left _ _
    · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
  refine hI.congr ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_))
  by_cases hc : ‖X u‖ ≤ ρ
  · have hm : u ∈ Icc (0:ℝ) τ ∩ (fun u => ‖X u‖) ⁻¹' Iic ρ := ⟨hu, hc⟩
    simp only [indicator_of_mem hm, if_pos hc]
  · have hm : u ∉ Icc (0:ℝ) τ ∩ (fun u => ‖X u‖) ⁻¹' Iic ρ := fun h => hc h.2
    simp only [indicator_of_notMem hm, if_neg hc]

/-- Flow continuity along the window `[t, t+τ]`, for a fixed starting point. -/
theorem shell_flow_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (ht : t ∈ paddedWindow T pad)
    (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z : Phase) :
    ContinuousOn (fun u => φ (t + u) t z) (Icc 0 τ) := by
  have hcl : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
    (f := fun u : ℝ => (t + u, t, z)) (s := Icc 0 τ) hflow.joint_continuous
    (Continuous.continuousOn (by fun_prop)) (fun u hu => ⟨hcl u hu, ht, Set.mem_univ _⟩)

/-- Time integral of the pair score along two characteristics, from the visit bound. -/
theorem shell_pair_time_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {Cball CK r Cvis : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (z z' : Phase)
    (hVis : ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) ≤ Cvis * r) :
    ∫ u in Icc 0 τ, ‖pairScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) := by
  have hcl : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hzc := shell_flow_cont hflow ht hcov z
  have hzc' := shell_flow_cont hflow ht hcov z'
  have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 τ) :=
    ((continuous_fst.comp_continuousOn hzc).sub (continuous_fst.comp_continuousOn hzc'))
  have hV : ContinuousOn (fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2) (Icc 0 τ) :=
    ((continuous_snd.comp_continuousOn hzc).sub (continuous_snd.comp_continuousOn hzc'))
  have hInt := (shell_visit_integrable (ρ := Cball * r) (r := r) hr.le hX hV).const_mul
    (2 * C * (1 + Cball) * (CK / r ^ 2))
  have hpt : ∀ u ∈ Icc (0:ℝ) τ, ‖pairScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) :=
    fun u hu => shell_pair_bound hf hb hr hCK hKb hKs (hcl u hu) _ _
  calc ∫ u in Icc 0 τ, ‖pairScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ ∫ u in Icc 0 τ, 2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hInt
          ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hpt u hu))
    _ = 2 * C * (1 + Cball) * (CK / r ^ 2) * ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) := integral_const_mul _ _
    _ ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) :=
        mul_le_mul_of_nonneg_left hVis (by
          have := hf.C_pos.le
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) (by linarith))
            (div_nonneg hCK (sq_nonneg r)))

/-- Pointwise bound of the centred score by the visit integrand and three row constants. -/
theorem shell_centred_pt {T pad C c Cball CK r : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (x y : Phase) :
    ‖centredScore f K s x y‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖x.1 - y.1‖ ≤ Cball * r then min 1 (r + ‖x.2 - y.2‖) else 0) +
      3 * shellD C c Cball CK r := by
  have h1 := shell_centred_bound hf hb hr hCK hKodd hKb hKs hs x y
  have h2 := shell_pair_bound hf hb hr hCK hKb hKs hs x y
  linarith

/-- Sup bound of a weighted time integral of the centred score, with weights bounded by one. -/
theorem shell_Q_sup {T pad C c Cball CK r τ Cvis : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z z' : Phase)
    (hVis : ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) ≤ Cvis * r)
    {w : ℝ → ℝ} (hw : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    ‖∫ u in Icc 0 τ, w u * centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * shellD C c Cball CK r * τ := by
  have hcl : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hzc := shell_flow_cont hflow ht hcov z
  have hzc' := shell_flow_cont hflow ht hcov z'
  have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 τ) :=
    ((continuous_fst.comp_continuousOn hzc).sub (continuous_fst.comp_continuousOn hzc'))
  have hV : ContinuousOn (fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2) (Icc 0 τ) :=
    ((continuous_snd.comp_continuousOn hzc).sub (continuous_snd.comp_continuousOn hzc'))
  have hI := shell_visit_integrable (ρ := Cball * r) (r := r) hr.le hX hV
  have hKp0 : 0 ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hf.C_pos.le) (by linarith))
      (div_nonneg hCK (sq_nonneg r))
  have hUp : IntegrableOn (fun u => 2 * C * (1 + Cball) * (CK / r ^ 2) *
      (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
      3 * shellD C c Cball CK r) (Icc 0 τ) :=
    (hI.const_mul _).add integrableOn_const
  have hbound : ∀ u ∈ Icc (0:ℝ) τ, ‖w u * centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
      3 * shellD C c Cball CK r := by
    intro u hu
    rw [norm_mul]
    have hc := shell_centred_pt hf hb hr hCK hKodd hKb hKs (hcl u hu) (φ (t+u) t z) (φ (t+u) t z')
    have hwb : ‖w u‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hw u hu
    have hn : 0 ≤ ‖centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ := norm_nonneg _
    calc ‖w u‖ * ‖centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
        ≤ 1 * ‖centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ :=
          mul_le_mul_of_nonneg_right hwb hn
      _ ≤ _ := by rw [one_mul]; exact hc
  have hvol : volume.real (Icc (0:ℝ) τ) = τ := by
    rw [Real.volume_real_Icc, sub_zero, max_eq_left hτ.le]
  calc ‖∫ u in Icc 0 τ, w u * centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ ∫ u in Icc 0 τ, ‖w u * centredScore f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Icc 0 τ, (2 * C * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
        3 * shellD C c Cball CK r) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hUp
          ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hbound u hu))
    _ = 2 * C * (1 + Cball) * (CK / r ^ 2) *
          (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
            min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0)) +
        3 * shellD C c Cball CK r * τ := by
        rw [integral_add (hI.const_mul _) integrableOn_const, integral_const_mul, setIntegral_const,
          hvol, smul_eq_mul]
        ring
    _ ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * shellD C c Cball CK r * τ := by
        have := mul_le_mul_of_nonneg_left hVis hKp0
        linarith

/-- The clamped centred kernel on `Phase × ℝ`; it is continuous and equals the time integrand
on `[0, τ]`. -/
noncomputable def shellFc (f : ℝ → Phase → ℝ) (K : Pos → Pos) (φ : ℝ → ℝ → Phase → Phase)
    (t τ : ℝ) (z : Phase) (p : Phase × ℝ) : ℝ :=
  centredScore f K (t + tpClamp τ p.2) (φ (t + tpClamp τ p.2) t z) (φ (t + tpClamp τ p.2) t p.1)

theorem shellFc_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ) (ht : t ∈ paddedWindow T pad)
    (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z : Phase) :
    Continuous (fun p : Phase × ℝ => shellFc f K φ t τ z p) := by
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hphi' : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t q.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, q.1)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphiz : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t z) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, z)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_const)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hcent := tp_centredScore_jointCont hf hKc hKodd hKb hM0
  have hJ : ContinuousOn (fun q : Phase × ℝ => shellFc f K φ t τ z q) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t z,
        φ (t + tpClamp τ q.2) t q.1)) (s := univ) hcent
      (ContinuousOn.prodMk
        ((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).continuousOn)
        (ContinuousOn.prodMk hphiz hphi'))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  exact continuousOn_univ.mp hJ

/-- Transported row bound for the centred score at one time: the `μ_t`-integral over the second
argument (pushed to time `s`) is at most `4 shellD`. -/
theorem shell_centred_row {T pad C c Cball CK r : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hmap : (markLaw f t).map (φ s t) = markLaw f s) (z : Phase) :
    ∫ z', ‖centredScore f K s (φ s t z) (φ s t z')‖ ∂(markLaw f t) ≤ 4 * shellD C c Cball CK r := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  haveI : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hs).1
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hφc : Continuous (fun z' : Phase => φ s t z') := tp_phi_continuous hflow hs ht
  have hcent := tp_centredScore_jointCont hf hKc hKodd hKb hM0
  have hgc : Continuous (fun w : Phase => ‖centredScore f K s (φ s t z) w‖) := by
    have h := ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun w : Phase => (s, φ s t z, w)) (s := univ) hcent
      (Continuous.continuousOn (by fun_prop)) (fun w _ => ⟨hs, Set.mem_univ _, Set.mem_univ _⟩)
    exact (continuousOn_univ.mp h).norm
  have htr : ∫ z', ‖centredScore f K s (φ s t z) (φ s t z')‖ ∂(markLaw f t) =
      ∫ w, ‖centredScore f K s (φ s t z) w‖ ∂(markLaw f s) := by
    rw [← hmap, integral_map hφc.aemeasurable hgc.aestronglyMeasurable]
  rw [htr]
  have hpair : Integrable (fun w : Phase => ‖pairScore f K s (φ s t z) w‖) (markLaw f s) := by
    have hpc : Continuous (fun w : Phase => ‖pairScore f K s (φ s t z) w‖) :=
      (tp_pairScore_continuous_second hf hKc hs (φ s t z)).norm
    refine Integrable.mono' (integrable_const (2 * C * (1 + Cball) * (CK / r ^ 2)))
      hpc.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h := shell_pair_bound hf hb hr hCK hKb hKs hs (φ s t z) w
    have hite : (if ‖(φ s t z).1 - w.1‖ ≤ Cball * r then min 1 (r + ‖(φ s t z).2 - w.2‖) else 0) ≤ 1 := by
      split_ifs
      · exact min_le_left _ _
      · exact zero_le_one
    have hK0 : 0 ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) := by
      have := hf.C_pos.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)) hM0
    calc ‖pairScore f K s (φ s t z) w‖ ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) *
          (if ‖(φ s t z).1 - w.1‖ ≤ Cball * r then min 1 (r + ‖(φ s t z).2 - w.2‖) else 0) := h
      _ ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) * 1 := mul_le_mul_of_nonneg_left hite hK0
      _ = 2 * C * (1 + Cball) * (CK / r ^ 2) := mul_one _
  calc ∫ w, ‖centredScore f K s (φ s t z) w‖ ∂(markLaw f s)
      ≤ ∫ w, (‖pairScore f K s (φ s t z) w‖ + 3 * shellD C c Cball CK r) ∂(markLaw f s) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _)
          (hpair.add (integrable_const _))
          (ae_of_all _ fun w => shell_centred_bound hf hb hr hCK hKodd hKb hKs hs _ w)
    _ = ∫ w, ‖pairScore f K s (φ s t z) w‖ ∂(markLaw f s) + 3 * shellD C c Cball CK r := by
        rw [integral_add hpair (integrable_const _)]
        simp
    _ ≤ 4 * shellD C c Cball CK r := by
        have := shell_row_bound' hf hb hr hCK hKb hKs hs (φ s t z)
        linarith

/-- The constant with `shellD C c Cball CK r = shellK2 C c Cball CK * r` for `r > 0`. -/
noncomputable def shellK2 (C c Cball CK : ℝ) : ℝ :=
  2 * C ^ 2 * (1 + Cball) * CK * Cball ^ 3 * volume.real (Metric.ball (0:Pos) 1) *
    ∫ y : Pos, Real.exp (-c * ‖y‖)

theorem shellK2_nonneg {C c Cball CK : ℝ} (hb : 0 ≤ Cball) (hCK : 0 ≤ CK) :
    0 ≤ shellK2 C c Cball CK := by
  have h1 : 0 ≤ 1 + Cball := by linarith
  unfold shellK2
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) (sq_nonneg C)) h1) hCK) (pow_nonneg hb 3)) measureReal_nonneg)
    (integral_nonneg fun y => (Real.exp_pos _).le)

theorem shellD_eq {C c Cball CK r : ℝ} (hr : 0 < r) :
    shellD C c Cball CK r = shellK2 C c Cball CK * r := by
  unfold shellD shellK2
  field_simp

/-- Row bound for a weighted time integral of the centred score, at a fixed first point. -/
theorem shell_row_generic {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (z : Phase) {w : ℝ → ℝ} (hwc : Continuous w) (hw : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖
      ∂(markLaw f t) ≤ τ * (4 * shellD C c Cball CK r) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) τ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hC : 0 ≤ C := hf.C_pos.le
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hK0 : 0 ≤ 2 * C * (1 + Cball) * (CK / r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (by linarith)) hM0
  have hHb : ∀ q : Phase × ℝ, ‖shellFc f K φ t τ z q‖ ≤
      2 * C * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * shellD C c Cball CK r := by
    intro q
    have h := shell_centred_pt hf hb hr hCK hKodd hKb hKs (hcl q.2)
      (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)
    have hite : (if ‖(φ (t + tpClamp τ q.2) t z).1 - (φ (t + tpClamp τ q.2) t q.1).1‖ ≤ Cball * r
        then min 1 (r + ‖(φ (t + tpClamp τ q.2) t z).2 - (φ (t + tpClamp τ q.2) t q.1).2‖)
        else 0) ≤ 1 := by
      split_ifs
      · exact min_le_left _ _
      · exact zero_le_one
    unfold shellFc
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hite hK0
    linarith
  have hcont : Continuous (fun q : Phase × ℝ => ‖shellFc f K φ t τ z q‖) :=
    (shellFc_continuous hf hKc hKodd hKb hM0 hflow hτ ht hcov z).norm
  have hint : Integrable (fun q : Phase × ℝ => ‖shellFc f K φ t τ z q‖)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    Integrable.mono' (integrable_const _) hcont.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [norm_norm]; exact hHb q)
  have hfc : ∀ (z' : Phase) (u : ℝ), u ∈ Icc (0:ℝ) τ →
      shellFc f K φ t τ z (z', u) = centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
    intro z' u hu
    dsimp only [shellFc]
    rw [tpClamp_of_mem hu]
  have hstep3 : ∀ z' : Phase,
      ‖∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ ≤
        ∫ u in Icc (0:ℝ) τ, ‖shellFc f K φ t τ z (z', u)‖ := by
    intro z'
    have hcu : Continuous (fun u : ℝ => ‖shellFc f K φ t τ z (z', u)‖) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    refine norm_integral_le_of_norm_le hcu.integrableOn_Icc ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_)
    rw [hfc z' u hu, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hw u hu)
  have hstep4 : ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z')‖ ∂(markLaw f t) ≤
      ∫ z', (∫ u in Icc (0:ℝ) τ, ‖shellFc f K φ t τ z (z', u)‖) ∂(markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) hint.integral_prod_left
      (ae_of_all _ hstep3)
  have hswap : ∫ z', (∫ u in Icc (0:ℝ) τ, ‖shellFc f K φ t τ z (z', u)‖) ∂(markLaw f t) =
      ∫ u in Icc (0:ℝ) τ, (∫ z', ‖shellFc f K φ t τ z (z', u)‖ ∂(markLaw f t)) :=
    integral_integral_swap hint
  have hstep5 : ∀ u ∈ Icc (0:ℝ) τ,
      ∫ z', ‖shellFc f K φ t τ z (z', u)‖ ∂(markLaw f t) ≤ 4 * shellD C c Cball CK r := by
    intro u hu
    have hsW : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h := shell_centred_row hf hb hr hCK hKc hKodd hKb hKs hflow ht hsW (hmap (t + u) hsW) z
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    dsimp only
    rw [hfc z' u hu]
  have hstep6 : ∫ u in Icc (0:ℝ) τ, (∫ z', ‖shellFc f K φ t τ z (z', u)‖ ∂(markLaw f t)) ≤
      ∫ u in Icc (0:ℝ) τ, 4 * shellD C c Cball CK r :=
    integral_mono_of_nonneg (ae_of_all _ fun u => integral_nonneg fun z' => norm_nonneg _)
      (integrable_const _)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hstep5 u hu))
  have hvol : ∫ u in Icc (0:ℝ) τ, 4 * shellD C c Cball CK r = τ * (4 * shellD C c Cball CK r) := by
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hτ.le, smul_eq_mul]
  calc ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
        (φ (t + u) t z')‖ ∂(markLaw f t)
      ≤ ∫ z', (∫ u in Icc (0:ℝ) τ, ‖shellFc f K φ t τ z (z', u)‖) ∂(markLaw f t) := hstep4
    _ = ∫ u in Icc (0:ℝ) τ, (∫ z', ‖shellFc f K φ t τ z (z', u)‖ ∂(markLaw f t)) := hswap
    _ ≤ ∫ u in Icc (0:ℝ) τ, 4 * shellD C c Cball CK r := hstep6
    _ = τ * (4 * shellD C c Cball CK r) := hvol

/-- Final shell estimates for one weight `w` bounded by one, with explicit constant
`2|C|(1+Cball)CK Cvis + 7 shellK2 + 1`. -/
theorem shell_final {T pad C c Cball CK Cvis τ r t : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hb : 0 < Cball) (hCK : 0 < CK) (hCvis : 0 < Cvis)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrτ : r ≤ τ)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2)
    (hV : ∀ z z' : Phase, (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ Cball * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (N : ℕ) :
    ∀ w : ℝ → ℝ, Continuous w → (∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) →
      (∀ z z' : Phase, |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ≤
          (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) * charge N / r) ∧
      (∀ z : Phase, Integrable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) (markLaw f t) ∧
        ∫ z', |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ∂(markLaw f t) ≤
          (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) * charge N * τ * r) := by
  intro w hwc hw
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hC : 0 ≤ C := hf.C_pos.le
  have hch : 0 ≤ charge N := by unfold charge; positivity
  have hK2 : 0 ≤ shellK2 C c Cball CK := shellK2_nonneg hb.le hCK.le
  have hSD : shellD C c Cball CK r = shellK2 C c Cball CK * r := shellD_eq hr
  have h1 : 0 ≤ 1 + Cball := by linarith
  have hr1 : r ≤ 1 := hrτ.trans hτ1
  have hr2 : r ^ 2 * τ ≤ 1 := by nlinarith
  have hnn : 0 ≤ 2 * (1 + Cball) * CK * Cvis :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hCK.le) hCvis.le
  have hkc0 : 0 ≤ 2 * |C| * (1 + Cball) * CK * Cvis :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) h1) hCK.le)
      hCvis.le
  have hCabs : 2 * C * (1 + Cball) * CK * Cvis ≤ 2 * |C| * (1 + Cball) * CK * Cvis := by
    calc 2 * C * (1 + Cball) * CK * Cvis = C * (2 * (1 + Cball) * CK * Cvis) := by ring
      _ ≤ |C| * (2 * (1 + Cball) * CK * Cvis) := mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ = 2 * |C| * (1 + Cball) * CK * Cvis := by ring
  have hsup : ∀ z z' : Phase, |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ≤
      (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) * charge N / r := by
    intro z z'
    have hX := shell_Q_sup hf hb.le hr hCK.le hKodd hKb hKs hflow hτ ht hcov z z' (hV z z') hw
    rw [Real.norm_eq_abs] at hX
    have hXr : (2 * C * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * shellD C c Cball CK r * τ) * r
        = 2 * C * (1 + Cball) * CK * Cvis + 3 * shellK2 C c Cball CK * (r ^ 2 * τ) := by
      rw [hSD]; field_simp
    have h3 : shellK2 C c Cball CK * (r ^ 2 * τ) ≤ shellK2 C c Cball CK * 1 :=
      mul_le_mul_of_nonneg_left hr2 hK2
    have h4 := mul_le_mul_of_nonneg_right hX hr.le
    have hbnd : |∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')|
        ≤ (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) / r := by
      rw [le_div_iff₀ hr]
      linarith
    rw [abs_mul, abs_of_nonneg hch]
    calc charge N * |∫ u in Icc (0:ℝ) τ, w u * centredScore f K (t + u) (φ (t + u) t z)
          (φ (t + u) t z')|
        ≤ charge N * ((2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) / r) :=
          mul_le_mul_of_nonneg_left hbnd hch
      _ = (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) * charge N / r := by
          ring
  have hmeas : Measurable (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ, w u *
      centredScore f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) :=
    tp_prim_measurable hf hKc hKodd hKb (div_nonneg hCK.le (sq_nonneg r)) hflow hτ ht hcov hwc
  have hQm : ∀ z : Phase, Measurable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) := fun z =>
    continuous_abs.measurable.comp
      ((hmeas.comp (measurable_const.prodMk measurable_id)).const_mul (charge N))
  have hint : ∀ z : Phase, Integrable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) (markLaw f t) := fun z =>
    Integrable.mono' (integrable_const _) (hQm z).aestronglyMeasurable
      (ae_of_all _ fun z' => by simp only [Real.norm_eq_abs, abs_abs]; exact hsup z z')
  have hrow : ∀ z : Phase, ∫ z', |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ∂(markLaw f t) ≤
      (2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1) * charge N * τ * r := by
    intro z
    have hfun : (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
        centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) =
        fun z' : Phase => charge N * ‖∫ u in Icc (0:ℝ) τ, w u *
          centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ := by
      funext z'
      rw [abs_mul, abs_of_nonneg hch, Real.norm_eq_abs]
    rw [hfun, integral_const_mul]
    have hR := shell_row_generic hf hb.le hr hCK.le hKc hKodd hKb hKs hflow hτ ht hcov
      (fun s hs => hmap s hs) z hwc hw
    have hR' := mul_le_mul_of_nonneg_left hR hch
    rw [hSD] at hR'
    have hd : 0 ≤ charge N * τ * r * ((2 * |C| * (1 + Cball) * CK * Cvis + 7 * shellK2 C c Cball CK + 1)
        - 4 * shellK2 C c Cball CK) :=
      mul_nonneg (mul_nonneg (mul_nonneg hch hτ.le) hr.le) (by linarith)
    nlinarith [hd, hR']
  exact ⟨hsup, fun z => ⟨hint z, hrow z⟩⟩

end RepulsiveChaos
