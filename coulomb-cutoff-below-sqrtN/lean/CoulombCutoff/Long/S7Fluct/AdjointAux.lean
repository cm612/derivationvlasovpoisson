module

public import CoulombCutoff.Long.S7Fluct.AdjointMild
public import CoulombCutoff.Long.S7Fluct.AdjointCurrent
public import CoulombCutoff.Long.S2Law.VPBoundsLong

/-!
# The inputs of the adjoint equation for rev3 data (rev3 §7, B.7.1 support)

Support for `adjoint_bounds` and `adjoint_unique` (rev3 L2188-2206, R3.7.1; node B.7.1): for a datum
of `eq:data` (`IsLongDatum`), every classical solution `f` with `f 0 = f_in` and every family `χ` of
its characteristics satisfy `AdjointInput` with constants depending on `ω, T` and the datum only
(`adjointInput_long`). The facts come from `vp_bounds_long` (R3.2.1) and `vpLong_zeroth_order`
(`f_r ≲ ⟨v⟩^{-n}`, the "bounded spatial density"):
* `char_c2`, field bound: `VPBoundsLong.flow_bounds`, `VPBoundsLong.field_le`;
* `char_init`: `characteristic_fderiv_continuousOn_initial_long` (port of the A.S5.9 proof);
* `src_sub`, `src_cont`: `adjointSource_sub_of_decay`, `adjointSource_continuousOn_of_decay` (ports
  of A.S5.9 with the decay `f_r ≤ D ⟨v⟩^{-n}` in place of `f_r ≤ C e^{-c'|v|}`);
* `src_c2`: `adjointSource_C2b_long` (Poisson estimates, rev3 L2194-2200, from
  `sourceWeight_C2b` in `AdjointCurrent.lean`);
* `src_abs`: from the kernel form `A_r[b](x) = ∫ k_r(x, z') b_r(z') dz'`,
  `k_r(x, ·) = -⟨K(· - x), ∇_w f_r⟩` (`adjointKernel`, integration by parts in `w`,
  `adjointSource_eq_kernel_long`) and `∫ |k_r(x, ·)| ≤ C₀` (`adjointKernel_integrable_long`).

Differs from the paper: none in substance.

Main declarations: `adjointKernel`, `adjointSource_C2b_long`, `adjointKernel_integrable_long`,
`adjointSource_eq_kernel_long`, `adjointSource_abs_le_long`, `adjointInput_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The signed kernel of the source after integration by parts in `w` (rev3 L2193-2194, L2258-2263;
B.7.1/B.7.4 helper): `k_r(x, z') = -⟨K(z'_x - x), ∇_w f_r(z')⟩`. -/
noncomputable def adjointKernel (ω : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (x : Pos) (z' : Phase) : ℝ :=
  -inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ (f r) z'))

/-- Velocity decay of the solution on `[-1, T+1]` (`vpLong_zeroth_order`, eq:weight; B.7.1
helper): `f_r(x, v) ≤ D ⟨v⟩^{-n}`. -/
theorem decay_long {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ}
    {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase, f r z ≤ D * angleBr z.2 ^ (-n) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨Cf, K₀, _, hCf, hK₀, _, hz⟩ := vpLong_zeroth_order hω' hT hD CE
  refine ⟨Cf * K₀, by positivity, fun f hf h0 r hr z => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hr' : r ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨-, h1, h2, -⟩ := hz f χ hf h0 hχ (hCE f hf h0) r hr'
  have h3 := h2 z.1 z.2
  calc f r z ≤ Cf * W (χ 0 r z) := h1 z
    _ ≤ Cf * (K₀ * angleBr z.2 ^ (-n)) := mul_le_mul_of_nonneg_left h3 hCf
    _ = Cf * K₀ * angleBr z.2 ^ (-n) := by ring

/-- Uniform bound `∫ ‖K(z'.1 - x)‖ g(z') dz' ≤ 4π|ω| D ∫⟨v⟩^{-n} + |ω| ∫ g` for
`0 ≤ g ≤ D ⟨v⟩^{-n}` integrable, `n > 3` (near/far split at radius one; B.7.1 helper). -/
theorem integral_norm_coulombKernel_mul_le_of_decay {ω n D : ℝ} (hn : 3 < n) {g : Phase → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgi : Integrable g) (hgle : ∀ z, g z ≤ D * angleBr z.2 ^ (-n))
    (x : Pos) :
    ∫ z' : Phase, ‖coulombKernel ω (z'.1 - x)‖ * g z' ≤
      4 * Real.pi * |ω| * (D * ∫ v : Pos, angleBr v ^ (-n)) + |ω| * ∫ z, g z := by
  have hnearI : ∫ y : Pos, ‖coulombKernel ω (y - x)‖ * (Metric.ball x 1).indicator 1 y =
      4 * Real.pi * |ω| := by
    rw [← mul_one (4 * Real.pi * |ω|), ← aux_near_integral ω one_pos x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]
  have hprod : Integrable (fun z' : Phase =>
      (‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1) *
        (D * angleBr z'.2 ^ (-n))) :=
    (integrable_norm_coulombKernel_near ω x).mul_prod
      ((vpLong_integrable_angleBr_rpow_neg hn).const_mul D)
  calc ∫ z' : Phase, ‖coulombKernel ω (z'.1 - x)‖ * g z'
      ≤ ∫ z' : Phase, ((‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1) *
          (D * angleBr z'.2 ^ (-n)) + |ω| * g z') :=
        integral_mono (integrable_norm_coulombKernel_mul_of_decay hn hg0 hgi hgle x)
          (hprod.add (hgi.const_mul |ω|)) fun z' => norm_coulombKernel_mul_le_split hg0 hgle x z'
    _ = (∫ y : Pos, ‖coulombKernel ω (y - x)‖ * (Metric.ball x 1).indicator 1 y) *
          (∫ v : Pos, D * angleBr v ^ (-n)) + |ω| * ∫ z, g z := by
        rw [integral_add hprod (hgi.const_mul |ω|), integral_const_mul]
        congr 1
        exact integral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
          (fun y : Pos => ‖coulombKernel ω (y - x)‖ * (Metric.ball x 1).indicator 1 y)
          (fun v : Pos => D * angleBr v ^ (-n))
    _ = _ := by rw [hnearI, integral_const_mul]

/-- The integrand of `adjointSource` is integrable for a bounded measurable test field and
`0 ≤ g ≤ D ⟨v⟩^{-n}` (B.7.1 helper). -/
theorem integrable_adjointSource_integrand_of_decay {ω n D : ℝ} (hn : 3 < n) {g : Phase → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgi : Integrable g) (hgle : ∀ z, g z ≤ D * angleBr z.2 ^ (-n))
    (x : Pos) {ψ : Phase → Pos} {Λ : ℝ} (hψm : AEStronglyMeasurable ψ) (hψ : ∀ z, ‖ψ z‖ ≤ Λ) :
    Integrable (fun z' : Phase => inner ℝ (coulombKernel ω (z'.1 - x)) (ψ z') * g z') := by
  refine Integrable.mono'
    ((integrable_norm_coulombKernel_mul_of_decay (ω := ω) hn hg0 hgi hgle x).const_mul Λ) ?_ ?_
  · exact ((((measurable_coulombKernel ω).comp (measurable_fst.sub_const x)).aestronglyMeasurable).inner
      hψm).mul hgi.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z' => ?_
    have hf0 : 0 ≤ g z' := hg0 z'
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
    calc |inner ℝ (coulombKernel ω (z'.1 - x)) (ψ z')| * g z'
        ≤ (‖coulombKernel ω (z'.1 - x)‖ * Λ) * g z' := by
          refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hf0
          exact mul_le_mul_of_nonneg_left (hψ z') (norm_nonneg _)
      _ = Λ * (‖coulombKernel ω (z'.1 - x)‖ * g z') := by ring

/-- `f_r` is continuous (B.7.1 helper). -/
theorem IsClassicalVPSolution.continuous_slice {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (r : ℝ) : Continuous (f r) :=
  hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)

/-- Linearity of the source under the decay of `f_r` (port of `adjointSource_sub`; B.7.1
helper). -/
theorem adjointSource_sub_of_decay {ω n D : ℝ} (hn : 3 < n) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {r : ℝ} (hdec : ∀ z, f r z ≤ D * angleBr z.2 ^ (-n))
    {b b' : ℝ → Phase → ℝ} {Λ : ℝ} (hb : IsC2Bounded Λ (b r)) (hb' : IsC2Bounded Λ (b' r)) :
    adjointSource ω f (b - b') r = adjointSource ω f b r - adjointSource ω f b' r := by
  have hd : ∀ z, DifferentiableAt ℝ (b r) z := fun z => hb.1.differentiable (by norm_num) z
  have hd' : ∀ z, DifferentiableAt ℝ (b' r) z := fun z => hb'.1.differentiable (by norm_num) z
  funext x
  simp only [adjointSource, Pi.sub_apply]
  rw [← integral_sub
    (integrable_adjointSource_integrand_of_decay hn (hf.nonneg r) (hf.integrable r) hdec x
      (continuous_vGrad_of_contDiff hb.1).aestronglyMeasurable (norm_vGrad_le_of_isC2Bounded hb))
    (integrable_adjointSource_integrand_of_decay hn (hf.nonneg r) (hf.integrable r) hdec x
      (continuous_vGrad_of_contDiff hb'.1).aestronglyMeasurable
      (norm_vGrad_le_of_isC2Bounded hb'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
  simp only
  rw [vGrad_sub_apply (hd z') (hd' z'), inner_sub_right, sub_mul]

/-- Time continuity of the source under the decay of `f_r` (port of `adjointSource_continuousOn`;
B.7.1 helper). -/
theorem adjointSource_continuousOn_of_decay {ω T n D : ℝ} (hω : ω = 1 ∨ ω = -1) (hT : 0 < T)
    (hn : 3 < n) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hdec : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, f r z ≤ D * angleBr z.2 ^ (-n))
    {b : ℝ → Phase → ℝ} {Λ : ℝ} (hb : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded Λ (b r))
    (hcont : ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hω' := hω
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hT1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨le_rfl, by linarith⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans ((hb (-1) hT1).2 0 (by norm_num) 0)
  have hfj : Continuous (fun p : ℝ × Phase => f p.1 p.2) := hf.contDiff.continuous
  have hχc := IsVlasovCharacteristic.continuous hω' hf hχ
  set S : Set (ℝ × Pos) := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ with hS
  set θ := adjointCutoff with hθ
  set Nf : ℝ × Pos → Phase → ℝ := fun p z' => θ z'.1 *
    (inner ℝ (coulombKernel ω z'.1) (vGrad b p.1 (z'.1 + p.2, z'.2)) *
      f p.1 (z'.1 + p.2, z'.2)) with hNf
  set Ff : ℝ × Pos → Phase → ℝ := fun p z =>
    inner ℝ ((1 - θ ((χ p.1 0 z).1 - p.2)) • coulombKernel ω ((χ p.1 0 z).1 - p.2))
      (vGrad b p.1 (χ p.1 0 z)) * f 0 z with hFf
  have hsplit : ∀ p ∈ S, adjointSource ω f b p.1 p.2 = (∫ z', Nf p z') + ∫ z, Ff p z := by
    rintro ⟨r, x⟩ ⟨hr, -⟩
    have hψm := (continuous_vGrad_of_contDiff (hb r hr).1).aestronglyMeasurable (μ := volume)
    have hint := integrable_adjointSource_integrand_of_decay (ω := ω) hn (hf.nonneg r)
      (hf.integrable r) (hdec r hr) x hψm (norm_vGrad_le_of_isC2Bounded (hb r hr))
    set F : Phase → ℝ := fun z' =>
      inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b r z') * f r z' with hF
    have hθm : AEStronglyMeasurable (fun z' : Phase => θ (z'.1 - x)) :=
      (continuous_adjointCutoff.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable
    have hθm' : AEStronglyMeasurable (fun z' : Phase => 1 - θ (z'.1 - x)) :=
      aestronglyMeasurable_const.sub hθm
    have hint1 : Integrable (fun z' => θ (z'.1 - x) * F z') :=
      hint.bdd_mul (c := 1) hθm (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (adjointCutoff_nonneg _)]
        exact adjointCutoff_le_one _)
    have hint2 : Integrable (fun z' => (1 - θ (z'.1 - x)) * F z') :=
      hint.bdd_mul (c := 1) hθm' (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (adjointCutoff_le_one _))]
        linarith [adjointCutoff_nonneg (z'.1 - x)])
    have e1 : adjointSource ω f b r x =
        (∫ z', θ (z'.1 - x) * F z') + ∫ z', (1 - θ (z'.1 - x)) * F z' := by
      rw [← integral_add hint1 hint2]
      unfold adjointSource
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      simp only [hF]
      ring
    have e2 : (∫ z', θ (z'.1 - x) * F z') = ∫ z', Nf (r, x) z' := by
      have : (volume : Measure Phase).IsAddRightInvariant :=
        inferInstanceAs (Measure.prod volume volume).IsAddRightInvariant
      rw [← integral_add_right_eq_self (μ := volume)
        (fun z' : Phase => θ (z'.1 - x) * F z') ((x, 0) : Phase)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      have hz : z' + ((x, 0) : Phase) = (z'.1 + x, z'.2) := Prod.ext rfl (add_zero _)
      simp [hF, hNf, hz]
    have e3 : (∫ z', (1 - θ (z'.1 - x)) * F z') = ∫ z, Ff (r, x) z := by
      have hmp := hχ.measurePreserving_of_classical hω' hf r 0
      rw [← hmp.integral_comp (measurableEmbedding_characteristic hω' hf hχ r 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hF, hFf]
      rw [vpSolution_comp_characteristic hω' hf hχ r 0 z, real_inner_smul_left]
      ring
    rw [e1, e2, e3]
  have hN : ContinuousOn (fun p => ∫ z', Nf p z') S := by
    refine continuousOn_of_dominated (bound := fun z' : Phase =>
      (Λ * (‖coulombKernel ω z'.1‖ * (Metric.ball (0 : Pos) 2).indicator 1 z'.1)) *
        (D * angleBr z'.2 ^ (-n))) ?_ ?_ ?_ ?_
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      have hψ := continuous_vGrad_of_contDiff (hb r hr).1
      have hfr := hf.continuous_slice r
      exact (continuous_adjointCutoff.comp continuous_fst).aestronglyMeasurable.mul
        ((((measurable_coulombKernel ω).comp measurable_fst).aestronglyMeasurable.inner
          (hψ.comp (by fun_prop)).aestronglyMeasurable).mul
          (hfr.comp (by fun_prop)).aestronglyMeasurable)
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      refine Filter.Eventually.of_forall fun z' => ?_
      have hf0 : 0 ≤ f r (z'.1 + x, z'.2) := hf.nonneg _ _
      have hdc : f r (z'.1 + x, z'.2) ≤ D * angleBr z'.2 ^ (-n) := hdec r hr _
      have hψ := norm_vGrad_le_of_isC2Bounded (hb r hr) (z'.1 + x, z'.2)
      have hθ0 := adjointCutoff_nonneg z'.1
      have hcut := adjointCutoff_mul_norm_le ω z'.1
      have hD0 : 0 ≤ D * angleBr z'.2 ^ (-n) := hf0.trans hdc
      simp only [hNf]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hθ0, abs_of_nonneg hf0]
      have hin : |inner ℝ (coulombKernel ω z'.1) (vGrad b r (z'.1 + x, z'.2))| ≤
          ‖coulombKernel ω z'.1‖ * Λ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
      calc θ z'.1 * (|inner ℝ (coulombKernel ω z'.1) (vGrad b r (z'.1 + x, z'.2))| *
            f r (z'.1 + x, z'.2))
          ≤ θ z'.1 * ((‖coulombKernel ω z'.1‖ * Λ) * (D * angleBr z'.2 ^ (-n))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul hin hdc hf0 (by positivity)) hθ0
        _ = Λ * (θ z'.1 * ‖coulombKernel ω z'.1‖) * (D * angleBr z'.2 ^ (-n)) := by ring
        _ ≤ _ := by gcongr
    · exact ((integrable_norm_coulombKernel_ball_two ω).const_mul Λ).mul_prod
        ((vpLong_integrable_angleBr_rpow_neg hn).const_mul D)
    · refine Filter.Eventually.of_forall fun z' => ?_
      have g1 : ContinuousOn (fun p : ℝ × Pos => vGrad b p.1 (z'.1 + p.2, z'.2)) S :=
        hcont.comp (f := fun p : ℝ × Pos => (p.1, ((z'.1 + p.2, z'.2) : Phase)))
          (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have g2 : ContinuousOn (fun p : ℝ × Pos => f p.1 (z'.1 + p.2, z'.2)) S :=
        (hfj.comp (by fun_prop : Continuous fun p : ℝ × Pos => (p.1, (z'.1 + p.2, z'.2)))).continuousOn
      exact continuousOn_const.mul ((continuousOn_const.inner g1).mul g2)
  have hF : ContinuousOn (fun p => ∫ z, Ff p z) S := by
    have hfinc : Continuous (f 0) := hf.continuous_slice 0
    refine continuousOn_of_dominated (bound := fun z : Phase => |ω| * Λ * f 0 z) ?_ ?_ ?_ ?_
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      have hψ := continuous_vGrad_of_contDiff (hb r hr).1
      have hχr : Continuous (χ r 0) :=
        hχc.comp (by fun_prop : Continuous fun z : Phase => (r, (0 : ℝ), z))
      exact (((continuous_farCoulombKernel ω).comp
        ((continuous_fst.comp hχr).sub continuous_const)).inner (hψ.comp hχr)).aestronglyMeasurable.mul
        hfinc.aestronglyMeasurable
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      refine Filter.Eventually.of_forall fun z => ?_
      have hfin0 : 0 ≤ f 0 z := hf.nonneg 0 z
      simp only [hFf]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfin0]
      refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hfin0
      exact mul_le_mul (norm_farCoulombKernel_le ω _) (norm_vGrad_le_of_isC2Bounded (hb r hr) _)
        (norm_nonneg _) (abs_nonneg ω)
    · exact (hf.integrable 0).const_mul _
    · refine Filter.Eventually.of_forall fun z => ?_
      have hχz : Continuous (fun p : ℝ × Pos => χ p.1 0 z) :=
        hχc.comp (by fun_prop : Continuous fun p : ℝ × Pos => (p.1, (0 : ℝ), z))
      have g1 : ContinuousOn (fun p : ℝ × Pos => vGrad b p.1 (χ p.1 0 z)) S :=
        hcont.comp (continuous_fst.prodMk hχz).continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have g0 : Continuous (fun p : ℝ × Pos =>
          (1 - θ ((χ p.1 0 z).1 - p.2)) • coulombKernel ω ((χ p.1 0 z).1 - p.2)) :=
        (continuous_farCoulombKernel ω).comp ((continuous_fst.comp hχz).sub continuous_snd)
      exact (g0.continuousOn.inner g1).mul continuousOn_const
  exact (hN.add hF).congr hsplit

/-- Continuity of `∇χ_{r,s}` in the initial time for rev3 data (port of
`characteristic_fderiv_continuousOn_initial`, with `VPBoundsLong.fderiv_field_le`; B.7.1
helper). -/
theorem characteristic_fderiv_continuousOn_initial_long {ω : ℝ} {W : Phase → ℝ} {n T C α : ℝ}
    (hT : 0 < T) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {χ : ℝ → ℝ → Phase → Phase} (hχ : IsVlasovCharacteristic ω f χ)
    (hC : VPBoundsLong ω W n f χ T C α) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (χ r p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hab : (-1 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC.fderiv_field_le (-1) ⟨le_rfl, hab⟩ 0)
  have hK : ∀ τ z, ‖fderiv ℝ (vlasovField (clampedSelfField ω f (-1) (T + 1)) τ) z‖ ≤
      (⟨1 + C, by positivity⟩ : NNReal) := by
    intro τ z
    refine (norm_fderiv_vlasovField_le (hf.differentiable_clampedSelfField τ) z).trans ?_
    have hτ := clamp_mem_Icc hab τ
    have h1 := hC.fderiv_field_le _ hτ z.1
    show 1 + ‖fderiv ℝ (selfField ω f (max (-1) (min (T + 1) τ))) z.1‖ ≤ 1 + C
    linarith
  have hD := continuous_fderiv_timedepFlow_initial hf.continuous_vlasovField_clamped
    hf.differentiable_vlasovField_clamped hf.continuous_fderiv_vlasovField_clamped hK hψ r
  refine hD.continuousOn.congr fun p hp => ?_
  simp only
  rw [IsVlasovCharacteristic.eq_of_clampedFlow hf hχ hψ hr hp.1]

/-- **Poisson estimates for the source, rev3 data** (rev3 L2194-2200, R3.7.1; B.7.1):
`b_r ∈ C²_b(Λ) ⟹ A_r = adjointSource ω f b r ∈ C²_b(C_A Λ)` on `[-1, T+1]`, `C_A` depending on
`ω, T` and the datum only. From `sourceWeight_C2b` (`AdjointCurrent.lean`) with `F = f_r`,
`G = W ∘ φ_{0,r}` (`VPBoundsLong.f_le`, `grad_f_le`, `grad_f_holder`, `vpLong_zeroth_order`). -/
theorem adjointSource_C2b_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ CA : ℝ, 0 ≤ CA ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ (b r) →
        IsC2Bounded (CA * Λ) (adjointSource ω f b r) := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨Cf, K₀, _, _, hK₀, _, hz⟩ := vpLong_zeroth_order hω' hT hD CE
  by_cases hα : α ∈ Set.Ioo (0 : ℝ) 1
  · obtain ⟨CA, hCA0, hCA⟩ := sourceWeight_C2b ω (max C 0) K₀ n α hα
    refine ⟨CA, hCA0, fun f hf h0 r hr b Λ hb => ?_⟩
    obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
    have hB := hC f hf h0 χ hχ
    have hr' : r ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [hr.1], hr.2⟩
    obtain ⟨-, -, hW, -, -, -, -, hWi, hW1⟩ := hz f χ hf h0 hχ (hCE f hf h0) r hr'
    have hC' : C ≤ max C 0 := le_max_left _ _
    have hSW : SourceWeight (f r) (fun z => W (χ 0 r z)) (max C 0) K₀ n α :=
      { contDiff := hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
        nonneg := hf.nonneg r
        G_nonneg := fun z => (hD.W_pos _).le
        G_cont := hD.W_contDiff.continuous.comp
          (hB.flow_bounds 0 ⟨by norm_num, by linarith⟩ r hr).1.continuous
        G_int := hWi
        G_integral := hW1
        G_le := fun z => hW z.1 z.2
        F_le := fun z => (hB.f_le r hr z).trans
          (mul_le_mul_of_nonneg_right hC' (hD.W_pos _).le)
        grad_le := fun z => (hB.grad_f_le r hr z).trans
          (mul_le_mul_of_nonneg_right hC' (hD.W_pos _).le)
        holder := fun x x' v hxx => (hB.grad_f_holder r hr x x' v hxx).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
        n_gt := hD.n_gt
        C_nonneg := le_max_right _ _ }
    have e : adjointSource ω f b r = fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
        (velGrad (fderiv ℝ (b r) z')) * f r z' := by
      funext x
      unfold adjointSource
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      simp only [vGrad_eq_velGrad (hb.1.differentiable (by norm_num) z')]
    rw [e]
    exact hCA (f r) _ hSW (b r) Λ hb
  · refine ⟨0, le_rfl, fun f hf h0 r hr b Λ hb => ?_⟩
    obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
    exact absurd (hC f hf h0 χ hχ).alpha_mem hα

/-- **The signed kernel is integrable, uniformly** (rev3 L2193-2194, L2258-2263; B.7.1/B.7.4):
`k_r(x, ·) = -⟨K(· - x), ∇_w f_r⟩` is integrable with `∫ |k_r(x, ·)| ≤ C₀` for
`r ∈ [-1, T+1]`, all `x`, and `(r, x, z') ↦ k_r(x, z')` is measurable.
Proof: `|k_r(x, z')| ≤ ‖K(z'_x - x)‖ |∇f_r(z')|` and `|∇f_r(z')| ≤ C W_r(z') ≤ C K₀ ⟨w⟩^{-n}`
(`VPBoundsLong.grad_f_le`, `vpLong_zeroth_order`); near/far split at `|z'_x - x| = 1` as in
`integrable_norm_coulombKernel_mul_of_decay`: the near part is bounded by
`‖K 1_{B_1}‖_{L¹} C K₀ ‖⟨·⟩^{-n}‖_{L¹}` (translation in `y`, `integral_prod_mul`), the far part by
`|ω| C ∫ W_r = |ω| C` (`vpLong_zeroth_order`, last clause). Measurability: `∇f` is jointly
continuous (`IsClassicalVPSolution.contDiff`), `K` is measurable. -/
theorem adjointKernel_integrable_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
        Measurable (fun p : ℝ × Pos × Phase => adjointKernel ω f p.1 p.2.1 p.2.2) ∧
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x : Pos,
          Integrable (adjointKernel ω f r x) ∧ ∫ z', |adjointKernel ω f r x z'| ≤ C0 := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨Cf, K₀, _, _, hK₀, _, hz⟩ := vpLong_zeroth_order hω' hT hD CE
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨C' * (4 * Real.pi * |ω| * (K₀ * Iv) + |ω| * 1), by positivity, fun f hf h0 => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hB := hC f hf h0 χ hχ
  have hgrad : Measurable (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2) :=
    measurable_fderiv_with_param ℝ (f := f) hf.contDiff.continuous
  have hjoint : Measurable (fun p : ℝ × Pos × Phase => adjointKernel ω f p.1 p.2.1 p.2.2) := by
    unfold adjointKernel
    refine Measurable.neg (Measurable.inner ?_ ?_)
    · exact (measurable_coulombKernel ω).comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).sub
          (measurable_fst.comp measurable_snd))
    · exact velGrad.continuous.measurable.comp
        (hgrad.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨hjoint, fun r hr x => ?_⟩
  have hr' : r ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨-, -, hW, -, -, -, -, hWi, hW1⟩ := hz f χ hf h0 hχ (hCE f hf h0) r hr'
  have hg0 : ∀ z, 0 ≤ W (χ 0 r z) := fun z => (hD.W_pos _).le
  have hgle : ∀ z : Phase, W (χ 0 r z) ≤ K₀ * angleBr z.2 ^ (-n) := fun z => hW z.1 z.2
  have hint := integrable_norm_coulombKernel_mul_of_decay (ω := ω) hD.n_gt hg0 hWi hgle x
  have hpt : ∀ z', |adjointKernel ω f r x z'| ≤
      C' * (‖coulombKernel ω (z'.1 - x)‖ * W (χ 0 r z')) := by
    intro z'
    unfold adjointKernel
    rw [abs_neg]
    calc |inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ (f r) z'))|
        ≤ ‖coulombKernel ω (z'.1 - x)‖ * ‖velGrad (fderiv ℝ (f r) z')‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖coulombKernel ω (z'.1 - x)‖ * (C' * W (χ 0 r z')) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (norm_velGrad_le _).trans ((hB.grad_f_le r hr z').trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 z')))
      _ = C' * (‖coulombKernel ω (z'.1 - x)‖ * W (χ 0 r z')) := by ring
  have hmeas : AEStronglyMeasurable (adjointKernel ω f r x) :=
    (hjoint.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hI : Integrable (adjointKernel ω f r x) :=
    (hint.const_mul C').mono' hmeas (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact hpt z')
  refine ⟨hI, ?_⟩
  calc ∫ z', |adjointKernel ω f r x z'|
      ≤ ∫ z', C' * (‖coulombKernel ω (z'.1 - x)‖ * W (χ 0 r z')) :=
        integral_mono hI.abs (hint.const_mul C') hpt
    _ = C' * ∫ z', ‖coulombKernel ω (z'.1 - x)‖ * W (χ 0 r z') := integral_const_mul _ _
    _ ≤ C' * (4 * Real.pi * |ω| * (K₀ * Iv) + |ω| * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hC'0
        have := integral_norm_coulombKernel_mul_le_of_decay (ω := ω) hD.n_gt hg0 hWi hgle x
        rwa [hW1] at this

/-- `⟨k, ∇_v L(y, w)⟩` is the derivative of the velocity slice `w ↦ L(y, w)` in direction `k`
(B.7.1 helper). -/
theorem inner_velGrad_fderiv_eq {L : Phase → ℝ} {y w : Pos} (hL : DifferentiableAt ℝ L (y, w))
    (k : Pos) :
    inner ℝ k (velGrad (fderiv ℝ L (y, w))) = fderiv ℝ (fun w' : Pos => L (y, w')) w k := by
  have h1 : HasFDerivAt (fun v : Pos => L (y, v))
      ((fderiv ℝ L (y, w)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) w :=
    hL.hasFDerivAt.comp w (hasFDerivAt_prodMk_right y w)
  rw [h1.fderiv, velGrad_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Integration by parts in `w`** (rev3 L2193-2194; B.7.1/B.7.4): for `b_r ∈ C²_b`,
`A_r[b](x) = ∫ k_r(x, z') b_r(z') dz'`.
Proof: Fubini on `Phase = ℝ³ × ℝ³` (the integrands are integrable by
`integrable_adjointSource_integrand_of_decay` and `adjointKernel_integrable_long`); for fixed `y`,
`∫ ⟨K(y - x), ∇_w b_r(y, w)⟩ f_r(y, w) dw = -∫ ⟨K(y - x), ∇_w f_r(y, w)⟩ b_r(y, w) dw` by
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` on `ℝ³` in each direction `e_k`
(`b_r`, `∇b_r` bounded; `f_r(y, ·)`, `∇_w f_r(y, ·)` `≲ ⟨w⟩^{-n}` integrable). -/
theorem adjointSource_eq_kernel_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ (b r) →
        ∀ x : Pos, adjointSource ω f b r x = ∫ z', adjointKernel ω f r x z' * b r z' := by
  intro ω hω T hT W n fin hD f hf h0 r hr b Λ hb x
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨Cf, K₀, _, _, hK₀, _, hz⟩ := vpLong_zeroth_order hω' hT hD CE
  obtain ⟨D, -, hdec⟩ := decay_long hω hT hD
  obtain ⟨Ck, -, hk⟩ := adjointKernel_integrable_long ω hω T hT W n fin hD
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hB := hC f hf h0 χ hχ
  have hr' : r ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨-, -, hW, hfsl, -, -, -, -, -⟩ := hz f χ hf h0 hχ (hCE f hf h0) r hr'
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hbabs : ∀ z, |b r z| ≤ Λ := fun z => by
    have h1 := hb.2 0 (by norm_num) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hbabs 0)
  have hfc : ContDiff ℝ 1 (f r) :=
    hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hgrad : ∀ z, ‖fderiv ℝ (f r) z‖ ≤ C' * (K₀ * angleBr z.2 ^ (-n)) := fun z =>
    (hB.grad_f_le r hr z).trans (mul_le_mul (le_max_left _ _) (hW z.1 z.2)
      (hD.W_pos _).le hC'0)
  -- integrability on phase space
  have hL : Integrable (fun z' : Phase =>
      inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b r z') * f r z') :=
    integrable_adjointSource_integrand_of_decay hD.n_gt (hf.nonneg r) (hf.integrable r)
      (hdec f hf h0 r hr) x (continuous_vGrad_of_contDiff hb.1).aestronglyMeasurable
      (norm_vGrad_le_of_isC2Bounded hb)
  obtain ⟨-, hkr⟩ := hk f hf h0
  have hR : Integrable (fun z' : Phase => adjointKernel ω f r x z' * b r z') :=
    (hkr r hr x).1.mul_bdd (c := Λ) hb.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hbabs z')
  unfold adjointSource
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ hL, integral_prod _ hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  set k := coulombKernel ω (y - x) with hkdef
  set gb : Pos → ℝ := fun w' => b r (y, w') with hgb
  set gf : Pos → ℝ := fun w' => f r (y, w') with hgf
  have hgbc : ContDiff ℝ 2 gb := hb.1.comp (contDiff_const.prodMk contDiff_id)
  have hgfc : ContDiff ℝ 1 gf := hfc.comp (contDiff_const.prodMk contDiff_id)
  have e1 : ∀ w : Pos, inner ℝ k (vGrad b r (y, w)) = fderiv ℝ gb w k := fun w => by
    rw [vGrad_eq_velGrad (hb.1.differentiable (by norm_num) _)]
    exact inner_velGrad_fderiv_eq (hb.1.differentiable (by norm_num) _) k
  have e2 : ∀ w : Pos, inner ℝ k (velGrad (fderiv ℝ (f r) (y, w))) = fderiv ℝ gf w k :=
    fun w => inner_velGrad_fderiv_eq (hfc.differentiable (by norm_num) _) k
  have hfsl' : Integrable gf := hfsl y
  have hang := vpLong_integrable_angleBr_rpow_neg hD.n_gt
  have h1 : Integrable (fun w => fderiv ℝ gb w k * gf w) := by
    refine Integrable.mono' (hfsl'.const_mul (‖k‖ * Λ)) ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (((hgbc.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        hgfc.continuous).aestronglyMeasurable
    · rw [← e1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hf.nonneg r (y, w))]
      refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg r (y, w))
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_vGrad_le_of_isC2Bounded hb _) (norm_nonneg _))
  have h2 : Integrable (fun w => gb w * fderiv ℝ gf w k) := by
    refine Integrable.mono' (hang.const_mul (Λ * (‖k‖ * (C' * K₀)))) ?_
      (Filter.Eventually.of_forall fun w => ?_)
    · exact (hgbc.continuous.mul ((hgfc.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).aestronglyMeasurable
    · rw [← e2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha : |inner ℝ k (velGrad (fderiv ℝ (f r) (y, w)))| ≤
          ‖k‖ * (C' * K₀) * angleBr w ^ (-n) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have := (norm_velGrad_le _).trans (hgrad (y, w))
        calc ‖k‖ * ‖velGrad (fderiv ℝ (f r) (y, w))‖
            ≤ ‖k‖ * (C' * (K₀ * angleBr w ^ (-n))) :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ = ‖k‖ * (C' * K₀) * angleBr w ^ (-n) := by ring
      calc |gb w| * |inner ℝ k (velGrad (fderiv ℝ (f r) (y, w)))|
          ≤ Λ * (‖k‖ * (C' * K₀) * angleBr w ^ (-n)) :=
            mul_le_mul (hbabs _) ha (abs_nonneg _) hΛ
        _ = Λ * (‖k‖ * (C' * K₀)) * angleBr w ^ (-n) := by ring
  have h3 : Integrable (fun w => gb w * gf w) :=
    hfsl'.bdd_mul (c := Λ) hgbc.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hbabs _)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun w _ => hgbc.differentiable (by norm_num) w) (fun w _ => hgfc.differentiable (by norm_num) w)
  calc ∫ w, inner ℝ k (vGrad b r (y, w)) * f r (y, w)
      = ∫ w, fderiv ℝ gb w k * gf w := integral_congr_ae
        (Filter.Eventually.of_forall fun w => by simp only [e1, hgf])
    _ = -∫ w, gb w * fderiv ℝ gf w k := by rw [hIBP, neg_neg]
    _ = ∫ w, adjointKernel ω f r x (y, w) * b r (y, w) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        simp only [adjointKernel, ← hkdef, e2, hgb]
        ring

/-- **The `j = 0` bound of the source** (rev3 L2193-2194; B.7.1): `|A_r[b](x)| ≤ C₀ sup |b_r|`,
from the kernel form and `∫ |k_r(x, ·)| ≤ C₀`. -/
theorem adjointSource_abs_le_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ M : ℝ), IsC2Bounded Λ (b r) →
        (∀ z, |b r z| ≤ M) → ∀ x, |adjointSource ω f b r x| ≤ C0 * M := by
  intro ω hω T hT W n fin hD
  obtain ⟨C0, hC0, hk⟩ := adjointKernel_integrable_long ω hω T hT W n fin hD
  refine ⟨C0, hC0, fun f hf h0 r hr b Λ M hb hM x => ?_⟩
  obtain ⟨-, hkr⟩ := hk f hf h0
  obtain ⟨hint, hle⟩ := hkr r hr x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [adjointSource_eq_kernel_long ω hω T hT W n fin hD f hf h0 r hr b Λ hb x]
  have hbm : AEStronglyMeasurable (b r) := hb.1.continuous.aestronglyMeasurable
  have hprod : Integrable (fun z' => adjointKernel ω f r x z' * b r z') :=
    hint.mul_bdd (c := M) hbm (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact hM z')
  calc |∫ z', adjointKernel ω f r x z' * b r z'|
      ≤ ∫ z', |adjointKernel ω f r x z' * b r z'| := abs_integral_le_integral_abs
    _ ≤ ∫ z', M * |adjointKernel ω f r x z'| := by
        refine integral_mono hprod.abs (hint.abs.const_mul M) fun z' => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM z') (abs_nonneg _)
    _ = M * ∫ z', |adjointKernel ω f r x z'| := integral_const_mul _ _
    _ ≤ M * C0 := mul_le_mul_of_nonneg_left hle hM0
    _ = C0 * M := mul_comm _ _

/-- **The inputs of the adjoint equation for rev3 data** (rev3 L2188-2206; B.7.1): constants
`C_A, Cχ, C₀, CE` depending on `ω, T` and the datum only such that every classical solution with
`f 0 = f_in` and every family of its characteristics satisfy `AdjointInput`. -/
theorem adjointInput_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ CA Cχ C0 CE : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        AdjointInput ω f χ T CA Cχ C0 CE := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨CA, hCA0, hCA⟩ := adjointSource_C2b_long ω hω T hT W n fin hD
  obtain ⟨C0, hC00, hC0⟩ := adjointSource_abs_le_long ω hω T hT W n fin hD
  obtain ⟨D, -, hdec⟩ := decay_long hω hT hD
  refine ⟨CA, max C 1, C0, max C 0, fun f hf h0 χ hχ => ?_⟩
  have hB := hC f hf h0 χ hχ
  exact
    { omega := hω'
      T_pos := hT
      sol := hf
      char := hχ
      CA_nonneg := hCA0
      one_le_Cχ := le_max_right _ _
      C0_nonneg := hC00
      CE_nonneg := le_max_right _ _
      field_le := fun r hr x => (hB.field_le r hr x).trans (le_max_left _ _)
      src_c2 := fun r hr b Λ hb => hCA f hf h0 r hr b Λ hb
      src_sub := fun r hr b b' Λ hb hb' =>
        adjointSource_sub_of_decay hD.n_gt hf (hdec f hf h0 r hr) hb hb'
      src_abs := fun r hr b Λ M hb hM x => hC0 f hf h0 r hr b Λ M hb hM x
      src_cont := fun b Λ hb hcont =>
        adjointSource_continuousOn_of_decay hω' hT hD.n_gt hf (hdec f hf h0) hb hcont
      char_c2 := fun r hr s hs => by
        obtain ⟨h1, h2⟩ := hB.flow_bounds r hr s hs
        exact ⟨h1, fun z => ⟨(h2 z).1.trans (le_max_left _ _), (h2 z).2.trans (le_max_left _ _)⟩⟩
      char_init := fun r hr => characteristic_fderiv_continuousOn_initial_long hT hf hχ hB hr }

end CoulombCutoff
