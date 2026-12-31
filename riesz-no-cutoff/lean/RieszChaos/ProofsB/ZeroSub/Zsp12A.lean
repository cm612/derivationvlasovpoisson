module

public import RieszChaos.Proofs.BeApply
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.Proofs.BackwardErrorFinal
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegB

/-! # zsp_12: the static error of a time integral of weighted kernels

The kernels `q r` are `C¹` in the phase variables, only measurable in `r`, and bounded (with
their velocity gradient) by `B F_s(z)^{-a} F_s(z')^{-a}`. -/

@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

/-- The hypotheses of the time-integration lemma at the fixed particle time `s`. -/
structure Zsp12Data (α a : ℝ) (F : ℝ → Phase → ℝ) (s : ℝ) (q : ℝ → Phase → Phase → ℝ) where
  alpha : IsRieszExponent α
  prob : IsProbabilityMeasure (vlasovMeasure F s)
  Fc : Continuous (F s)
  Fpos : ∀ z, 0 < F s z
  Cψ : ℝ
  Cψ0 : 0 ≤ Cψ
  score : ∀ z, ‖velocityScore F s z‖ ≤ Cψ * F s z ^ (-a)
  scorem : Measurable fun z => velocityScore F s z
  M : ℝ
  M0 : 0 ≤ M
  field : ∀ x, ‖rieszField α F s x‖ ≤ M
  fieldm : Measurable fun x => rieszField α F s x
  c : ℝ≥0∞
  ctop : c < ⊤
  w1 : ∫⁻ w, ENNReal.ofReal (F s w ^ (-a)) ∂(vlasovMeasure F s) ≤ c
  w2 : ∫⁻ w, ENNReal.ofReal (F s w ^ (-(a + a))) ∂(vlasovMeasure F s) ≤ c
  row1 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
    (∫⁻ w, ENNReal.ofReal (F s w ^ (-a)) * g (x - w.1) ∂(vlasovMeasure F s)) ≤
      c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)
  row2 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
    (∫⁻ w, ENNReal.ofReal (F s w ^ (-(a + a))) * g (x - w.1) ∂(vlasovMeasure F s)) ≤
      c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)
  diff : ∀ r, ContDiff ℝ 1 (fun p : Phase × Phase => q r p.1 p.2)
  meas : ∀ z z', Measurable fun r => q r z z'
  B : ℝ
  B0 : 0 ≤ B
  bound : ∀ r z z', |q r z z'| ≤ B * F s z ^ (-a) * F s z' ^ (-a)
  gbound : ∀ r z z', ‖beG (q r) z z'‖ ≤ B * F s z ^ (-a) * F s z' ^ (-a)

variable {α a s : ℝ} {F : ℝ → Phase → ℝ} {q : ℝ → Phase → Phase → ℝ}

theorem zsp12_qm (d : Zsp12Data α a F s q) :
    Measurable fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2 := by
  have h : Measurable (Function.uncurry fun (p : Phase × Phase) (r : ℝ) => q r p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (p : Phase × Phase) (r : ℝ) => q r p.1 p.2)
      (fun r => (d.diff r).continuous) (fun p => d.meas p.1 p.2)
  exact h.comp (measurable_snd.prodMk measurable_fst)

theorem zsp12_gm_time (d : Zsp12Data α a F s q) (z z' : Phase) :
    Measurable fun r => beG (q r) z z' := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hb
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  set g : ℕ → ℝ → Pos := fun n r =>
    ∑ i, ((h n)⁻¹ * (q r (z.1, z.2 + h n • b i) z' - q r z z')) • b i with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Finset.measurable_sum _ fun i _ =>
      (((d.meas _ _).sub (d.meas _ _)).const_mul _).smul_const _
  have h0 : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      show (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun r => ?_)
  have hlim : ∀ i, Tendsto (fun n => (h n)⁻¹ * (q r (z.1, z.2 + h n • b i) z' - q r z z'))
      atTop (𝓝 ⟪beG (q r) z z', b i⟫_ℝ) := by
    intro i
    have hf : HasFDerivAt (fun u : Pos => q r (z.1, u) z')
        (InnerProductSpace.toDual ℝ Pos (beG (q r) z z')) z.2 :=
      bf_slice_hasFDerivAt ((d.diff r).differentiable one_ne_zero) z.1 z.2 z'
    have hl := (hf.hasLineDerivAt (b i)).tendsto_slope_zero_right
    have := hl.comp h0
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, smul_eq_mul] using this
  have hsum := tendsto_finsetSum Finset.univ fun i _ => (hlim i).smul_const (b i)
  have e : ∑ i, ⟪beG (q r) z z', b i⟫_ℝ • b i = beG (q r) z z' := by
    conv_rhs => rw [← b.sum_repr' (beG (q r) z z')]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [e] at hsum
  exact hsum

theorem zsp12_gm (d : Zsp12Data α a F s q) :
    Measurable fun p : ℝ × (Phase × Phase) => beG (q p.1) p.2.1 p.2.2 := by
  have h : Measurable (Function.uncurry fun (p : Phase × Phase) (r : ℝ) => beG (q r) p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (p : Phase × Phase) (r : ℝ) => beG (q r) p.1 p.2)
      (fun r => be_beG_continuous (d.diff r)) (fun p => zsp12_gm_time d p.1 p.2)
  exact h.comp (measurable_snd.prodMk measurable_fst)

theorem zsp12_Lm (d : Zsp12Data α a F s q) :
    Measurable fun p : Phase × Phase => linearisedKernel α F s p.1 p.2 := by
  have hx : Measurable fun p : Phase × Phase => p.1.1 := measurable_fst.comp measurable_fst
  have hy : Measurable fun p : Phase × Phase => p.2.1 := measurable_fst.comp measurable_snd
  have hK : Measurable fun p : Phase × Phase => rieszKernel α (p.1.1 - p.2.1) :=
    (pr_rieszKernel_measurable α).comp (hx.sub hy)
  have hE : Measurable fun p : Phase × Phase => rieszField α F s p.1.1 := d.fieldm.comp hx
  show Measurable fun p : Phase × Phase => inner ℝ (velocityScore F s p.1)
    (rieszKernel α (p.1.1 - p.2.1) - rieszField α F s p.1.1)
  exact (d.scorem.comp measurable_fst).inner (hK.sub hE)

theorem zsp12_Lb (d : Zsp12Data α a F s q) (z z' : Phase) :
    |linearisedKernel α F s z z'| ≤
      d.Cψ * F s z ^ (-a) * (‖rieszKernel α (z.1 - z'.1)‖ + d.M) := by
  show |inner ℝ (velocityScore F s z)
    (rieszKernel α (z.1 - z'.1) - rieszField α F s z.1)| ≤ _
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (d.score z) ((norm_sub_le _ _).trans (add_le_add le_rfl (d.field _)))
    (norm_nonneg _) ((norm_nonneg _).trans (d.score z))

theorem zsp12_Lc (d : Zsp12Data α a F s q) {X : Type*} [MeasurableSpace X] {f g : X → Phase}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => linearisedKernel α F s (f x) (g x) :=
  Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α F s p.1 p.2)
    (f := fun x => (f x, g x)) (zsp12_Lm d) (hf.prodMk hg)

theorem zsp12_qc (d : Zsp12Data α a F s q) {X : Type*} [MeasurableSpace X] {r : X → ℝ}
    {f g : X → Phase} (hr : Measurable r) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => q (r x) (f x) (g x) :=
  Measurable.comp (g := fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (f := fun x => (r x, (f x, g x))) (zsp12_qm d) (hr.prodMk (hf.prodMk hg))

/-- Integrability of the weights against the linearised kernel on the product. -/
theorem zsp12_pair (d : Zsp12Data α a F s q) :
    Integrable (fun p : Phase × Phase => (F s p.1 ^ (-a) * F s p.2 ^ (-a)) *
        linearisedKernel α F s p.1 p.2)
      ((vlasovMeasure F s).prod (vlasovMeasure F s)) := by
  haveI := d.prob
  refine zsp2r_R3 (α := α) d.alpha (μs := vlasovMeasure F s) (F0 := F s) (Fs := F s)
    (X := id) d.Fc.measurable d.Fc.measurable d.Fpos d.Fpos (MeasurePreserving.id _)
    (fun _ => rfl) (a := a) (l := a) d.ctop d.w2 d.w1 d.row1
    (Q := fun z w => F s z ^ (-a) * F s w ^ (-a))
    (k := linearisedKernel α F s) ?_ (zsp12_Lm d) zero_le_one d.Cψ0 d.M0 ?_ (zsp12_Lb d)
  · exact ((d.Fc.measurable.comp measurable_fst).pow_const _).mul
      ((d.Fc.measurable.comp measurable_snd).pow_const _)
  · intro z w
    rw [one_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (d.Fpos z).le _)
      (Real.rpow_nonneg (d.Fpos w).le _))]

/-- Integrability of a row of the linearised kernel against the weight. -/
theorem zsp12_row (d : Zsp12Data α a F s q) (z' : Phase) :
    Integrable (fun w : Phase => F s w ^ (-a) * linearisedKernel α F s w z')
      (vlasovMeasure F s) := by
  obtain ⟨Cr, hCr, hr⟩ := zsp4_riesz_row d.alpha
  have hLm : Measurable fun w : Phase => linearisedKernel α F s w z' :=
    zsp12_Lc d measurable_id measurable_const
  have hm : Measurable fun w : Phase => F s w ^ (-a) * linearisedKernel α F s w z' :=
    (d.Fc.measurable.pow_const _).mul hLm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  set g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal ‖rieszKernel α (-u)‖ with hg
  have hgm : Measurable g :=
    ((pr_rieszKernel_measurable α).comp measurable_neg).norm.ennreal_ofReal
  set h : Phase → ℝ≥0∞ := fun w => ENNReal.ofReal (F s w ^ (-(a + a))) with hh
  have hhm : Measurable h := (d.Fc.measurable.pow_const _).ennreal_ofReal
  have hgx : Measurable fun w : Phase => g (z'.1 - w.1) :=
    hgm.comp (measurable_const.sub measurable_fst)
  have hpt : ∀ w, ‖F s w ^ (-a) * linearisedKernel α F s w z'‖ₑ ≤
      ENNReal.ofReal d.Cψ * (h w * g (z'.1 - w.1) + ENNReal.ofReal d.M * h w) := by
    intro w
    have hw := d.Fpos w
    have e : h w * g (z'.1 - w.1) + ENNReal.ofReal d.M * h w =
        ENNReal.ofReal (F s w ^ (-(a + a)) * (‖rieszKernel α (w.1 - z'.1)‖ + d.M)) := by
      simp only [hh, hg, neg_sub]
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hw.le _) (norm_nonneg _))
        (mul_nonneg (Real.rpow_nonneg hw.le _) d.M0),
        ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _), mul_comm (ENNReal.ofReal d.M)]
    rw [e, ← ENNReal.ofReal_mul d.Cψ0, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hw.le _), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (zsp12_Lb d w z') (Real.rpow_nonneg hw.le _)).trans_eq ?_
    rw [show -(a + a) = -a + -a by ring, Real.rpow_add hw]
    ring
  have h1 : ∫⁻ w, h w * g (z'.1 - w.1) ∂(vlasovMeasure F s) ≤ d.c * Cr := by
    refine (d.row2 g hgm z'.1).trans (mul_le_mul_right ?_ _)
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) (hr z'.1)
    simp only [hg, neg_sub, bkA]
    rw [show rieszKernel α (y - z'.1) = -rieszKernel α (z'.1 - y) by
      unfold rieszKernel
      rw [show y - z'.1 = -(z'.1 - y) by abel, norm_neg, smul_neg]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (neg_eq_zero.1 h1) h2
      · exact absurd (neg_eq_zero.2 h2) h1
      · rfl, norm_neg]
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hhm.fun_mul hgx),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨lt_of_le_of_lt h1 (ENNReal.mul_lt_top d.ctop hCr),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt d.w2 d.ctop)⟩)

/-- Joint measurability of the static error in the time and the configuration. -/
theorem zsp12_measurable (d : Zsp12Data α a F s q) (N : ℕ) :
    Measurable fun p : ℝ × Config N => beErr α F s (q p.1) N p.2 := by
  haveI := d.prob
  have hPi : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => p.2 i) := fun i =>
    (measurable_pi_apply i).comp measurable_snd
  have hx : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => (p.2 i).1) := fun i =>
    measurable_fst.comp (hPi i)
  have hG : ∀ i j : Fin N, Measurable (fun p : ℝ × Config N => beG (q p.1) (p.2 i) (p.2 j)) :=
    fun i j => (zsp12_gm d).comp (measurable_fst.prodMk ((hPi i).prodMk (hPi j)))
  have hI2 : ∀ i j : Fin N, Measurable (fun p : ℝ × Config N =>
      inner ℝ (beG (q p.1) (p.2 i) (p.2 j))
        (rieszKernel α ((p.2 i).1 - (p.2 j).1) - (2:ℝ) • rieszField α F s (p.2 i).1)) := fun i j =>
    (hG i j).inner (((pr_rieszKernel_measurable α).comp ((hx i).sub (hx j))).sub
      ((d.fieldm.comp (hx i)).const_smul (2:ℝ)))
  have hI3 : ∀ i j k : Fin N, Measurable (fun p : ℝ × Config N =>
      inner ℝ (beG (q p.1) (p.2 i) (p.2 j))
        (rieszKernel α ((p.2 i).1 - (p.2 k).1) - rieszField α F s (p.2 i).1)) := fun i j k =>
    (hG i j).inner (((pr_rieszKernel_measurable α).comp ((hx i).sub (hx k))).sub
      (d.fieldm.comp (hx i)))
  have hP : Measurable (fun r : ℝ => ∫ p : Phase × Phase, q r p.1 p.2 *
      linearisedKernel α F s p.1 p.2 ∂((vlasovMeasure F s).prod (vlasovMeasure F s))) := by
    have hm : Measurable (fun x : ℝ × (Phase × Phase) =>
        q x.1 x.2.1 x.2.2 * linearisedKernel α F s x.2.1 x.2.2) :=
      (zsp12_qm d).mul (zsp12_Lc d (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (vlasovMeasure F s).prod (vlasovMeasure F s))).measurable
  have hW : ∀ j k : Fin N, Measurable (fun p : ℝ × Config N =>
      ∫ w : Phase, q p.1 (p.2 j) w * linearisedKernel α F s w (p.2 k) ∂(vlasovMeasure F s)) := by
    intro j k
    have hm : Measurable (fun x : (ℝ × (Phase × Phase)) × Phase =>
        q x.1.1 x.1.2.1 x.2 * linearisedKernel α F s x.2 x.1.2.2) := by
      have h1 : Measurable (fun x : (ℝ × (Phase × Phase)) × Phase =>
          q x.1.1 x.1.2.1 x.2) :=
        zsp12_qc d (measurable_fst.comp measurable_fst)
          (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_snd
      have h2 : Measurable (fun x : (ℝ × (Phase × Phase)) × Phase =>
          linearisedKernel α F s x.2 x.1.2.2) :=
        zsp12_Lc d measurable_snd
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact h1.mul h2
    have h := (hm.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure F s)).measurable
    exact h.comp (measurable_fst.prodMk ((hPi j).prodMk (hPi k)))
  unfold beErr
  refine Measurable.add (Measurable.add (measurable_const.mul (Measurable.add ?_ ?_))
    (hP.comp measurable_fst)) (measurable_const.mul ?_)
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Measurable.ite (MeasurableSet.const _) (hI2 i j) measurable_const
  · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ =>
        Measurable.ite (MeasurableSet.const _) (hI3 i j k) measurable_const
  · exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
      Measurable.ite (MeasurableSet.const _) (hW j k) measurable_const

/-- The velocity gradient of the time integral is the time integral of the gradients. -/
theorem zsp12_beG (d : Zsp12Data α a F s q) (b t : ℝ) (z z' : Phase) :
    beG (fun u w => ∫ r in Ioc b t, q r u w) z z' = ∫ r in Ioc b t, beG (q r) z z' := by
  have hq : ∀ u w, IntegrableOn (fun r => q r u w) (Ioc b t) := fun u w =>
    Integrable.mono' (integrable_const (d.B * F s u ^ (-a) * F s w ^ (-a)))
      (d.meas u w).aestronglyMeasurable
      (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact d.bound r u w)
  obtain ⟨x, v⟩ := z
  set W : Pos → ℝ := fun u => d.B * F s (x, u) ^ (-a) * F s z' ^ (-a) with hW
  have hWc : Continuous W :=
    (continuous_const.mul ((d.Fc.comp (continuous_const.prodMk continuous_id)).rpow_const
      fun u => Or.inl (d.Fpos _).ne')).mul continuous_const
  have hev : ∀ᶠ u in 𝓝 v, W u < W v + 1 := (hWc.tendsto v).eventually_lt_const (lt_add_one _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hD : HasFDerivAt (fun u : Pos => ∫ r in Ioc b t, q r (x, u) z')
      (∫ r in Ioc b t, InnerProductSpace.toDual ℝ Pos (beG (q r) (x, v) z')) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball v ε)
      (F' := fun u r => InnerProductSpace.toDual ℝ Pos (beG (q r) (x, u) z'))
      (bound := fun _ => W v + 1) (Metric.ball_mem_nhds v hε)
      (Eventually.of_forall fun u => (d.meas _ _).aestronglyMeasurable) (hq _ _)
      ?_ ?_ (integrable_const _) ?_
    · exact ((InnerProductSpace.toDual ℝ Pos).continuous.measurable.comp
        (zsp12_gm_time d (x, v) z')).aestronglyMeasurable
    · refine Eventually.of_forall fun r u hu => ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (d.gbound r (x, u) z').trans (hball u hu).le
    · exact Eventually.of_forall fun r u _ =>
        bf_slice_hasFDerivAt ((d.diff r).differentiable one_ne_zero) x u z'
  have hint : IntegrableOn (fun r => beG (q r) (x, v) z') (Ioc b t) :=
    Integrable.mono' (integrable_const (d.B * F s (x, v) ^ (-a) * F s z' ^ (-a)))
      (zsp12_gm_time d (x, v) z').aestronglyMeasurable
      (Eventually.of_forall fun r => d.gbound r (x, v) z')
  have e : (∫ r in Ioc b t, InnerProductSpace.toDual ℝ Pos (beG (q r) (x, v) z'))
      = InnerProductSpace.toDual ℝ Pos (∫ r in Ioc b t, beG (q r) (x, v) z') :=
    (InnerProductSpace.toDual ℝ Pos).toContinuousLinearEquiv.integral_comp_comm _
  rw [e] at hD
  have hG : HasGradientAt (fun u : Pos => ∫ r in Ioc b t, q r (x, u) z')
      (∫ r in Ioc b t, beG (q r) (x, v) z') v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hD
  exact hG.gradient

/-- The static error commutes with the time integral. -/
theorem zsp12_fub (d : Zsp12Data α a F s q) (b t : ℝ) (N : ℕ) (Z : Config N) :
    IntegrableOn (fun r => beErr α F s (q r) N Z) (Ioc b t) ∧
    beErr α F s (fun z z' => ∫ r in Ioc b t, q r z z') N Z =
      ∫ r in Ioc b t, beErr α F s (q r) N Z := by
  haveI := d.prob
  set μ := vlasovMeasure F s with hμ
  set ν : Measure ℝ := volume.restrict (Ioc b t) with hν
  have hGi : ∀ i j : Fin N, Integrable (fun r => beG (q r) (Z i) (Z j)) ν := fun i j =>
    Integrable.mono' (integrable_const (d.B * F s (Z i) ^ (-a) * F s (Z j) ^ (-a)))
      (zsp12_gm_time d _ _).aestronglyMeasurable
      (Eventually.of_forall fun r => d.gbound r _ _)
  have hin : ∀ (i j : Fin N) (v : Pos),
      Integrable (fun r => inner ℝ (beG (q r) (Z i) (Z j)) v) ν := fun i j v =>
    (hGi i j).inner_const v
  have hie : ∀ (i j : Fin N) (v : Pos),
      inner ℝ (∫ r, beG (q r) (Z i) (Z j) ∂ν) v = ∫ r, inner ℝ (beG (q r) (Z i) (Z j)) v ∂ν := by
    intro i j v
    rw [real_inner_comm, ← integral_inner (hGi i j) v]
    exact integral_congr_ae (Eventually.of_forall fun r => real_inner_comm _ _)
  -- the pair integral
  have hLp := zsp12_pair d
  have hprod : Integrable (fun x : ℝ × (Phase × Phase) =>
      q x.1 x.2.1 x.2.2 * linearisedKernel α F s x.2.1 x.2.2) (ν.prod (μ.prod μ)) := by
    have hm : Measurable (fun x : ℝ × (Phase × Phase) =>
        q x.1 x.2.1 x.2.2 * linearisedKernel α F s x.2.1 x.2.2) :=
      (zsp12_qm d).mul (zsp12_Lc d (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))
    have hb := (integrable_const (μ := ν) (1 : ℝ)).mul_prod (hLp.norm.const_mul d.B)
    refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hF1 := Real.rpow_nonneg (d.Fpos x.2.1).le (-a)
    have hF2 := Real.rpow_nonneg (d.Fpos x.2.2).le (-a)
    rw [one_mul, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg hF1 hF2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((d.bound x.1 x.2.1 x.2.2).trans_eq (mul_assoc _ _ _)) (norm_nonneg _)
  have hPi : Integrable (fun r => ∫ p : Phase × Phase, q r p.1 p.2 *
      linearisedKernel α F s p.1 p.2 ∂(μ.prod μ)) ν := hprod.integral_prod_left
  have hPe : ∫ p : Phase × Phase, (∫ r, q r p.1 p.2 ∂ν) *
        linearisedKernel α F s p.1 p.2 ∂(μ.prod μ) =
      ∫ r, (∫ p : Phase × Phase, q r p.1 p.2 *
        linearisedKernel α F s p.1 p.2 ∂(μ.prod μ)) ∂ν := by
    rw [integral_integral_swap (f := fun r (p : Phase × Phase) =>
      q r p.1 p.2 * linearisedKernel α F s p.1 p.2) hprod]
    exact integral_congr_ae (Eventually.of_forall fun p => (integral_mul_const _ _).symm)
  -- the row integrals
  have hrowp : ∀ j k : Fin N, Integrable (fun x : ℝ × Phase =>
      q x.1 (Z j) x.2 * linearisedKernel α F s x.2 (Z k)) (ν.prod μ) := by
    intro j k
    have hm : Measurable (fun x : ℝ × Phase =>
        q x.1 (Z j) x.2 * linearisedKernel α F s x.2 (Z k)) := by
      have h1 : Measurable (fun x : ℝ × Phase => q x.1 (Z j) x.2) :=
        zsp12_qc d measurable_fst measurable_const measurable_snd
      have h2 : Measurable (fun x : ℝ × Phase => linearisedKernel α F s x.2 (Z k)) :=
        zsp12_Lc d measurable_snd measurable_const
      exact h1.mul h2
    have hb := (integrable_const (μ := ν) (d.B * F s (Z j) ^ (-a))).mul_prod
      (zsp12_row d (Z k)).norm
    refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_nonneg (d.Fpos x.2).le (-a)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d.bound x.1 (Z j) x.2) (norm_nonneg _)
  have hRi : ∀ j k : Fin N, Integrable (fun r => ∫ w, q r (Z j) w *
      linearisedKernel α F s w (Z k) ∂μ) ν := fun j k => (hrowp j k).integral_prod_left
  have hRe : ∀ j k : Fin N, ∫ w, (∫ r, q r (Z j) w ∂ν) * linearisedKernel α F s w (Z k) ∂μ =
      ∫ r, (∫ w, q r (Z j) w * linearisedKernel α F s w (Z k) ∂μ) ∂ν := by
    intro j k
    rw [integral_integral_swap (f := fun r w =>
      q r (Z j) w * linearisedKernel α F s w (Z k)) (hrowp j k)]
    exact integral_congr_ae (Eventually.of_forall fun w => (integral_mul_const _ _).symm)
  -- assembling
  have hi2 : ∀ i j : Fin N, Integrable (fun r => if i ≠ j then
      inner ℝ (beG (q r) (Z i) (Z j))
        (rieszKernel α ((Z i).1 - (Z j).1) - (2:ℝ) • rieszField α F s (Z i).1) else 0) ν := by
    intro i j
    split_ifs
    · exact hin _ _ _
    · exact integrable_zero _ _ _
  have hi3 : ∀ i j k : Fin N, Integrable (fun r => if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      inner ℝ (beG (q r) (Z i) (Z j))
        (rieszKernel α ((Z i).1 - (Z k).1) - rieszField α F s (Z i).1) else 0) ν := by
    intro i j k
    split_ifs
    · exact hin _ _ _
    · exact integrable_zero _ _ _
  have hiw : ∀ j k : Fin N, Integrable (fun r => if j ≠ k then
      ∫ w, q r (Z j) w * linearisedKernel α F s w (Z k) ∂μ else 0) ν := by
    intro j k
    by_cases h : j = k
    · simp only [ne_eq, h, not_true_eq_false, if_false]
      exact integrable_zero _ _ _
    · simp only [ne_eq, h, not_false_eq_true, if_true]
      exact hRi _ _
  have s2 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hi2 i j
  have s3 := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      integrable_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) => hi3 i j k
  have sw := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hiw i j
  have hX := (s2.add s3).const_mul (((N : ℝ) ^ 2)⁻¹)
  have hY := sw.const_mul ((N : ℝ)⁻¹)
  refine ⟨?_, ?_⟩
  · exact ((hX.add hPi).add hY)
  have hbeG : ∀ z z', beG (fun u w => ∫ r, q r u w ∂ν) z z' = ∫ r, beG (q r) z z' ∂ν :=
    zsp12_beG d b t
  unfold beErr
  simp only [← hμ, hbeG]
  rw [integral_add, integral_add, integral_const_mul, integral_add, integral_const_mul]
  · congr 1
    · congr 1
      · congr 1
        congr 1
        · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi2 i j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hi2 i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · exact hie _ _ _
          · exact (integral_zero _ _).symm
        · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun k _ => hi3 i j k]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi3 i j k]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun k _ => hi3 i j k]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs
          · exact hie _ _ _
          · exact (integral_zero _ _).symm
    · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hiw i j]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hiw i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simp only [ne_eq, h, not_true_eq_false, if_false, integral_zero]
      · simp only [ne_eq, h, not_false_eq_true, if_true]
        exact hRe _ _
  · exact s2
  · exact s3
  · exact hX
  · exact hPi
  · exact hX.add hPi
  · exact hY

end RieszChaos.ProofsB
