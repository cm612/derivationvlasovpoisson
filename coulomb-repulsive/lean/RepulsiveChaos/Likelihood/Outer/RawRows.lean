module

public import RepulsiveChaos.Likelihood.Outer.CentreAverage

/-! Uniform derivative estimates and both raw primitive rows. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Differentiation preserves evenness of the derivative of an odd map. -/
theorem outer_fderiv_odd {K : Pos → Pos} (hd : Differentiable ℝ K)
    (ho : ∀ x, K (-x) = -K x) (x : Pos) :
    fderiv ℝ K (-x) = fderiv ℝ K x := by
  have h1 := (hd (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have h2 := (hd x).hasFDerivAt.neg
  have heq : (K ∘ fun y => -y) = fun y => -K y := funext ho
  rw [heq] at h1
  have he := h1.fderiv.symm.trans h2.fderiv
  apply ContinuousLinearMap.ext
  intro w
  have hh := congrArg (fun L : Pos →L[ℝ] Pos => L w) he
  simpa using hh

/-- Fubini estimate for an integrated derivative row. The dominating bound
provides integrability only; the tighter row bound is applied before time
integration. -/
theorem outer_integral_row (μ : Measure Phase) [IsProbabilityMeasure μ]
    {τ B L : ℝ} (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (U : Phase → ℝ → VelDual)
    (hU : ContinuousOn (Function.uncurry U) (univ ×ˢ Icc 0 τ))
    (hb : ∀ a u, u ∈ Icc 0 τ → ‖U a u‖ ≤ B)
    (hrow : ∀ u ∈ Icc 0 τ, (∫ a, ‖U a u‖ ∂μ) ≤ L) :
    (∫ a, ‖∫ u in Icc 0 τ, U a u‖ ∂μ) ≤ τ*L := by
  let ν : Measure ℝ := volume.restrict (Icc 0 τ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let F : Phase × ℝ → VelDual := fun p => U p.1 (tpClamp τ p.2)
  have hFc : Continuous F := hU.comp_continuous
    (continuous_fst.prodMk ((tpClamp_continuous τ).comp continuous_snd))
    (fun p => ⟨mem_univ _,tpClamp_mem hτ _⟩)
  have hFb : ∀ p, ‖F p‖ ≤ B := fun p => hb _ _ (tpClamp_mem hτ _)
  have hI : Integrable (fun p => ‖F p‖) (μ.prod ν) :=
    Integrable.of_bound hFc.norm.aestronglyMeasurable B
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hFb p)
  have hE (a : Phase) : (∫ u in Icc 0 τ, U a u) = ∫ u, F (a,u) ∂ν := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu; simp [F,tpClamp_of_mem hu]
  have hIntm : Measurable (fun a => ∫ u, F (a,u) ∂ν) :=
    hFc.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hInti : Integrable (fun a => ‖∫ u, F (a,u) ∂ν‖) μ := by
    refine Integrable.of_bound hIntm.norm.aestronglyMeasurable (B*τ) ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_integral_le_of_norm_le_const (μ:=ν) (ae_of_all _ fun u => hFb (a,u))).trans_eq ?_
    simp [Measure.real,ν,Real.volume_Icc,hτ]
  simp_rw [hE]
  calc _ ≤ ∫ a, ∫ u, ‖F (a,u)‖ ∂ν ∂μ :=
      integral_mono hInti hI.integral_prod_left (fun a => norm_integral_le_integral_norm _)
    _ = ∫ u, ∫ a, ‖F (a,u)‖ ∂μ ∂ν := integral_integral_swap hI
    _ ≤ ∫ _u, L ∂ν := by
      apply integral_mono_ae hI.integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      have he : (fun a => ‖F (a,u)‖) = fun a => ‖U a u‖ := by
        funext a; simp [F,tpClamp_of_mem hu]
      rw [show (∫ a, ‖F (a,u)‖ ∂μ) = ∫ a, ‖U a u‖ ∂μ from congrArg (fun g => ∫ a, g a ∂μ) he]
      exact hrow u hu
    _ = _ := by simp [integral_const,Measure.real,ν,Real.volume_Icc,hτ]

/-- Pointwise derivative estimate for the weighted integrand. -/
theorem outer_weightVel_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : Differentiable ℝ K)
    {ψ : ℝ → ℝ → Phase → Phase} {t τ : ℝ} (ht : averagingWindow T pad τ t)
    {L : ℝ} (hL : 0 ≤ L)
    (hψ : ∀ u ∈ Icc 0 τ, Differentiable ℝ (ψ (t+u) t))
    (hD : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => ψ (t+u) t (x,w)) v‖ ≤ L)
    (hX : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => (ψ (t+u) t (x,w)).1) v‖ ≤ u*L)
    (z z' : Phase) {u : ℝ} (hu : u ∈ Icc 0 τ) :
    let a := ψ (t+u) t z
    let b := ψ (t+u) t z'
    let d := a.1-b.1
    let m := min 1 (‖d‖+‖a.2-b.2‖)
    ‖outerWeightVel f K ψ t τ z z' u‖ ≤ C*L*‖K d‖ + 2*C*m*(‖fderiv ℝ K d‖*(u*L)) := by
  dsimp only
  have hs : t+u ∈ paddedWindow T pad := ht.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hw : |1-u/τ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(div_le_one ht.2.2).mpr hu.2, div_nonneg hu.1 ht.2.2.le]
  unfold outerWeightVel outerWeight
  rw [fderiv_const_mul, norm_smul, Real.norm_eq_abs]
  · refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
    exact outer_raw_velocity_bound hf hs hK (ψ (t+u) t) (hψ u hu) hL hu.1
      (hD u hu) (hX u hu) z z'
  · unfold pairScore
    exact (((((outer_score_spatial_bounds hf hs).1.differentiable one_ne_zero _).comp _
      ((hψ u hu (z.1,z.2)).comp _ (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt)).sub_const _).inner ℝ
      ((hK _).comp _ (((hψ u hu (z.1,z.2)).comp _
        (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt).fst.sub_const _)))


/-- A bounded measurable test has the same integral after deterministic
reference transport. -/
theorem outer_transport_integral {f : ℝ → Phase → ℝ}
    {t s : ℝ} {Φ : Phase → Phase} (hΦ : Measurable Φ)
    (hmap : (markLaw f t).map Φ = markLaw f s) {g : Phase → ℝ} (hg : Measurable g) :
    (∫ z, g (Φ z) ∂markLaw f t) = ∫ z, g z ∂markLaw f s := by
  rw [← hmap]
  exact (integral_map hΦ.aemeasurable hg.aestronglyMeasurable).symm

/-- Both instantaneous absolute rows of the raw derivative. -/
theorem outer_weightVel_rows {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    (hodd : ∀ x, K (-x) = -K x)
    {ψ : ℝ → ℝ → Phase → Phase} {t τ : ℝ} (ht : averagingWindow T pad τ t)
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => ψ (t+u) t (x,w)) v‖ ≤ L)
    (hX : ∀ u ∈ Icc 0 τ, ∀ x v, ‖fderiv ℝ (fun w : Pos => (ψ (t+u) t (x,w)).1) v‖ ≤ u*L)
    {A B S H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hKsup : ∀ y, ‖K y‖ ≤ S) (hDsup : ∀ y, ‖fderiv ℝ K y‖ ≤ H)
    {u : ℝ} (hu : u ∈ Icc 0 τ)
    (hmap : (markLaw f t).map (ψ (t+u) t) = markLaw f (t+u))
    (hKrow : ∀ x, (∫ z, ‖K (x-z.1)‖ ∂markLaw f (t+u)) ≤ A)
    (hDrow : ∀ x, (∫ z, ‖fderiv ℝ K (x-z.1)‖ ∂markLaw f (t+u)) ≤ B)
    (z : Phase) :
    (∫ z', ‖outerWeightVel f K ψ t τ z z' u‖ ∂markLaw f t) ≤ C*L*A+2*C*u*L*B ∧
      (∫ z', ‖outerWeightVel f K ψ t τ z' z u‖ ∂markLaw f t) ≤ C*L*A+2*C*u*L*B := by
  have hC := hf.C_pos
  have hu0 := hu.1
  have htW : t ∈ paddedWindow T pad := ht.2.1 ⟨le_rfl,by linarith [ht.2.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t htW).1
  have hψ (u : ℝ) (_ : u ∈ Icc 0 τ) : Differentiable ℝ (ψ (t+u) t) :=
    (hψC.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero
  have hDodd := outer_fderiv_odd (hK.differentiable one_ne_zero) hodd
  let Φ := ψ (t+u) t
  let m := markLaw f t
  let Q := fun a b : Phase => ‖outerWeightVel f K ψ t τ a b u‖
  let V := fun a b : Phase => C*L*‖K ((Φ a).1-(Φ b).1)‖ + 2*C*u*L*‖fderiv ℝ K ((Φ a).1-(Φ b).1)‖
  have hq (a b : Phase) : Q a b ≤ V a b := by
    have h := outer_weightVel_bound hf (hK.differentiable one_ne_zero) ht hL hψ hD hX a b hu
    dsimp [Q,V,Φ] at *
    refine h.trans ?_
    have hm : min 1 (‖(ψ (t+u) t a).1-(ψ (t+u) t b).1‖+‖(ψ (t+u) t a).2-(ψ (t+u) t b).2‖) ≤ 1 := min_le_left _ _
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*C by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ ‖fderiv ℝ K ((ψ (t+u) t a).1-(ψ (t+u) t b).1)‖*(u*L) by positivity)
    nlinarith only [hh']
  have hΦm : Measurable Φ := (hψC.continuous.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))).measurable
  have hKm : Measurable K := hK.continuous.measurable
  have hDm : Measurable (fderiv ℝ K) := (hK.continuous_fderiv one_ne_zero).measurable
  have hQm : Measurable (Function.uncurry Q) := by
    have hc := (outer_weight_continuous hf hK hψC ht).2
    have h := hc.comp_continuous (continuous_id.prodMk continuous_const)
      (fun p => ⟨mem_univ _,hu⟩)
    exact h.norm.measurable
  have hVsym (a b : Phase) : V a b = V b a := by
    unfold V
    rw [show (Φ a).1-(Φ b).1 = -((Φ b).1-(Φ a).1) by abel,hodd,norm_neg,hDodd]
  have hVs (a b : Phase) : 0 ≤ V a b := by unfold V; positivity [hf.C_pos,hu.1]
  have hVb (a b : Phase) : V a b ≤ C*L*S + 2*C*u*L*H := by
    unfold V
    exact add_le_add (mul_le_mul_of_nonneg_left (hKsup _) (by positivity))
      (mul_le_mul_of_nonneg_left (hDsup _) (by positivity))
  have hKrowI : Integrable (fun b => ‖K ((Φ z).1-(Φ b).1)‖) m :=
    Integrable.of_bound (hKm.comp (measurable_const.sub (measurable_fst.comp hΦm))).norm.aestronglyMeasurable S
      (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hKsup _)
  have hDrowI : Integrable (fun b => ‖fderiv ℝ K ((Φ z).1-(Φ b).1)‖) m :=
    Integrable.of_bound (hDm.comp (measurable_const.sub (measurable_fst.comp hΦm))).norm.aestronglyMeasurable H
      (ae_of_all _ fun b => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDsup _)
  have hVI : Integrable (V z) m := (hKrowI.const_mul _).add (hDrowI.const_mul _)
  have hQb (a b : Phase) : ‖Q a b‖ ≤ C*L*S+2*C*u*L*H := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hq a b).trans (hVb a b)
  have hQrowI : Integrable (Q z) m :=
    Integrable.of_bound (hQm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (ae_of_all _ (hQb z))
  have hQcolI : Integrable (fun a => Q a z) m :=
    Integrable.of_bound (hQm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _ (ae_of_all _ fun a => hQb a z)
  have hVIrow : (∫ b, V z b ∂m) ≤ C*L*A+2*C*u*L*B := by
    unfold V
    rw [integral_add (hKrowI.const_mul _) (hDrowI.const_mul _),integral_const_mul,integral_const_mul]
    have h1 := outer_transport_integral hΦm hmap
      (g:=fun a => ‖K ((Φ z).1-a.1)‖) (hKm.comp (measurable_const.sub measurable_fst)).norm
    have h2 := outer_transport_integral hΦm hmap
      (g:=fun a => ‖fderiv ℝ K ((Φ z).1-a.1)‖) (hDm.comp (measurable_const.sub measurable_fst)).norm
    change (C*L)*(∫ b, ‖K ((Φ z).1-(Φ b).1)‖ ∂markLaw f t)+
      (2*C*u*L)*(∫ b, ‖fderiv ℝ K ((Φ z).1-(Φ b).1)‖ ∂markLaw f t) ≤ _
    rw [h1,h2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hKrow (Φ z).1) (by positivity))
      (mul_le_mul_of_nonneg_left (hDrow (Φ z).1) (by positivity))
  refine ⟨(integral_mono hQrowI hVI (hq z)).trans hVIrow,?_⟩
  exact (integral_mono hQcolI hVI (fun a => (hq a z).trans_eq (hVsym a z))).trans hVIrow

end RepulsiveChaos
