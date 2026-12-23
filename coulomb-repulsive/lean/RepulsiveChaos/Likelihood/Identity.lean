module
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.Product
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- F4: reference one-mark law. Its probability and transport properties
follow from RepulsiveData and referenceFlow_exists. -/
noncomputable def markLaw (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  CoulombCutoff.initialMeasure (f t)

/-- The paper's spatial force convolution, not a prescribed mean field. -/
noncomputable def forceMean (K : Pos → Pos) (f : ℝ → Phase → ℝ)
    (t : ℝ) (x : Pos) : Pos :=
  ∫ z, K (x-z.1) ∂markLaw f t

noncomputable def pairScore (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (score f t z-score f t z') (K (z.1-z'.1))

noncomputable def centreKernel (μ : Measure Phase) (U : Phase → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  U z z' - (∫ a, U z a ∂μ) - (∫ a, U a z' ∂μ) +
    (∫ a, ∫ b, U a b ∂μ ∂μ)

noncomputable def centredScore (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) : Phase → Phase → ℝ :=
  centreKernel (markLaw f t) (pairScore f K t)

noncomputable def pairSum {N : ℕ} (S : Finset (Fin N))
    (U : Phase → Phase → ℝ) (Z : Config N) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), U (Z i) (Z j)

noncomputable def scoreSum {N : ℕ} (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) (Z : Config N) : ℝ :=
  charge N * pairSum Finset.univ (centredScore f K t) Z

noncomputable def likelihoodRate {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, inner ℝ (score f t (Z i)) (force δ σ Z i-E f t (Z i).1)

/-- F4: probability and measurable joint density of the one-mark reference law. -/
theorem markLaw_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, IsProbabilityMeasure (markLaw f t) ∧
      (∀ N : ℕ, productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t)) := by
  intro t ht
  refine ⟨⟨?_⟩, fun N => rfl⟩
  obtain ⟨hint, hone⟩ := hf.probability t ht
  rw [markLaw, CoulombCutoff.initialMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (hf.positive t ht z).le), hone, ENNReal.ofReal_one]

/-- F4: pointwise velocity integration by parts, including integrability. -/
theorem score_velocity_cancel {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume ∧
      (∫ v : Pos, f t (x,v) • score f t (x,v)) = 0 := by
  intro t ht x
  have hop : IsOpen (paddedWindow T pad) := isOpen_Ioo
  -- smoothness of the density in the joint variables
  have hsm : ∀ z : Phase, ContDiffAt ℝ 4 (f t) z := by
    intro z
    have hmem : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ nhds (t, z) :=
      (hop.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
    have h1 : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (t, z) := hf.smooth.contDiffAt hmem
    have h2 : ContDiffAt ℝ 4 (fun w : Phase => (t, w)) z := contDiffAt_const.prodMk contDiffAt_id
    exact h1.comp z h2
  set G : Pos → ℝ := fun v => f t (x,v) with hG
  have hGC : ContDiff ℝ 4 G := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hsm (x,v)).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hGd : ∀ v, HasFDerivAt G ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    fun v => ((hsm (x,v)).differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right x v)
  -- score is minus the gradient of the density in the velocity
  have hscore : ∀ v, f t (x,v) • score f t (x,v) = -gradient G v := by
    intro v
    have hpos : 0 < G v := hf.positive t ht (x,v)
    have hlog : HasFDerivAt (fun w => Real.log (G w)) ((G v)⁻¹ • fderiv ℝ G v) v :=
      (hGC.differentiable (by norm_num) v |>.hasFDerivAt).log hpos.ne'
    have hgl : gradient (fun w => Real.log (G w)) v = (G v)⁻¹ • gradient G v := by
      unfold gradient
      rw [hlog.fderiv, map_smul]
    change G v • score f t (x,v) = _
    unfold score
    change G v • -gradient (fun w => Real.log (G w)) v = _
    rw [hgl, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hC := hf.C_pos
  have hc := hf.c_pos
  have hbd1 : ∀ v : Pos, ‖fderiv ℝ (f t) (x,v)‖ ≤ C * Real.exp (-c*(‖x‖+‖v‖)) := by
    intro v
    have h := hf.density_derivatives t ht (x,v) 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hbd0 : ∀ v : Pos, ‖G v‖ ≤ C * Real.exp (-c*(‖x‖+‖v‖)) := by
    intro v
    have h := hf.density_derivatives t ht (x,v) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero] at h
  have hexp : Integrable (fun v : Pos => C * Real.exp (-c*‖x‖) * Real.exp (-(c*‖v‖))) volume :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul _
  have hexpb : ∀ v : Pos, C * Real.exp (-c*(‖x‖+‖v‖)) = C * Real.exp (-c*‖x‖) * Real.exp (-(c*‖v‖)) := by
    intro v
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hgradnorm : ∀ v : Pos, ‖gradient G v‖ ≤ ‖fderiv ℝ (f t) (x,v)‖ := by
    intro v
    unfold gradient
    rw [LinearIsometryEquiv.norm_map, (hGd v).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
    calc ‖fderiv ℝ (f t) (x,v)‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ ‖fderiv ℝ (f t) (x,v)‖ * 1 :=
          mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) (x,v)‖ := mul_one _
  have hGcont : Continuous (gradient G) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hGC.continuous_fderiv (by norm_num))
  have hgint : Integrable (gradient G) volume := by
    refine Integrable.mono' hexp hGcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    exact (hgradnorm v).trans ((hbd1 v).trans (le_of_eq (hexpb v)))
  have hGint : Integrable G volume := by
    refine Integrable.mono' hexp hGC.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    exact (hbd0 v).trans (le_of_eq (hexpb v))
  have hfun : (fun v : Pos => f t (x,v) • score f t (x,v)) = fun v => -gradient G v := funext hscore
  have hint : Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume := by
    rw [hfun]; exact hgint.neg
  refine ⟨hint, ?_⟩
  rw [hfun, integral_neg, neg_eq_zero]
  set w := ∫ v, gradient G v with hw
  have hw0 : inner ℝ w w = 0 := by
    calc inner ℝ w w = ∫ v, inner ℝ w (gradient G v) := (integral_inner hgint w).symm
      _ = ∫ v, fderiv ℝ G v w := by
          congr 1
          funext v
          rw [real_inner_comm (gradient G v) w]
          unfold gradient
          rw [InnerProductSpace.toDual_symm_apply]
      _ = 0 := by
          have hint' : Integrable (fun v => fderiv ℝ G v w) volume := by
            have : (fun v => fderiv ℝ G v w) = fun v => inner ℝ (gradient G v) w := by
              funext v
              unfold gradient
              rw [InnerProductSpace.toDual_symm_apply]
            rw [this]
            exact hgint.inner_const w
          have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
            (f := fun _ : Pos => (1:ℝ)) (g := G) (v := w)
            (by simp)
            (by simp only [one_mul]; exact hint')
            (by simp only [one_mul]; exact hGint)
            (fun _ _ => differentiableAt_const _)
            (fun x _ => hGC.differentiable (by norm_num) x)
          simpa using key
  exact inner_self_eq_zero.1 hw0

/-- The density `f t` is continuous and `C^4` in the phase variable on the padded window. -/
lemma dens_contDiffAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ContDiffAt ℝ 4 (f t) z := by
  have hop : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hmem : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ nhds (t, z) :=
    (hop.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
  have h1 : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (t, z) := hf.smooth.contDiffAt hmem
  have h2 : ContDiffAt ℝ 4 (fun w : Phase => (t, w)) z := contDiffAt_const.prodMk contDiffAt_id
  exact h1.comp z h2

lemma dens_contDiff {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) :=
  contDiff_iff_contDiffAt.2 fun z => dens_contDiffAt hf ht z

lemma dens_fderiv_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at h

lemma dens_val_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h

lemma phase_exp_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-c*(‖z.1‖+‖z.2‖))) volume := by
  have h1 := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have h2 : Integrable (fun z : Pos × Pos => Real.exp (-(c*‖z.1‖)) * Real.exp (-(c*‖z.2‖)))
      (volume.prod volume) := h1.mul_prod h1
  rw [Measure.volume_eq_prod]
  refine h2.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- `f_t(z) ∇_v score` identity: `f • score = -∇_v f` (partial in the velocity). -/
lemma fscore_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z • score f t z =
      -(InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  obtain ⟨x, v⟩ := z
  have hGd : HasFDerivAt (fun w : Pos => f t (x,w))
      ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    ((dens_contDiffAt hf ht (x,v)).differentiableAt (by norm_num)).hasFDerivAt.comp v
      (hasFDerivAt_prodMk_right x v)
  have hpos : 0 < f t (x,v) := hf.positive t ht (x,v)
  have hlog := hGd.log hpos.ne'
  have hgl : gradient (fun w => Real.log (f t (x,w))) v =
      (f t (x,v))⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) (x,v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    unfold gradient
    rw [hlog.fderiv, map_smul]
  change f t (x,v) • score f t (x,v) = _
  unfold score
  change f t (x,v) • -gradient (fun w => Real.log (f t (x,w))) v = _
  rw [hgl, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

lemma fscore_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => f t z • score f t z) := by
  have hD : Continuous (fderiv ℝ (f t)) :=
    (dens_contDiff hf ht).continuous_fderiv (by norm_num)
  have hK : Continuous (fun z : Phase => (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    hD.clm_comp continuous_const
  have hS : Continuous (fun z : Phase => -(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hK).neg
  refine hS.congr fun z => ?_
  exact (fscore_eq hf ht z).symm

lemma score_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Continuous (fun z : Phase => score f t z) := by
  have hc : Continuous (f t) := (dens_contDiff hf ht).continuous
  have hpos : Continuous (fun z : Phase => (f t z)⁻¹) :=
    hc.inv₀ fun z => (hf.positive t ht z).ne'
  have := hpos.smul (fscore_continuous hf ht)
  refine this.congr fun z => ?_
  show (f t z)⁻¹ • (f t z • score f t z) = score f t z
  rw [smul_smul, inv_mul_cancel₀ (hf.positive t ht z).ne', one_smul]

lemma fscore_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z • score f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
  rw [fscore_eq hf ht z, norm_neg, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
  calc ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ ‖fderiv ℝ (f t) z‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
    _ = ‖fderiv ℝ (f t) z‖ := mul_one _

lemma fscore_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun z : Phase => f t z • score f t z) volume := by
  refine Integrable.mono' ((phase_exp_integrable hf.c_pos).const_mul C)
    (fscore_continuous hf ht).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  exact (fscore_norm_le hf ht z).trans (dens_fderiv_bound hf ht z)

lemma mark_integral_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → ℝ) :
    ∫ z, g z ∂(markLaw f t) = ∫ z, f t z * g z := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le, smul_eq_mul, mul_comm]

lemma mark_integrable_iff {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → ℝ) :
    Integrable g (markLaw f t) ↔ Integrable (fun z => f t z * g z) volume := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integrable_withDensity_iff (dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have : (fun x => g x * (ENNReal.ofReal (f t x)).toReal) = fun x => f t x * g x := by
    funext x
    rw [ENNReal.toReal_ofReal (hf.positive t ht x).le]
    ring
  rw [this]

lemma score_norm_markIntegrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (fun z => ‖score f t z‖) (markLaw f t) := by
  rw [mark_integrable_iff hf ht]
  refine (fscore_integrable hf ht).norm.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z), mul_comm]

/-- Velocity cancellation under a space-dependent test vector: the phase integral of
`⟪f • score, k(x)⟫` vanishes for bounded measurable `k`. -/
lemma vel_fubini {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (k : Pos → Pos) (hk : Measurable k) (M : ℝ) (hM : ∀ x, ‖k x‖ ≤ M) :
    ∫ z : Phase, inner ℝ (f t z • score f t z) (k z.1) = 0 := by
  have hint : Integrable (fun z : Phase => inner ℝ (f t z • score f t z) (k z.1)) volume := by
    refine Integrable.mono' ((fscore_integrable hf ht).norm.mul_const M)
      (Measurable.inner (fscore_continuous hf ht).measurable (hk.comp measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hslice : ∀ x : Pos, ∫ y : Pos, inner ℝ (f t (x,y) • score f t (x,y)) (k x) = 0 := by
    intro x
    calc ∫ y : Pos, inner ℝ (f t (x,y) • score f t (x,y)) (k x)
        = ∫ y : Pos, inner ℝ (k x) (f t (x,y) • score f t (x,y)) := by
          congr 1; funext y; rw [real_inner_comm]
      _ = inner ℝ (k x) (∫ y : Pos, f t (x,y) • score f t (x,y)) :=
          integral_inner (score_velocity_cancel hf t ht x).1 (k x)
      _ = 0 := by rw [(score_velocity_cancel hf t ht x).2, inner_zero_right]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp only [hslice, integral_zero]

lemma forceMean_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) :
    Measurable (forceMean K f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hF : Measurable (fun p : Pos × Phase => K (p.1 - p.2.1)) :=
    hKm.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable

lemma forceMean_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (x : Pos) :
    ‖forceMean K f t x‖ ≤ M := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := M)
    (Filter.Eventually.of_forall fun z => hM (x - z.1))
  simpa [forceMean] using this

/-- The pair kernel of the centred score is symmetric when `K` is odd. -/
lemma pairScore_symm (f : ℝ → Phase → ℝ) (K : Pos → Pos) (hKodd : ∀ x, K (-x) = -K x)
    (t : ℝ) (z z' : Phase) : pairScore f K t z z' = pairScore f K t z' z := by
  unfold pairScore
  have h1 : z'.1 - z.1 = -(z.1 - z'.1) := by abel
  have h2 : score f t z' - score f t z = -(score f t z - score f t z') := by abel
  rw [h1, hKodd, h2, inner_neg_left, inner_neg_right, neg_neg]

/-- Combinatorial identity for pair sums of `s i + s j`. -/
lemma pair_sum_comb {N : ℕ} (s : Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (s i + s j) =
      ((N:ℝ) - 1) * ∑ i, s i := by
  have hI : ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    intro i; ext j; simp
  simp only [hI]
  have hA : ∑ i, ∑ j, (if i < j then s i + s j else 0) =
      ∑ i, ∑ j, (if j < i then s i + s j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
  have hsplit : ∑ i, ∑ j, (s i + s j) =
      ∑ i, ∑ j, (if i < j then s i + s j else 0) + ∑ i, ∑ j, (if j < i then s i + s j else 0)
        + ∑ i, ∑ j, (if i = j then s i + s j else 0) := by
    have hpt : ∀ i j : Fin N, (s i + s j) =
        (if i < j then s i + s j else 0) + (if j < i then s i + s j else 0)
          + (if i = j then s i + s j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, ne_of_lt h, not_lt.2 h.le]
      · subst h; simp
      · simp [h, ne_of_gt h, not_lt.2 h.le]
    calc ∑ i, ∑ j, (s i + s j) = ∑ i, ∑ j, ((if i < j then s i + s j else 0)
          + (if j < i then s i + s j else 0) + (if i = j then s i + s j else 0)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hT : ∑ i, ∑ j, (s i + s j) = 2 * (N:ℝ) * ∑ i, s i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  have hD : ∑ i, ∑ j, (if i = j then s i + s j else 0) = 2 * ∑ i, s i := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, two_mul, Finset.sum_add_distrib]
  have hfilt : ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (s i + s j) =
      ∑ i, ∑ j, (if i < j then s i + s j else 0) := by
    simp only [Finset.sum_filter]
  rw [hfilt]
  linarith [hsplit, hT, hD, hA]

lemma score_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (fun z : Phase => score f t z) :=
  (score_continuous hf ht).measurable

lemma pair_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) :
    Measurable (fun p : Phase × Phase => pairScore f K t p.1 p.2) := by
  unfold pairScore
  have hS := score_measurable hf ht
  refine Measurable.inner ((hS.comp measurable_fst).sub (hS.comp measurable_snd))
    (hKm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

lemma score_mark_integrable_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    Integrable (fun z => inner ℝ (score f t z) (forceMean K f t z.1)) (markLaw f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  refine Integrable.mono' ((score_norm_markIntegrable hf ht).mul_const M)
    (Measurable.inner (score_measurable hf ht)
      ((forceMean_measurable hf ht K hKm).comp measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (forceMean_norm_le hf ht K M hM _) (norm_nonneg _)

lemma s_integral_zero {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    ∫ z, inner ℝ (score f t z) (forceMean K f t z.1) ∂(markLaw f t) = 0 := by
  rw [mark_integral_eq hf ht (fun z => inner ℝ (score f t z) (forceMean K f t z.1))]
  have : (fun z => f t z * inner ℝ (score f t z) (forceMean K f t z.1)) =
      fun z => inner ℝ (f t z • score f t z) (forceMean K f t z.1) := by
    funext z; rw [real_inner_smul_left]
  rw [this]
  exact vel_fubini hf ht (forceMean K f t) (forceMean_measurable hf ht K hKm) M
    (forceMean_norm_le hf ht K M hM)

lemma pair_integrable_right {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    Integrable (fun z' => pairScore f K t z z') (markLaw f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hb : Integrable (fun z' : Phase => (‖score f t z‖ + ‖score f t z'‖) * M) (markLaw f t) :=
    ((integrable_const ‖score f t z‖).add (score_norm_markIntegrable hf ht)).mul_const M
  refine Integrable.mono' hb
    ((pair_measurable hf ht K hKm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => ?_)
  show ‖inner ℝ (score f t z - score f t z') (K (z.1 - z'.1))‖ ≤ (‖score f t z‖ + ‖score f t z'‖) * M
  calc ‖inner ℝ (score f t z - score f t z') (K (z.1 - z'.1))‖
      ≤ ‖score f t z - score f t z'‖ * ‖K (z.1 - z'.1)‖ := norm_inner_le_norm _ _
    _ ≤ ‖score f t z - score f t z'‖ * M := mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    _ ≤ (‖score f t z‖ + ‖score f t z'‖) * M :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) ((norm_nonneg _).trans (hM 0))

lemma pair_integral_right {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    ∫ z', pairScore f K t z z' ∂(markLaw f t) = inner ℝ (score f t z) (forceMean K f t z.1) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hk : Measurable (fun z' : Phase => K (z.1 - z'.1)) :=
    hKm.comp (measurable_const.sub measurable_fst)
  have hkint : Integrable (fun z' : Phase => K (z.1 - z'.1)) (markLaw f t) :=
    Integrable.of_bound hk.aestronglyMeasurable M (Filter.Eventually.of_forall fun z' => hM _)
  have I1 : Integrable (fun z' : Phase => inner ℝ (score f t z) (K (z.1 - z'.1))) (markLaw f t) := by
    refine Integrable.mono' (integrable_const (‖score f t z‖ * M))
      (Measurable.inner measurable_const hk).aestronglyMeasurable (Filter.Eventually.of_forall fun z' => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have I2 : Integrable (fun z' : Phase => inner ℝ (score f t z') (K (z.1 - z'.1))) (markLaw f t) := by
    refine Integrable.mono' ((score_norm_markIntegrable hf ht).mul_const M)
      (Measurable.inner (score_measurable hf ht) hk).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hA : ∫ z', inner ℝ (score f t z) (K (z.1 - z'.1)) ∂(markLaw f t) =
      inner ℝ (score f t z) (forceMean K f t z.1) := by
    rw [integral_inner hkint (score f t z)]
    rfl
  have hzero2 : ∫ z', inner ℝ (score f t z') (K (z.1 - z'.1)) ∂(markLaw f t) = 0 := by
    rw [mark_integral_eq hf ht (fun z' => inner ℝ (score f t z') (K (z.1 - z'.1)))]
    have : (fun z' => f t z' * inner ℝ (score f t z') (K (z.1 - z'.1))) =
        fun z' => inner ℝ (f t z' • score f t z') (K (z.1 - z'.1)) := by
      funext z'; rw [real_inner_smul_left]
    rw [this]
    exact vel_fubini hf ht (fun y => K (z.1 - y)) (hKm.comp (measurable_const.sub measurable_id)) M
      (fun y => hM _)
  unfold pairScore
  simp only [inner_sub_left]
  rw [integral_sub I1 I2, hA, hzero2, sub_zero]

lemma pair_double_zero {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    ∫ z, ∫ z', pairScore f K t z z' ∂(markLaw f t) ∂(markLaw f t) = 0 := by
  have h : ∀ z, ∫ z', pairScore f K t z z' ∂(markLaw f t) =
      inner ℝ (score f t z) (forceMean K f t z.1) := fun z => pair_integral_right hf ht K hKm M hM z
  simp only [h]
  exact s_integral_zero hf ht K hKm M hM

lemma centred_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (z z' : Phase) :
    centredScore f K t z z' = pairScore f K t z z' -
      inner ℝ (score f t z) (forceMean K f t z.1) - inner ℝ (score f t z') (forceMean K f t z'.1) := by
  have h1 : ∫ a, pairScore f K t z a ∂(markLaw f t) = inner ℝ (score f t z) (forceMean K f t z.1) :=
    pair_integral_right hf ht K hKm M hM z
  have h2 : ∫ a, pairScore f K t a z' ∂(markLaw f t) = inner ℝ (score f t z') (forceMean K f t z'.1) := by
    have : (fun a => pairScore f K t a z') = fun a => pairScore f K t z' a := by
      funext a; exact pairScore_symm f K hKodd t a z'
    rw [this]
    exact pair_integral_right hf ht K hKm M hM z'
  have h3 := pair_double_zero hf ht K hKm M hM
  unfold centredScore centreKernel
  rw [h1, h2, h3]
  ring

lemma centred_symm {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (z z' : Phase) : centredScore f K t z z' = centredScore f K t z' z := by
  rw [centred_eq hf ht K hKm hKodd M hM z z', centred_eq hf ht K hKm hKodd M hM z' z,
    pairScore_symm f K hKodd t z z']
  ring

lemma centred_zero_mean {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (z : Phase) : ∫ z', centredScore f K t z z' ∂(markLaw f t) = 0 := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have I1 := pair_integrable_right hf ht K hKm M hM z
  have I2 : Integrable (fun _ : Phase => inner ℝ (score f t z) (forceMean K f t z.1)) (markLaw f t) :=
    integrable_const _
  have I3 := score_mark_integrable_bound hf ht K hKm M hM
  have hJ : Integrable (fun z' : Phase => pairScore f K t z z' -
      inner ℝ (score f t z) (forceMean K f t z.1)) (markLaw f t) := I1.sub I2
  have hfun : (fun z' => centredScore f K t z z') = fun z' =>
      (pairScore f K t z z' - inner ℝ (score f t z) (forceMean K f t z.1)) -
        inner ℝ (score f t z') (forceMean K f t z'.1) := by
    funext z'; exact centred_eq hf ht K hKm hKodd M hM z z'
  rw [hfun, integral_sub hJ I3, integral_sub I1 I2, integral_const,
    pair_integral_right hf ht K hKm M hM z, s_integral_zero hf ht K hKm M hM]
  simp

lemma centred_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (z : Phase) :
    Integrable (centredScore f K t z) (markLaw f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hfun : centredScore f K t z = fun z' => pairScore f K t z z' -
      inner ℝ (score f t z) (forceMean K f t z.1) - inner ℝ (score f t z') (forceMean K f t z'.1) := by
    funext z'; exact centred_eq hf ht K hKm hKodd M hM z z'
  rw [hfun]
  exact ((pair_integrable_right hf ht K hKm M hM z).sub (integrable_const _)).sub
    (score_mark_integrable_bound hf ht K hKm M hM)

lemma centred_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) :
    Measurable (Function.uncurry (centredScore f K t)) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hU : Measurable (fun p : Phase × Phase => pairScore f K t p.1 p.2) :=
    pair_measurable hf ht K hKm
  have hA : Measurable (fun z : Phase => ∫ a, pairScore f K t z a ∂(markLaw f t)) :=
    (hU.stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable
  have hB : Measurable (fun z' : Phase => ∫ a, pairScore f K t a z' ∂(markLaw f t)) :=
    ((hU.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable
  have hfun : Function.uncurry (centredScore f K t) =
      fun p : Phase × Phase => ((pairScore f K t p.1 p.2 - ∫ a, pairScore f K t p.1 a ∂(markLaw f t))
        - ∫ a, pairScore f K t a p.2 ∂(markLaw f t)) +
        ∫ a, ∫ b, pairScore f K t a b ∂(markLaw f t) ∂(markLaw f t) := rfl
  rw [hfun]
  exact (((hU.sub (hA.comp measurable_fst)).sub (hB.comp measurable_snd)).add measurable_const)

/-- The score sum in terms of pair sums (algebra of the centring identity). -/
lemma scoreSum_formula {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    {N : ℕ} (Z : Config N) (hN : 1 ≤ N) :
    scoreSum f K t Z =
      (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
      (1-charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) := by
  set s : Fin N → ℝ := fun i => inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) with hs
  have hI : ∀ i : Fin N, Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by
    intro i; ext j; simp
  have hcN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsum : scoreSum f K t Z = charge N * ∑ i, ∑ j ∈ Finset.Ioi i,
      (pairScore f K t (Z i) (Z j) - (s i + s j)) := by
    unfold scoreSum pairSum
    simp only [hI]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [centred_eq hf ht K hKm hKodd M hM (Z i) (Z j)]
    simp only [hs]
    ring
  have hc : charge N * (N:ℝ) = 1 := inv_mul_cancel₀ hcN
  rw [hsum]
  simp only [Finset.sum_sub_distrib]
  rw [pair_sum_comb s]
  linear_combination (-(∑ i, s i)) * hc

lemma centredScore_facts_proof {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    ∀ t ∈ paddedWindow T pad,
      Measurable (Function.uncurry (centredScore f K t)) ∧
      (∀ z, Integrable (pairScore f K t z) (markLaw f t) ∧
        (∫ z', pairScore f K t z z' ∂markLaw f t) =
          inner ℝ (score f t z) (forceMean K f t z.1)) ∧
      (∫ z, ∫ z', pairScore f K t z z' ∂markLaw f t ∂markLaw f t) = 0 ∧
      (∀ z z', centredScore f K t z z' = centredScore f K t z' z) ∧
      (∀ z, Integrable (centredScore f K t z) (markLaw f t) ∧
        (∫ z', centredScore f K t z z' ∂markLaw f t) = 0) ∧
      (∀ {N : ℕ} (Z : Config N), 1 ≤ N →
        scoreSum f K t Z =
          (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
          (1-charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)) := by
  obtain ⟨M, _hM0, hM⟩ := hKb
  intro t ht
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  refine ⟨centred_measurable hf ht K hKm, fun z =>
      ⟨pair_integrable_right hf ht K hKm M hM z, pair_integral_right hf ht K hKm M hM z⟩,
    pair_double_zero hf ht K hKm M hM, fun z z' => centred_symm hf ht K hKm hKodd M hM z z',
    fun z => ⟨centred_integrable hf ht K hKm hKodd M hM z, centred_zero_mean hf ht K hKm hKodd M hM z⟩,
    fun {N} Z hN => scoreSum_formula hf ht K hKm hKodd M hM Z hN⟩

/-- F4: exact symmetric projection formula for any bounded odd force.
Uses score_velocity_cancel. Joint measurability and boundedness guarantee
all centring integrals are genuine; no derivative of the particle density. -/
theorem centredScore_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    ∀ t ∈ paddedWindow T pad,
      Measurable (Function.uncurry (centredScore f K t)) ∧
      (∀ z, Integrable (pairScore f K t z) (markLaw f t) ∧
        (∫ z', pairScore f K t z z' ∂markLaw f t) =
          inner ℝ (score f t z) (forceMean K f t z.1)) ∧
      (∫ z, ∫ z', pairScore f K t z z' ∂markLaw f t ∂markLaw f t) = 0 ∧
      (∀ z z', centredScore f K t z z' = centredScore f K t z' z) ∧
      (∀ z, Integrable (centredScore f K t z) (markLaw f t) ∧
        (∫ z', centredScore f K t z z' ∂markLaw f t) = 0) ∧
      (∀ {N : ℕ} (Z : Config N), 1 ≤ N →
        scoreSum f K t Z =
          (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
          (1-charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)) :=
  centredScore_facts_proof hf K hKm hKodd hKb

/-- F4: cutoff bias from oddness and gradient of the spatial density. -/
theorem cutoff_mean_bias (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad, ∀ ε σ : ℝ, 0 < ε → ε ≤ 1 → 0 < σ → σ < 1 →
      ∀ x, Integrable (fun z => coreForce ε σ (x-z.1)) (markLaw f t) ∧
        ‖forceMean (coreForce ε σ) f t x-E f t x‖ ≤ B*ε^2 := by
  sorry

/-- F4: exact derivative from the density version (F3) and VP equation, then O(1)
bias from cutoff_mean_bias; uniform in the absolute velocities and N. -/
theorem likelihood_identity (δ σ T pad C c : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ N : ℕ, 1 ≤ N →
      (∀ Z : Config N, likelihood δ σ f 0 Z = 0) ∧
      (∀ (Z : Config N), Z ∈ goodInitial δ σ →
        ∀ t ∈ Icc 0 T,
          HasDerivAt (fun u => likelihood δ σ f u Z)
            (likelihoodRate δ σ f t (particleFlow δ σ t Z)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |likelihoodRate δ σ f t Z -
           scoreSum f (coreForce (coreRadius δ N) σ) t Z| ≤ B) ∧
      (∀ (Z : Config N), ∀ t ∈ Icc 0 T,
        |likelihood δ σ f t Z| ≤ B * (N:ℝ) * (coreRadius δ N)⁻¹^2 * t) := by
  sorry

end RepulsiveChaos
