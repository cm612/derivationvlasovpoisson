module
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.Product
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import RepulsiveChaos.Likelihood.IdentityProof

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

/-! ### Cutoff bias helpers (F4) -/

lemma coul_neg (ω : ℝ) (x : Pos) :
    CoulombCutoff.coulombKernel ω (-x) = -CoulombCutoff.coulombKernel ω x := by
  unfold CoulombCutoff.coulombKernel
  rw [norm_neg, smul_neg]

lemma coul_norm (x : Pos) :
    ‖CoulombCutoff.coulombKernel 1 x‖ = (‖x‖ ^ 3)⁻¹ * ‖x‖ := by
  unfold CoulombCutoff.coulombKernel
  rw [norm_smul, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity)]

lemma coul_measurable : Measurable (CoulombCutoff.coulombKernel 1 : Pos → Pos) := by
  unfold CoulombCutoff.coulombKernel
  exact ((measurable_norm.pow_const 3).inv.const_mul 1).smul measurable_id

lemma core_zero' (ε σ : ℝ) : coreForce ε σ 0 = 0 := by
  simp [coreForce]

lemma core_neg' (ε σ : ℝ) (x : Pos) : coreForce ε σ (-x) = -coreForce ε σ x := by
  by_cases hx : x = 0
  · subst hx; simp [core_zero']
  · have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
    unfold coreForce
    rw [if_neg hx, if_neg hx']
    by_cases hc : ε ≤ ‖x‖
    · rw [if_pos hc, if_pos (by rwa [norm_neg]), coul_neg]
    · rw [if_neg hc, if_neg (by rwa [norm_neg]), norm_neg, smul_neg]

lemma core_of_ge {ε σ : ℝ} {x : Pos} (hε : 0 < ε) (hx : ε ≤ ‖x‖) :
    coreForce ε σ x = CoulombCutoff.coulombKernel 1 x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  unfold coreForce; rw [if_neg hx0, if_pos hx]

lemma core_measurable (ε σ : ℝ) : Measurable (coreForce ε σ) := by
  have hD : Measurable (fun x : Pos => (ε ^ (-3:ℝ) * (‖x‖ / ε) ^ (-σ)) • x) :=
    (((measurable_norm.div_const ε).pow_const (-σ)).const_mul _).smul measurable_id
  unfold coreForce
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (Measurable.ite (measurableSet_le measurable_const measurable_norm) coul_measurable hD)

/-- Core inequality for `0 < ‖x‖ < ε`. -/
lemma core_small_bounds {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) {x : Pos}
    (hx0 : x ≠ 0) (hxε : ‖x‖ < ε) :
    ‖coreForce ε σ x‖ = (ε ^ 3)⁻¹ * (‖x‖ / ε) ^ (-σ) * ‖x‖ ∧
      (‖x‖ / ε) ^ (-σ) * (‖x‖ / ε) ≤ 1 ∧ (‖x‖ / ε) ^ (-σ) * (‖x‖ / ε) ^ 3 ≤ 1 := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu0 : 0 < ‖x‖ / ε := div_pos hs hε
  have hu1 : ‖x‖ / ε ≤ 1 := by rw [div_le_one hε]; exact hxε.le
  have e3 : ε ^ (-3:ℝ) = (ε ^ 3)⁻¹ := by
    rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
  refine ⟨?_, ?_, ?_⟩
  · unfold coreForce
    rw [if_neg hx0, if_neg (not_le.mpr hxε), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hu0.le _)), e3]
  · rw [← Real.rpow_add_one hu0.ne']
    exact Real.rpow_le_one hu0.le hu1 (by linarith)
  · rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
    exact Real.rpow_le_one hu0.le hu1 (by push_cast; linarith)

lemma core_norm_le_coul {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ ‖CoulombCutoff.coulombKernel 1 x‖ := by
  by_cases hx0 : x = 0
  · subst hx0; simp [core_zero', CoulombCutoff.coulombKernel]
  by_cases hxε : ε ≤ ‖x‖
  · rw [core_of_ge hε hxε]
  · push_neg at hxε
    obtain ⟨hn, hP, hP3⟩ := core_small_bounds hε hσ0 hσ1 hx0 hxε
    have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hn, coul_norm]
    set u := ‖x‖ / ε with hu
    have hu0 : 0 < u := div_pos hs hε
    have hsu : ‖x‖ = u * ε := by rw [hu, div_mul_cancel₀ _ hε.ne']
    have key1 : u ^ (-σ) ≤ (u ^ 3)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]; linarith
    have hε3 : 0 ≤ (ε ^ 3)⁻¹ := by positivity
    apply mul_le_mul_of_nonneg_right _ hs.le
    rw [hsu, mul_pow, mul_inv]
    calc (ε ^ 3)⁻¹ * u ^ (-σ) ≤ (ε ^ 3)⁻¹ * (u ^ 3)⁻¹ := mul_le_mul_of_nonneg_left key1 hε3
      _ = (u ^ 3)⁻¹ * (ε ^ 3)⁻¹ := mul_comm _ _

lemma core_norm_le_eps {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ (ε ^ 2)⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; simp [core_zero']; positivity
  by_cases hxε : ε ≤ ‖x‖
  · rw [core_of_ge hε hxε, coul_norm]
    have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h2 : (‖x‖ ^ 3)⁻¹ * ‖x‖ = (‖x‖ ^ 2)⁻¹ := by
      field_simp
    rw [h2]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hxε 2)
  · push_neg at hxε
    obtain ⟨hn, hP, _⟩ := core_small_bounds hε hσ0 hσ1 hx0 hxε
    rw [hn]
    have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu0 : 0 < ‖x‖ / ε := div_pos hs hε
    have hsu : ‖x‖ = (‖x‖ / ε) * ε := by rw [div_mul_cancel₀ _ hε.ne']
    have h2 : (ε ^ 3)⁻¹ * (‖x‖ / ε) ^ (-σ) * ‖x‖ = (ε ^ 2)⁻¹ * ((‖x‖ / ε) ^ (-σ) * (‖x‖ / ε)) := by
      rw [hsu]; field_simp
    rw [h2]
    calc (ε ^ 2)⁻¹ * ((‖x‖ / ε) ^ (-σ) * (‖x‖ / ε)) ≤ (ε ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (ε ^ 2)⁻¹ := mul_one _

lemma core_integrable_mark {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : Pos) :
    Integrable (fun z => coreForce ε σ (x - z.1)) (markLaw f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  exact Integrable.of_bound
    ((core_measurable ε σ).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
    ((ε ^ 2)⁻¹) (Filter.Eventually.of_forall fun z => core_norm_le_eps hε hσ0 hσ1 _)

lemma mark_integral_eq_vec {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → Pos) :
    ∫ z, g z ∂(markLaw f t) = ∫ z, f t z • g z := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

lemma phase_probability_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1

lemma rho_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (CoulombCutoff.spatialDensity f t) := by
  have hint := phase_probability_integrable hf ht
  rw [Measure.volume_eq_prod] at hint
  exact hint.integral_prod_left

lemma dens_fderiv_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖fderiv ℝ (f t) (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  calc ‖fderiv ℝ (f t) (y, v)‖ ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := dens_fderiv_bound hf ht (y, v)
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

lemma dens_val_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖f t (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  rw [Real.norm_of_nonneg (hf.positive t ht (y, v)).le]
  calc f t (y, v) ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := dens_val_bound hf ht (y, v)
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

lemma slice_integrable' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v)) := by
  refine Integrable.mono' ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    ((((dens_contDiff hf ht).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => dens_val_bound' hf ht y v)

lemma rho_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖CoulombCutoff.spatialDensity f t y‖ ≤ |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
  unfold CoulombCutoff.spatialDensity
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    (Filter.Eventually.of_forall fun v => dens_val_bound' hf ht y v)

lemma rho_lip' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y y' : Pos) :
    ‖CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y'‖ ≤
      |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
  have hdiff : CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y' =
      ∫ v : Pos, (f t (y, v) - f t (y', v)) :=
    (integral_sub (slice_integrable' hf ht y) (slice_integrable' hf ht y')).symm
  rw [hdiff]
  have hmv : ∀ v : Pos, ‖f t (y, v) - f t (y', v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ := by
    intro v
    have hg : ∀ x : Pos, HasFDerivAt (fun w : Pos => f t (w, v))
        ((fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := fun x =>
      ((dens_contDiffAt hf ht (x, v)).differentiableAt (by norm_num)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x v)
    have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
    have hbd : ∀ x ∈ (Set.univ : Set Pos),
        ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
      intro x _
      calc ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖
          = ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ := by
            rw [(hg x).fderiv]
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 := mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
        _ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
            rw [mul_one]; exact dens_fderiv_bound' hf ht x v
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Pos => f t (w, v))
      (C := |C| * Real.exp (-(c * ‖v‖))) (s := Set.univ)
      (fun x _ => (hg x).differentiableAt) hbd convex_univ (Set.mem_univ y') (Set.mem_univ y)
    exact this
  calc ‖∫ v : Pos, (f t (y, v) - f t (y', v))‖
      ≤ ∫ v : Pos, |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ :=
        norm_integral_le_of_norm_le
          (((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|).mul_const _)
          (Filter.Eventually.of_forall hmv)
    _ = |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
        rw [integral_mul_const, integral_const_mul]

lemma rho_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) := by
  have hc : Continuous (f t) := (dens_contDiff hf ht).continuous
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

lemma core_conv_integrable {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ρ : Pos → ℝ) (hρ : Integrable ρ) (x : Pos) :
    Integrable (fun y => ρ y • coreForce ε σ (x - y)) := by
  refine Integrable.mono' (hρ.norm.mul_const ((ε ^ 2)⁻¹))
    (hρ.aestronglyMeasurable.smul
      ((core_measurable ε σ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (core_norm_le_eps hε hσ0 hσ1 _) (norm_nonneg _)

lemma forceMean_eq_spatial {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : Pos) :
    forceMean (coreForce ε σ) f t x =
      ∫ y, CoulombCutoff.spatialDensity f t y • coreForce ε σ (x - y) := by
  have hint : Integrable (fun z : Phase => f t z • coreForce ε σ (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((phase_probability_integrable hf ht).norm.mul_const ((ε ^ 2)⁻¹))
      ((((dens_contDiff hf ht).continuous).aestronglyMeasurable).smul
        ((core_measurable ε σ).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (core_norm_le_eps hε hσ0 hσ1 _) (norm_nonneg _)
  unfold forceMean
  rw [mark_integral_eq_vec hf ht]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y
  exact integral_smul_const (fun v => f t (y, v)) (coreForce ε σ (x - y))

noncomputable def biasKernel (ε σ : ℝ) (r : Pos) : Pos :=
  coreForce ε σ r - CoulombCutoff.coulombKernel 1 r

lemma biasKernel_measurable (ε σ : ℝ) : Measurable (biasKernel ε σ) :=
  (core_measurable ε σ).sub coul_measurable

lemma biasKernel_norm_le {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (r : Pos) :
    ‖biasKernel ε σ r‖ ≤ (Metric.ball (0 : Pos) ε).indicator
      (fun r => 2 * ‖CoulombCutoff.coulombKernel 1 r‖) r := by
  by_cases hr : ‖r‖ < ε
  · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hr)]
    unfold biasKernel
    have := core_norm_le_coul hε hσ0 hσ1 r
    calc ‖coreForce ε σ r - CoulombCutoff.coulombKernel 1 r‖
        ≤ ‖coreForce ε σ r‖ + ‖CoulombCutoff.coulombKernel 1 r‖ := norm_sub_le _ _
      _ ≤ 2 * ‖CoulombCutoff.coulombKernel 1 r‖ := by linarith
  · rw [Set.indicator_of_notMem (fun h => hr (mem_ball_zero_iff.1 h))]
    simp [biasKernel, core_of_ge hε (not_lt.1 hr)]

lemma biasKernel_integrable {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Integrable (biasKernel ε σ) := by
  refine Integrable.mono'
    (IntegrableOn.integrable_indicator
      (show IntegrableOn (fun r : Pos => 2 * ‖CoulombCutoff.coulombKernel 1 r‖) (Metric.ball (0 : Pos) ε)
          (volume : Measure Pos) from
        ((CoulombCutoff.integrableOn_coulombKernel_ball 1 hε).norm).const_mul 2) measurableSet_ball)
    (biasKernel_measurable ε σ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => biasKernel_norm_le hε hσ0 hσ1 r)

lemma biasKernel_odd (ε σ : ℝ) (r : Pos) : biasKernel ε σ (-r) = -biasKernel ε σ r := by
  unfold biasKernel
  rw [core_neg', coul_neg]
  abel

lemma biasKernel_integral_zero (ε σ : ℝ) : ∫ r, biasKernel ε σ r = 0 := by
  have h := integral_neg_eq_self (biasKernel ε σ) (volume : Measure Pos)
  simp only [biasKernel_odd, integral_neg] at h
  have h2 : (2:ℝ) • ∫ r, biasKernel ε σ r = 0 := by
    calc (2:ℝ) • ∫ r, biasKernel ε σ r = (∫ r, biasKernel ε σ r) + ∫ r, biasKernel ε σ r :=
          two_smul ℝ _
      _ = -(∫ r, biasKernel ε σ r) + ∫ r, biasKernel ε σ r := by rw [h]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma bias_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ : ℝ} (hε : 0 < ε) (hσ0 : 0 < σ) (hσ1 : σ < 1) (x : Pos) :
    ‖forceMean (coreForce ε σ) f t x - E f t x‖ ≤
      8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ε ^ 2 := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hLdef]; exact mul_nonneg (abs_nonneg C) (integral_nonneg fun v => (Real.exp_pos _).le)
  have hlip : ∀ y y' : Pos, ‖CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y'‖
      ≤ L * ‖y - y'‖ := fun y y' => by
    rw [hLdef]; exact rho_lip' hf ht y y'
  have hρb : ∀ y : Pos, ‖CoulombCutoff.spatialDensity f t y‖ ≤ L := fun y => by
    rw [hLdef]; exact rho_bound' hf ht y
  have hρint := rho_integrable hf ht
  have hρm := rho_measurable hf ht
  have hcoreI := core_conv_integrable hε hσ0 hσ1 _ hρint x
  have hcoulI := CoulombCutoff.integrable_kernelConv_integrand 1 hρint (R := L)
    (fun y => by rw [← Real.norm_eq_abs]; exact hρb y) x
  rw [forceMean_eq_spatial hf ht hε hσ0 hσ1 x]
  show ‖(∫ y, CoulombCutoff.spatialDensity f t y • coreForce ε σ (x - y)) -
      ∫ y, CoulombCutoff.spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y)‖ ≤ _
  rw [← integral_sub hcoreI hcoulI]
  have hD : ∀ y : Pos, CoulombCutoff.spatialDensity f t y • coreForce ε σ (x - y) -
      CoulombCutoff.spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y) =
      CoulombCutoff.spatialDensity f t y • biasKernel ε σ (x - y) := fun y => by
    rw [← smul_sub]; rfl
  simp only [hD]
  have hsub := integral_sub_left_eq_self
    (fun y => CoulombCutoff.spatialDensity f t y • biasKernel ε σ (x - y)) (volume : Measure Pos) x
  simp only [sub_sub_cancel] at hsub
  rw [← hsub]
  have gb_int : Integrable ((Metric.ball (0 : Pos) ε).indicator
      (fun r => (2 * L * ε) * ‖CoulombCutoff.coulombKernel 1 r‖)) :=
    IntegrableOn.integrable_indicator
      (show IntegrableOn (fun r : Pos => (2 * L * ε) * ‖CoulombCutoff.coulombKernel 1 r‖)
        (Metric.ball (0 : Pos) ε) (volume : Measure Pos) from
        ((CoulombCutoff.integrableOn_coulombKernel_ball 1 hε).norm).const_mul (2 * L * ε))
      measurableSet_ball
  have diff_bound : ∀ r : Pos,
      ‖(CoulombCutoff.spatialDensity f t (x - r) - CoulombCutoff.spatialDensity f t x) •
        biasKernel ε σ r‖ ≤ (Metric.ball (0 : Pos) ε).indicator
        (fun r => (2 * L * ε) * ‖CoulombCutoff.coulombKernel 1 r‖) r := by
    intro r
    rw [norm_smul]
    by_cases hr : ‖r‖ < ε
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hr)]
      have ha : ‖CoulombCutoff.spatialDensity f t (x - r) - CoulombCutoff.spatialDensity f t x‖
          ≤ L * ε := by
        have h1 := hlip (x - r) x
        have hn : ‖(x - r) - x‖ = ‖r‖ := by rw [sub_sub_cancel_left, norm_neg]
        rw [hn] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hr.le hL0)
      have hb := biasKernel_norm_le hε hσ0 hσ1 r
      rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hr)] at hb
      exact mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hL0 hε.le)
        |>.trans_eq (by ring)
    · rw [Set.indicator_of_notMem (fun h => hr (mem_ball_zero_iff.1 h))]
      simp [biasKernel, core_of_ge hε (not_lt.1 hr)]
  have hdiff_int : Integrable (fun r => (CoulombCutoff.spatialDensity f t (x - r) -
      CoulombCutoff.spatialDensity f t x) • biasKernel ε σ r) :=
    Integrable.mono' gb_int
      ((((hρm.comp (measurable_const.sub measurable_id)).sub measurable_const).smul
        (biasKernel_measurable ε σ)).aestronglyMeasurable)
      (Filter.Eventually.of_forall diff_bound)
  have hpart : ∫ r, CoulombCutoff.spatialDensity f t (x - r) • biasKernel ε σ r =
      ∫ r, (CoulombCutoff.spatialDensity f t (x - r) - CoulombCutoff.spatialDensity f t x) •
        biasKernel ε σ r := by
    have e : (fun r => CoulombCutoff.spatialDensity f t (x - r) • biasKernel ε σ r) =
        fun r => (CoulombCutoff.spatialDensity f t (x - r) - CoulombCutoff.spatialDensity f t x) •
          biasKernel ε σ r + CoulombCutoff.spatialDensity f t x • biasKernel ε σ r := by
      funext r; rw [← add_smul, sub_add_cancel]
    rw [e, integral_add hdiff_int (show Integrable (fun r => CoulombCutoff.spatialDensity f t x • biasKernel ε σ r)
      from (biasKernel_integrable hε hσ0 hσ1).smul (CoulombCutoff.spatialDensity f t x)), integral_smul, biasKernel_integral_zero,
      smul_zero, add_zero]
  rw [hpart]
  calc ‖∫ r, (CoulombCutoff.spatialDensity f t (x - r) - CoulombCutoff.spatialDensity f t x) •
        biasKernel ε σ r‖
      ≤ ∫ r, (Metric.ball (0 : Pos) ε).indicator
          (fun r => (2 * L * ε) * ‖CoulombCutoff.coulombKernel 1 r‖) r :=
        norm_integral_le_of_norm_le gb_int (Filter.Eventually.of_forall diff_bound)
    _ = 8 * Real.pi * L * ε ^ 2 := by
        rw [integral_indicator measurableSet_ball, integral_const_mul,
          CoulombCutoff.integral_norm_coulombKernel_ball 1 hε]
        simp only [abs_one]
        ring
    _ = 8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ε ^ 2 := by rw [hLdef]

/-- F4: cutoff bias from oddness and gradient of the spatial density. -/
theorem cutoff_mean_bias (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad, ∀ ε σ : ℝ, 0 < ε → ε ≤ 1 → 0 < σ → σ < 1 →
      ∀ x, Integrable (fun z => coreForce ε σ (x-z.1)) (markLaw f t) ∧
        ‖forceMean (coreForce ε σ) f t x-E f t x‖ ≤ B*ε^2 := by
  have h0 : 0 ≤ |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
    mul_nonneg (abs_nonneg C) (integral_nonneg fun v => (Real.exp_pos _).le)
  have h1 : 0 ≤ 8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) h0
  refine ⟨8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) + 1, by linarith, ?_⟩
  intro f hf t ht ε σ hε _hε1 hσ0 hσ1 x
  refine ⟨core_integrable_mark hf ht hε hσ0 hσ1 x, ?_⟩
  calc ‖forceMean (coreForce ε σ) f t x - E f t x‖
      ≤ 8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ε ^ 2 :=
        bias_bound hf ht hε hσ0 hσ1 x
    _ ≤ (8 * Real.pi * (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) + 1) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)

lemma likelihoodRate_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    {u : ℝ} (hu : u ∈ paddedWindow T pad) (Z : Config N) :
    |∑ i, inner ℝ (score f u (Z i)) (force δ σ Z i - E f u (Z i).1)| ≤
      (N:ℝ) * (C * (1 + C) * ((coreRadius δ N)^2)⁻¹) := by
  have hε0 := coreRadius_pos' δ hN
  have hε1 := coreRadius_le_one' hδ' hN
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (score_E_bounds hf hu (0, 0)).1
  set M := ((coreRadius δ N)^2)⁻¹ with hMdef
  have hM1 : 1 ≤ M := by
    rw [hMdef, one_le_inv₀ (by positivity)]
    exact pow_le_one₀ hε0.le hε1
  calc |∑ i, inner ℝ (score f u (Z i)) (force δ σ Z i - E f u (Z i).1)|
      ≤ ∑ i, |inner ℝ (score f u (Z i)) (force δ σ Z i - E f u (Z i).1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, C * (1 + C) * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hs := (score_E_bounds hf hu (Z i)).1
        have hE := (score_E_bounds hf hu (Z i)).2
        have hF : ‖force δ σ Z i‖ ≤ M := by
          unfold force CoulombCutoff.particleForce
          exact force_sum_norm_le hN _ (core_norm_le_eps hε0 hσ hσ') (fun j => (Z j).1) i
        have hFE : ‖force δ σ Z i - E f u (Z i).1‖ ≤ M + C :=
          (norm_sub_le _ _).trans (add_le_add hF hE)
        have hab := abs_real_inner_le_norm (score f u (Z i)) (force δ σ Z i - E f u (Z i).1)
        have hsn := norm_nonneg (score f u (Z i))
        calc |inner ℝ (score f u (Z i)) (force δ σ Z i - E f u (Z i).1)|
            ≤ ‖score f u (Z i)‖ * ‖force δ σ Z i - E f u (Z i).1‖ := hab
          _ ≤ C * (M + C) := mul_le_mul hs hFE (norm_nonneg _) hCnn
          _ ≤ C * (1 + C) * M := by nlinarith [mul_nonneg (mul_nonneg hCnn hCnn) (sub_nonneg.2 hM1)]
    _ = (N:ℝ) * (C * (1 + C) * M) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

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
  obtain ⟨B₀, hB₀, hbias⟩ := cutoff_mean_bias T pad C c
  have hBpos : (0:ℝ) < 2 * (|C| + 1) ^ 2 * (B₀ + 1) :=
    mul_pos (mul_pos two_pos (by positivity)) (by linarith)
  refine ⟨2 * (|C| + 1) ^ 2 * (B₀ + 1), hBpos, ?_⟩
  intro f hf N hN
  refine ⟨fun Z => likelihood_zero hf hN hσ hσ' Z, ?_, ?_, ?_⟩
  · intro Z hZ t ht
    exact likelihood_hasDerivAt hf hN hσ hσ' hZ (mem_window_of_Icc hf ht)
  · intro t ht Z
    have htw : t ∈ paddedWindow T pad := mem_window_of_Icc hf ht
    have hε0 := coreRadius_pos' δ hN
    have hε1 := coreRadius_le_one' hδ' hN
    have hε2 : (coreRadius δ N)^2 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hNε := coreRadius_mul_sq_le hδ' hN
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (score_E_bounds hf htw (0, 0)).1
    have hq : 0 < charge N := by
      unfold charge; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
    have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hF : ∑ i, inner ℝ (score f t (Z i))
        (charge N • ∑ j ∈ Finset.univ.erase i, coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1))
        = charge N * ∑ i, ∑ j ∈ Finset.Ioi i,
            pairScore f (coreForce (coreRadius δ N) σ) t (Z i) (Z j) :=
      pair_force_sum (coreForce (coreRadius δ N) σ) (core_neg' _ _)
        (fun i => score f t (Z i)) (fun i => (Z i).1) (charge N)
    have hsf := scoreSum_formula hf htw (coreForce (coreRadius δ N) σ)
      (core_measurable _ _) (core_neg' _ _) ((coreRadius δ N)^2)⁻¹
      (core_norm_le_eps hε0 hσ hσ') Z hN
    have hrate : likelihoodRate δ σ f t Z =
        ∑ i, inner ℝ (score f t (Z i))
          (charge N • ∑ j ∈ Finset.univ.erase i, coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1))
        - ∑ i, inner ℝ (score f t (Z i)) (E f t (Z i).1) := by
      unfold likelihoodRate force CoulombCutoff.particleForce charge
      simp only [inner_sub_right, Finset.sum_sub_distrib]
    have hdiff : likelihoodRate δ σ f t Z - scoreSum f (coreForce (coreRadius δ N) σ) t Z =
        ∑ i, inner ℝ (score f t (Z i))
          (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1)
        - charge N * ∑ i, inner ℝ (score f t (Z i))
          (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1) := by
      rw [hrate, hsf, hF]
      simp only [inner_sub_right, Finset.sum_sub_distrib]
      ring
    have hGE : ∀ i, ‖forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1‖
        ≤ B₀ * (coreRadius δ N)^2 :=
      fun i => (hbias f hf t htw (coreRadius δ N) σ hε0 hε1 hσ hσ' (Z i).1).2
    have hs : ∀ i, ‖score f t (Z i)‖ ≤ C := fun i => (score_E_bounds hf htw (Z i)).1
    have hG : ∀ i, ‖forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1‖ ≤ C + B₀ := by
      intro i
      have h3 : ‖forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1‖
          ≤ ‖forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1‖
            + ‖E f t (Z i).1‖ := by
        have := norm_add_le (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1)
          (E f t (Z i).1)
        simpa using this
      have h4 : B₀ * (coreRadius δ N)^2 ≤ B₀ := mul_le_of_le_one_right hB₀.le hε2
      linarith [hGE i, (score_E_bounds hf htw (Z i)).2]
    have hA : |∑ i, inner ℝ (score f t (Z i))
        (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1)| ≤ C * B₀ := by
      have h1 : |∑ i, inner ℝ (score f t (Z i))
          (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1 - E f t (Z i).1)|
          ≤ ∑ _i : Fin N, C * (B₀ * (coreRadius δ N)^2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hs i) (hGE i) (norm_nonneg _) hC0))
      have h2 : ∑ _i : Fin N, C * (B₀ * (coreRadius δ N)^2)
          = (N:ℝ) * (C * (B₀ * (coreRadius δ N)^2)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : (N:ℝ) * (C * (B₀ * (coreRadius δ N)^2)) ≤ C * B₀ := by
        have := mul_le_mul_of_nonneg_left hNε (mul_nonneg hC0 hB₀.le)
        nlinarith [this]
      linarith
    have hb : |∑ i, inner ℝ (score f t (Z i))
        (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1)| ≤ (N:ℝ) * (C * (C + B₀)) := by
      have h1 : |∑ i, inner ℝ (score f t (Z i))
          (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1)|
          ≤ ∑ _i : Fin N, C * (C + B₀) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hs i) (hG i) (norm_nonneg _) hC0))
      have h2 : ∑ _i : Fin N, C * (C + B₀) = (N:ℝ) * (C * (C + B₀)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    have hbc : |charge N * ∑ i, inner ℝ (score f t (Z i))
        (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1)| ≤ C * (C + B₀) := by
      rw [abs_mul, abs_of_pos hq]
      calc charge N * |∑ i, inner ℝ (score f t (Z i))
            (forceMean (coreForce (coreRadius δ N) σ) f t (Z i).1)|
          ≤ charge N * ((N:ℝ) * (C * (C + B₀))) := mul_le_mul_of_nonneg_left hb hq.le
        _ = C * (C + B₀) := by unfold charge; field_simp
    have hfin : C * B₀ + C * (C + B₀) ≤ 2 * (|C| + 1) ^ 2 * (B₀ + 1) := by
      rw [abs_of_nonneg hC0]
      nlinarith [mul_nonneg hC0 hB₀.le, mul_nonneg (mul_nonneg hC0 hC0) hB₀.le,
        sq_nonneg C, mul_nonneg hC0 hC0]
    rw [hdiff]
    refine (abs_sub _ _).trans ?_
    linarith [hA, hbc, hfin]
  · intro Z t ht
    by_cases hZ : Z ∈ goodInitial δ σ
    · have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun u => likelihood δ σ f u Z)
        (f' := fun u => ∑ i, inner ℝ (score f u (particleFlow δ σ u Z i))
          (force δ σ (particleFlow δ σ u Z) i - E f u (particleFlow δ σ u Z i).1))
        (C := (N:ℝ) * (C * (1 + C) * ((coreRadius δ N)^2)⁻¹))
        (a := 0) (b := t)
        (fun x hx => (likelihood_hasDerivAt hf hN hσ hσ' hZ
          (mem_window_of_Icc hf ⟨hx.1, hx.2.trans ht.2⟩)).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact likelihoodRate_norm_le hf hN hδ' hσ hσ'
            (mem_window_of_Icc hf ⟨hx.1, hx.2.le.trans ht.2⟩) (particleFlow δ σ x Z))
        t ⟨ht.1, le_rfl⟩
      have hL : |likelihood δ σ f t Z| ≤
          (N:ℝ) * (C * (1 + C) * ((coreRadius δ N)^2)⁻¹) * t := by
        have h := hmv
        simp only [likelihood_zero hf hN hσ hσ' Z, sub_zero, Real.norm_eq_abs] at h
        exact h
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (score_E_bounds hf
        (mem_window_of_Icc hf ⟨le_rfl, hf.T_pos.le⟩) (0, 0)).1
      have hCB : C * (1 + C) ≤ 2 * (|C| + 1) ^ 2 * (B₀ + 1) := by
        rw [abs_of_nonneg hC0]
        nlinarith [mul_nonneg hC0 hB₀.le, sq_nonneg (C + 1), mul_nonneg (sq_nonneg (C + 1)) hB₀.le]
      have hNMt : 0 ≤ (N:ℝ) * ((coreRadius δ N)^2)⁻¹ * t :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (inv_nonneg.2 (sq_nonneg _))) ht.1
      rw [inv_pow]
      nlinarith [mul_le_mul_of_nonneg_right hCB hNMt]
    · unfold likelihood
      rw [if_neg hZ, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hBpos.le (Nat.cast_nonneg N)) (sq_nonneg _)) ht.1

end RepulsiveChaos
