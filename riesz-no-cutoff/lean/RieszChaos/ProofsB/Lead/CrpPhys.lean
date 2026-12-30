module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.Lead.CrpCov
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.ECM1TimeIntegral
public import RieszChaos.Proofs.Centring

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

/-- Physical-variable kernel product at times `r` and `r + h` (no densities). -/
noncomputable def crpR (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r h : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f r z - velocityScore f r z', regularisedKernel 2 χ d (position z - position z')⟫_ℝ *
    ⟪velocityScore f (r + h) (Φ (r + h) r z) - velocityScore f (r + h) (Φ (r + h) r z'),
      regularisedKernel 2 χ d (position (Φ (r + h) r z) - position (Φ (r + h) r z'))⟫_ℝ

/-- The physical integrand with the densities `f_r(z) f_r(z')`. -/
noncomputable def crpG (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r h : ℝ) (z z' : Phase) : ℝ :=
  f r z * f r z' * crpR χ d f Φ r h z z'

/-- Continuity of `z ↦ Φ_{t,s} z` for `t, s` in the soft interval. -/
lemma crp_flow_cont {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) {t s : ℝ}
    (ht : t ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => Φ t s z) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have c1 : ContinuousOn (fun z : Phase => Φ t 0 z) Set.univ :=
    (hΦ.contDiffOn.continuousOn).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨ht, Set.mem_univ _⟩)
  have c2 : ContinuousOn (fun z : Phase => Φ 0 s z) Set.univ :=
    (hΦ.contDiffOn_backward.continuousOn).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨hs, Set.mem_univ _⟩)
  have c1' := continuousOn_univ.1 c1
  have c2' := continuousOn_univ.1 c2
  have heq : (fun z : Phase => Φ t s z) = fun z => Φ t 0 (Φ 0 s z) := by
    funext z
    exact (hΦ.composition t ht 0 h0 s hs z).symm
  rw [heq]
  exact c1'.comp c2'

/-- Measurability of the physical kernel product. -/
lemma crp_R_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => crpR χ d f Φ r h p.1 p.2) := by
  have hψ : Measurable (fun z : Phase => velocityScore f r z) :=
    (ecm1_score_continuous hb hT0 hr).measurable
  have hψ' : Measurable (fun z : Phase => velocityScore f (r + h) z) :=
    (ecm1_score_continuous hb hT0 hrh).measurable
  have hΦ' : Measurable (fun z : Phase => Φ (r + h) r z) :=
    (crp_flow_cont hΦ hT0 hrh hr).measurable
  have hK : Measurable (regularisedKernel 2 χ d) := RieszChaos.Proofs.pr_regKernel_measurable (α := 2) hχ hd
  have hpos : Measurable (fun z : Phase => position z) := measurable_fst
  have hA : Measurable (fun p : Phase × Phase => velocityScore f r p.1 - velocityScore f r p.2) :=
    (hψ.comp measurable_fst).sub (hψ.comp measurable_snd)
  have hB : Measurable (fun p : Phase × Phase =>
      velocityScore f (r + h) (Φ (r + h) r p.1) - velocityScore f (r + h) (Φ (r + h) r p.2)) :=
    (hψ'.comp (hΦ'.comp measurable_fst)).sub (hψ'.comp (hΦ'.comp measurable_snd))
  have hC : Measurable (fun p : Phase × Phase => regularisedKernel 2 χ d (position p.1 - position p.2)) :=
    hK.comp ((hpos.comp measurable_fst).sub (hpos.comp measurable_snd))
  have hD : Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ d (position (Φ (r + h) r p.1) - position (Φ (r + h) r p.2))) :=
    hK.comp ((hpos.comp (hΦ'.comp measurable_fst)).sub (hpos.comp (hΦ'.comp measurable_snd)))
  exact (hA.inner hC).mul (hB.inner hD)

/-- Bounded regularised kernel: `‖K^d(x)‖ ≤ (d^2)⁻¹` for `d > 0`. -/
lemma crp_kernel_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (x : Pos) :
    ‖regularisedKernel 2 χ d x‖ ≤ (d ^ 2)⁻¹ := by
  by_cases hx : ‖x‖ ≤ d
  · have h1 : χ (‖x‖ / d) = 1 :=
      hχ.eq_one _ (div_nonneg (norm_nonneg _) hd.le) ((div_le_one hd).2 hx)
    rw [regularisedKernel_of_pos hd, h1, sub_self, zero_smul, norm_zero]
    positivity
  · have hx' : d ≤ ‖x‖ := le_of_lt (not_le.1 hx)
    have h2 := norm_regularisedKernel_two_le hχ hd x
    have h3 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    refine h2.trans ?_
    rw [h3]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hx' 2)

/-- Attraction part with the odd kernel: the symmetrised raw kernel is a difference. -/
lemma crp_sym_eq_raw {χ : ℝ → ℝ} {d : ℝ} (hd : 0 < d) {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (t : ℝ) (z z' : Phase) :
    regRawPulledBackKernel χ d f Φ t z z' + regRawPulledBackKernel χ d f Φ t z' z =
      ⟪velocityScore f t (Φ t 0 z) - velocityScore f t (Φ t 0 z'),
        regularisedKernel 2 χ d (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ := by
  unfold regRawPulledBackKernel
  rw [show position (Φ t 0 z') - position (Φ t 0 z) = -(position (Φ t 0 z) - position (Φ t 0 z'))
    by abel, RieszChaos.ProofsB.M6.m4_regularisedKernel_neg (α := 2) (χ := χ) hd, inner_neg_right, inner_sub_left]
  ring

/-- The symmetrised product at times `r` and `r + h`, pulled back to time `r`. -/
lemma crp_sym_mul {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hd : 0 < d) {r h : ℝ}
    (hr : r ∈ softTimeInterval T0) (hrh : r + h ∈ softTimeInterval T0) (z z' : Phase) :
    crsSym χ d f Φ r z z' * crsSym χ d f Φ (r + h) z z' =
      crpR χ d f Φ r h (Φ r 0 z) (Φ r 0 z') := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  unfold crsSym
  rw [crp_sym_eq_raw hd r z z', crp_sym_eq_raw hd (r + h) z z']
  unfold crpR
  rw [hΦ.composition (r + h) hrh r hr 0 h0 z, hΦ.composition (r + h) hrh r hr 0 h0 z']

/-- The product of two density measures at time `r` is the density `f_r ⊗ f_r`. -/
lemma crp_nu_prod {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) :
    (vlasovMeasure f r).prod (vlasovMeasure f r) =
      (volume : Measure (Phase × Phase)).withDensity
        (fun p => ENNReal.ofReal (f r p.1) * ENNReal.ofReal (f r p.2)) := by
  have hF : Measurable (fun z : Phase => ENNReal.ofReal (f r z)) := ecm1_density_measurable hb hr
  have hD : Measurable (fun p : Phase × Phase => ENNReal.ofReal (f r p.1) * ENNReal.ofReal (f r p.2)) :=
    (hF.comp measurable_fst).mul (hF.comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hG]
  have hGF : Measurable (fun p : Phase × Phase => ENNReal.ofReal (f r p.2) * G p) :=
    (hF.comp measurable_snd).mul hG
  unfold vlasovMeasure
  rw [lintegral_prod _ hG.aemeasurable]
  have h1 : ∀ x : Phase, ∫⁻ y, G (x, y) ∂(volume.withDensity fun z => ENNReal.ofReal (f r z)) =
      ∫⁻ y, ENNReal.ofReal (f r y) * G (x, y) := fun x =>
    lintegral_withDensity_eq_lintegral_mul _ hF (hG.comp (measurable_const.prodMk measurable_id))
  simp_rw [h1]
  rw [lintegral_withDensity_eq_lintegral_mul _ hF hGF.lintegral_prod_right']
  have h2 : ∀ x : Phase, ENNReal.ofReal (f r x) * ∫⁻ y, ENNReal.ofReal (f r y) * G (x, y) =
      ∫⁻ y, ENNReal.ofReal (f r x) * (ENNReal.ofReal (f r y) * G (x, y)) := fun x =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [Pi.mul_apply]
  simp_rw [h2]
  rw [Measure.volume_eq_prod]
  have hm : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (f r p.1) * (ENNReal.ofReal (f r p.2) * G p)) :=
    (hF.comp measurable_fst).mul ((hF.comp measurable_snd).mul hG)
  refine (lintegral_prod (fun p : Phase × Phase =>
    ENNReal.ofReal (f r p.1) * (ENNReal.ofReal (f r p.2) * G p)) hm.aemeasurable).symm.trans ?_
  exact lintegral_congr fun p => by rw [mul_assoc]

/-- Integral against the density product measure. -/
lemma crp_nu_integral {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) {r : ℝ}
    (hr : r ∈ softTimeInterval T0) (G : Phase × Phase → ℝ) (hG : Measurable G) :
    ∫ p, G p ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) =
      ∫ p : Phase × Phase, f r p.1 * f r p.2 * G p := by
  have hF : Measurable (fun z : Phase => ENNReal.ofReal (f r z)) := ecm1_density_measurable hb hr
  have hD : Measurable (fun p : Phase × Phase => ENNReal.ofReal (f r p.1) * ENNReal.ofReal (f r p.2)) :=
    (hF.comp measurable_fst).mul (hF.comp measurable_snd)
  rw [crp_nu_prod hb hr, integral_withDensity_eq_integral_toReal_smul hD
    (ae_of_all _ fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) G]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h1 := SoftProfileCoulomb.positive_at hb hr p.1
  have h2 := SoftProfileCoulomb.positive_at hb hr p.2
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1.le, ENNReal.toReal_ofReal h2.le]

/-- Transport of the two-particle integral from time `0` to time `r`. -/
lemma crp_transport {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    ∫ p : Phase × Phase, crsSym χ d f Φ r p.1 p.2 * crsSym χ d f Φ (r + h) p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      ∫ p : Phase × Phase, crpR χ d f Φ r h p.1 p.2 ∂((vlasovMeasure f r).prod (vlasovMeasure f r)) := by
  have hP : MeasurePreserving (Prod.map (Φ r 0) (Φ r 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ((vlasovMeasure f r).prod (vlasovMeasure f r)) :=
    (hΦ.pushes_measure r hr).prod (hΦ.pushes_measure r hr)
  have hR := crp_R_measurable hb hΦ hT0 hχ hd hr hrh
  rw [← hP.map_eq, integral_map hP.measurable.aemeasurable hR.aestronglyMeasurable]
  congr 1
  funext p
  exact crp_sym_mul hΦ hT0 hd hr hrh p.1 p.2

/-- Pointwise: the physical integrand is `h^4` times `G` at the change of variables. -/
lemma crp_phys_eq_G (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r h : ℝ) (hh : 0 < h) (p : CrsVar) :
    crsPhys χ d f Φ r h p = h ^ 4 * crpG χ d f Φ r h (crp_T h p).1 (crp_T h p).2 := by
  have hne : h ≠ 0 := hh.ne'
  unfold crsPhys crpG crpR crp_T crsSnd crsY position
  simp only [real_inner_smul_right, Prod.mk.eta, sub_sub_cancel, smul_inv_smul₀ hne, crsSnd]
  ring

lemma crp_G_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => crpG χ d f Φ r h p.1 p.2) := by
  have hmeasf : Measurable (fun z : Phase => f r z) :=
    (hb.regularity.slice_contDiff r hr).continuous.measurable
  exact ((hmeasf.comp measurable_fst).mul (hmeasf.comp measurable_snd)).mul
    (crp_R_measurable hb hΦ hT0 hχ hd hr hrh)

lemma crp_inner_bound {A M : ℝ} (a k : Pos) (ha : ‖a‖ ≤ A) (hk : ‖k‖ ≤ M) :
    |⟪a, k⟫_ℝ| ≤ A * M :=
  (abs_real_inner_le_norm a k).trans
    (mul_le_mul ha hk (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- Uniform bound on the kernel product, from the score bound `B`. -/
lemma crp_R_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ}
    (hB : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hr : r ∈ softTimeInterval T0) (hrh : r + h ∈ softTimeInterval T0) (z z' : Phase) :
    |crpR χ d f Φ r h z z'| ≤ (2 * B * (d ^ 2)⁻¹) * (2 * B * (d ^ 2)⁻¹) := by
  unfold crpR
  rw [abs_mul]
  have hM : 0 ≤ (d ^ 2)⁻¹ := by positivity
  apply mul_le_mul
  · exact crp_inner_bound _ _
      (by linarith [norm_sub_le (velocityScore f r z) (velocityScore f r z'), hB r hr z, hB r hr z'])
      (crp_kernel_bound hχ hd _)
  · exact crp_inner_bound _ _
      (by
        linarith [norm_sub_le (velocityScore f (r + h) (Φ (r + h) r z))
          (velocityScore f (r + h) (Φ (r + h) r z')),
          hB (r + h) hrh (Φ (r + h) r z), hB (r + h) hrh (Φ (r + h) r z')])
      (crp_kernel_bound hχ hd _)
  · exact abs_nonneg _
  · positivity

/-- The physical-variable integrand `G` is integrable on `Phase × Phase`. -/
lemma crp_G_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ} (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    Integrable (fun p : Phase × Phase => crpG χ d f Φ r h p.1 p.2) volume := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hb
  have hfint : Integrable (fun p : Phase × Phase => f r p.1 * f r p.2)
      (volume : Measure (Phase × Phase)) := by
    rw [Measure.volume_eq_prod]
    exact MeasureTheory.Integrable.mul_prod (hb.classical.integrable r hr) (hb.classical.integrable r hr)
  refine Integrable.mono' (hfint.const_mul ((2 * B * (d ^ 2)⁻¹) * (2 * B * (d ^ 2)⁻¹)))
    (crp_G_measurable hb hΦ hT0 hχ hd hr hrh).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have h1 := SoftProfileCoulomb.positive_at hb hr p.1
  have h2 := SoftProfileCoulomb.positive_at hb hr p.2
  calc ‖crpG χ d f Φ r h p.1 p.2‖ = f r p.1 * f r p.2 * |crpR χ d f Φ r h p.1 p.2| := by
        unfold crpG
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
    _ ≤ f r p.1 * f r p.2 * ((2 * B * (d ^ 2)⁻¹) * (2 * B * (d ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (crp_R_bound hB0 hχ hd hB hr hrh _ _) (by positivity)
    _ = (2 * B * (d ^ 2)⁻¹) * (2 * B * (d ^ 2)⁻¹) * (f r p.1 * f r p.2) := by ring

/-- The identity `h ∫ S S' = ∫ crsPhys` (change of variables and density transport). -/
lemma crp_identity {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) (hd : 0 < d) {r h : ℝ} (hh : 0 < h) (hr : r ∈ softTimeInterval T0)
    (hrh : r + h ∈ softTimeInterval T0) :
    h * ∫ p : Phase × Phase, crsSym χ d f Φ r p.1 p.2 * crsSym χ d f Φ (r + h) p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) =
      ∫ p : CrsVar, crsPhys χ d f Φ r h p := by
  rw [crp_transport hb hΦ hT0 hχ hd hr hrh,
    crp_nu_integral hb hr (fun p => crpR χ d f Φ r h p.1 p.2)
      (crp_R_measurable hb hΦ hT0 hχ hd hr hrh)]
  have hGm := crp_G_measurable hb hΦ hT0 hχ hd hr hrh
  have hI : ∫ p : CrsVar, crpG χ d f Φ r h (crp_T h p).1 (crp_T h p).2 =
      (h ^ 3)⁻¹ * ∫ z : Phase × Phase, crpG χ d f Φ r h z.1 z.2 :=
    crp_integral hh (fun z : Phase × Phase => crpG χ d f Φ r h z.1 z.2) hGm
  have e : (fun p : CrsVar => crsPhys χ d f Φ r h p) =
      fun p => h ^ 4 * crpG χ d f Φ r h (crp_T h p).1 (crp_T h p).2 :=
    funext fun p => crp_phys_eq_G χ d f Φ r h hh p
  rw [e, integral_const_mul, hI]
  have hc : ∫ p : Phase × Phase, f r p.1 * f r p.2 * crpR χ d f Φ r h p.1 p.2 =
      ∫ z : Phase × Phase, crpG χ d f Φ r h z.1 z.2 := rfl
  rw [hc]
  have hh0 : h ≠ 0 := hh.ne'
  field_simp

/-- **Goal 1**: integrability of `crsPhys` and the identity with the symmetrised product. -/
theorem crs_phys_eq {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ) :
    ∀ d r h : ℝ, 0 < d → 0 < h → r ∈ softTimeInterval T0 → r + h ∈ softTimeInterval T0 →
      Integrable (crsPhys χ d f Φ r h) ∧
      h * ∫ p : Phase × Phase, crsSym χ d f Φ r p.1 p.2 * crsSym χ d f Φ (r + h) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = ∫ p, crsPhys χ d f Φ r h p := by
  intro d r h hd hh hr hrh
  refine ⟨?_, crp_identity hb hΦ hT0 hχ hd hh hr hrh⟩
  have hG := crp_G_integrable hb hΦ hT0 hχ hd hr hrh
  have hI := ((crp_integrable_iff hh (fun z : Phase × Phase => crpG χ d f Φ r h z.1 z.2)
    (crp_G_measurable hb hΦ hT0 hχ hd hr hrh))).2 hG
  exact (hI.const_mul (h ^ 4)).congr (ae_of_all _ fun p => (crp_phys_eq_G χ d f Φ r h hh p).symm)

end RieszChaos.ProofsB
