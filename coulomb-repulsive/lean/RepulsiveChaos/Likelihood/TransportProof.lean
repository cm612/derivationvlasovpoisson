module

public import RepulsiveChaos.Likelihood.Identity

/-! # Helpers for the primitive kernels (node A01 of `LIKELIHOOD.md`):
joint continuity of the score, and the continuity in time of the centred score. -/

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The inner linear map `v ↦ (s, (x, v))` on the velocity variable. -/
noncomputable def tp_velInj : Pos →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-- The score is the negative Riesz representative of the velocity derivative of `log f`. -/
theorem tp_score_eq_fderiv (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z)) :
    score f t z = -(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z)).comp tp_velInj) := by
  have h1 : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have h2 : HasFDerivAt (fun w : Phase => ((t, w) : ℝ × Phase)) (ContinuousLinearMap.inr ℝ ℝ Phase)
      (z.1, z.2) := hasFDerivAt_prodMk_right t (z.1, z.2)
  have hj : HasFDerivAt (fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) tp_velInj z.2 :=
    h2.comp z.2 h1
  have hc : HasFDerivAt (fun v : Pos => Real.log (f t (z.1, v)))
      ((fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z)).comp tp_velInj) z.2 :=
    HasFDerivAt.comp (g := fun p : ℝ × Phase => Real.log (f p.1 p.2)) z.2
      (f := fun v : Pos => ((t, (z.1, v)) : ℝ × Phase))
      (show HasFDerivAt (fun p : ℝ × Phase => Real.log (f p.1 p.2))
        (fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, z))
        ((fun v : Pos => ((t, (z.1, v)) : ℝ × Phase)) z.2) from hdiff.hasFDerivAt) hj
  unfold score
  rw [gradient, hc.fderiv]

/-- The score is jointly continuous on the padded window times phase space. -/
theorem tp_score_continuousOn {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    ContinuousOn (fun p : ℝ × Phase => score f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  set S : Set (ℝ × Phase) := paddedWindow T pad ×ˢ (univ : Set Phase) with hS
  have hopen : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hL : ContDiffOn ℝ 4 (fun p : ℝ × Phase => Real.log (f p.1 p.2)) S :=
    hf.smooth.log (fun p hp => (hf.positive p.1 hp.1 p.2).ne')
  have hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => Real.log (f q.1 q.2)) p) S :=
    hL.continuousOn_fderiv_of_isOpen hopen (by norm_num)
  have hC : ContinuousOn (fun p : ℝ × Phase =>
      (fderiv ℝ (fun q : ℝ × Phase => Real.log (f q.1 q.2)) p).comp tp_velInj) S :=
    hD.clm_comp continuousOn_const
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      -(InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun q : ℝ × Phase => Real.log (f q.1 q.2)) p).comp tp_velInj)) S :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hC).neg
  refine hcont.congr ?_
  intro p hp
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × Phase => Real.log (f q.1 q.2)) p :=
    (hL.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hp)
  exact tp_score_eq_fderiv f p.1 p.2 hdiff

/-! ### Density, score and exponential bounds -/

/-- The exponential envelope of the density on phase space. -/
theorem tp_phase_exp_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp (-c * (‖z.1‖ + ‖z.2‖))) volume := by
  have h1 := CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have h2 := h1.mul_prod h1
  refine h2.congr (ae_of_all _ fun z => ?_)
  simp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem tp_dens_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 < f t z ∧ f t z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact ⟨hf.positive t ht z, (le_abs_self _).trans h⟩

theorem tp_fderiv_dens_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at h

/-- The density times the score is the negative velocity gradient of the density. -/
theorem tp_density_score_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z • score f t z = -(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hc : ContDiff ℝ 4 (f t) := (repulsive_density_bounds hf ht).1
  have hGd : HasFDerivAt (fun w : Pos => f t (z.1, w))
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 := by
    have h1 : HasFDerivAt (fun w : Phase => f t w) (fderiv ℝ (f t) (z.1, z.2)) (z.1, z.2) :=
      ((hc.differentiable (by norm_num)) (z.1, z.2)).hasFDerivAt
    exact h1.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hpos : 0 < f t (z.1, z.2) := hf.positive t ht (z.1, z.2)
  have hlog := hGd.log hpos.ne'
  have hscore : score f t z = -gradient (fun w : Pos => Real.log (f t (z.1, w))) z.2 := rfl
  have hgG : gradient (fun w : Pos => f t (z.1, w)) z.2 =
      (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    unfold gradient
    rw [hGd.fderiv]
  have hgl : gradient (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
      (f t (z.1, z.2))⁻¹ • gradient (fun w : Pos => f t (z.1, w)) z.2 := by
    unfold gradient
    rw [hlog.fderiv, map_smul, hGd.fderiv]
  rw [hscore, hgl, smul_neg, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, hgG]

theorem tp_density_score_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z • score f t z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  rw [tp_density_score_eq hf ht z, norm_neg, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
  calc ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ ‖fderiv ℝ (f t) z‖ * 1 :=
        mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
    _ = ‖fderiv ℝ (f t) z‖ := mul_one _
    _ ≤ _ := tp_fderiv_dens_bound hf ht z

/-! ### The score and the pair kernel: continuity and bounds -/

theorem tp_score_continuous_phase {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) : Continuous (fun z : Phase => score f s z) := by
  have h : ContinuousOn ((fun p : ℝ × Phase => score f p.1 p.2) ∘ (fun z : Phase => (s, z))) univ :=
    ContinuousOn.comp (tp_score_continuousOn hf) (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => Set.mk_mem_prod hs (mem_univ z))
  exact continuousOn_univ.mp h

theorem tp_score_continuous_time {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (a : Phase) : ContinuousOn (fun s : ℝ => score f s a) (paddedWindow T pad) := by
  have h : ContinuousOn ((fun p : ℝ × Phase => score f p.1 p.2) ∘ (fun s : ℝ => (s, a))) (paddedWindow T pad) :=
    ContinuousOn.comp (tp_score_continuousOn hf) (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => Set.mk_mem_prod hs (mem_univ a))
  exact h

theorem tp_dens_continuous_time {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (a : Phase) : ContinuousOn (fun s : ℝ => f s a) (paddedWindow T pad) := by
  have h : ContinuousOn ((fun p : ℝ × Phase => f p.1 p.2) ∘ (fun s : ℝ => (s, a))) (paddedWindow T pad) :=
    ContinuousOn.comp hf.smooth.continuousOn (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => Set.mk_mem_prod hs (mem_univ a))
  exact h

theorem tp_dens_continuous_phase {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) : Continuous (fun z : Phase => f s z) :=
  (repulsive_density_bounds hf hs).1.continuous

theorem tp_pairScore_norm_le {K : Pos → Pos} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M)
    {f : ℝ → Phase → ℝ} (t : ℝ) (z z' : Phase) :
    ‖pairScore f K t z z'‖ ≤ M * (‖score f t z‖ + ‖score f t z'‖) := by
  unfold pairScore
  calc ‖inner ℝ (score f t z - score f t z') (K (z.1 - z'.1))‖
      ≤ ‖score f t z - score f t z'‖ * ‖K (z.1 - z'.1)‖ := norm_inner_le_norm _ _
    _ ≤ (‖score f t z‖ + ‖score f t z'‖) * M :=
        mul_le_mul (norm_sub_le _ _) (hK _) (norm_nonneg _) (by positivity)
    _ = M * (‖score f t z‖ + ‖score f t z'‖) := mul_comm _ _

theorem tp_pairScore_symm {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (t : ℝ) (z z' : Phase) :
    pairScore f K t z z' = pairScore f K t z' z := by
  unfold pairScore
  have hk : K (z.1 - z'.1) = -K (z'.1 - z.1) := by
    rw [← hKodd]
    congr 1
    abel
  rw [hk, inner_neg_right, ← inner_neg_left, neg_sub]

theorem tp_pairScore_continuous_time {K : Pos → Pos} (hK : Continuous K) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) (a b : Phase) :
    ContinuousOn (fun s : ℝ => pairScore f K s a b) (paddedWindow T pad) := by
  unfold pairScore
  exact ((tp_score_continuous_time hf a).sub (tp_score_continuous_time hf b)).inner continuousOn_const

theorem tp_pairScore_continuous_phase {K : Pos → Pos} (hK : Continuous K) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    Continuous (fun p : Phase × Phase => pairScore f K s p.1 p.2) := by
  unfold pairScore
  have h1 : Continuous (fun p : Phase × Phase => score f s p.1 - score f s p.2) :=
    ((tp_score_continuous_phase hf hs).comp continuous_fst).sub ((tp_score_continuous_phase hf hs).comp continuous_snd)
  have h2 : Continuous (fun p : Phase × Phase => K (p.1.1 - p.2.1)) :=
    hK.comp (continuous_fst.fst.sub continuous_snd.fst)
  exact h1.inner h2

/-- The mark-law integral of a function is the density-weighted Lebesgue integral. -/
theorem tp_markLaw_integral_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (g : Phase → ℝ) :
    ∫ a, g a ∂(markLaw f s) = ∫ a, f s a * g a := by
  unfold markLaw CoulombCutoff.initialMeasure
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
    ENNReal.measurable_ofReal.comp (tp_dens_continuous_phase hf hs).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hf.positive s hs z).le]

/-! ### Mean terms of the centring and their continuity in time -/

/-- The mean of the pair kernel against the mark law at time `s`, in Lebesgue form. -/
noncomputable def tp_meanA (f : ℝ → Phase → ℝ) (K : Pos → Pos) (s : ℝ) (a : Phase) : ℝ :=
  ∫ w, f s w * pairScore f K s a w

/-- The double mean of the pair kernel against the mark law at time `s`. -/
noncomputable def tp_meanM (f : ℝ → Phase → ℝ) (K : Pos → Pos) (s : ℝ) : ℝ :=
  ∫ a, f s a * tp_meanA f K s a

theorem tp_centredScore_eq_pieces {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x) {s : ℝ} (hs : s ∈ paddedWindow T pad) (z z' : Phase) :
    centredScore f K s z z' = pairScore f K s z z' - tp_meanA f K s z - tp_meanA f K s z' + tp_meanM f K s := by
  have h1 : ∫ a, pairScore f K s z a ∂(markLaw f s) = tp_meanA f K s z :=
    tp_markLaw_integral_eq hf hs _
  have h2 : ∫ a, pairScore f K s a z' ∂(markLaw f s) = tp_meanA f K s z' := by
    rw [tp_markLaw_integral_eq hf hs (fun a => pairScore f K s a z')]
    unfold tp_meanA
    apply integral_congr_ae
    filter_upwards with a
    rw [tp_pairScore_symm (T := T) (pad := pad) (C := C) (c := c) (f := f) hKodd s a z']
  have h3 : ∫ a, (∫ b, pairScore f K s a b ∂(markLaw f s)) ∂(markLaw f s) = tp_meanM f K s := by
    rw [tp_markLaw_integral_eq hf hs (fun a => ∫ b, pairScore f K s a b ∂(markLaw f s))]
    unfold tp_meanM tp_meanA
    congr 1
    funext a
    congr 1
    rw [tp_markLaw_integral_eq hf hs (fun b => pairScore f K s a b)]
  unfold centredScore centreKernel
  rw [h1, h2, h3]

theorem tp_meanA_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKc : Continuous K) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    Measurable (tp_meanA f K s) := by
  have hcont : Continuous (fun x : Phase × Phase => f s x.2 * pairScore f K s x.1 x.2) :=
    ((tp_dens_continuous_phase hf hs).comp continuous_snd).mul (tp_pairScore_continuous_phase hKc hf hs)
  exact (hcont.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem tp_pairScore_continuous_second {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKc : Continuous K) {s : ℝ} (hs : s ∈ paddedWindow T pad) (a : Phase) :
    Continuous (fun w : Phase => (fun x : Phase × Phase => pairScore f K s x.1 x.2) (a, w)) :=
  (tp_pairScore_continuous_phase hKc hf hs).comp (continuous_const.prodMk continuous_id)

/-- Continuity in time of the mean `∫ f_s(w) K-pairscore(a,w) dw`. -/
theorem tp_meanA_continuousOn {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (a : Phase) :
    ContinuousOn (fun s => tp_meanA f K s a) (paddedWindow T pad) := by
  intro s0 hs0
  apply ContinuousAt.continuousWithinAt
  unfold tp_meanA
  have hWo : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hscAt : ContinuousAt (fun s => score f s a) s0 :=
    (tp_score_continuous_time hf a).continuousAt (hWo.mem_nhds hs0)
  have hB : ∀ᶠ s in nhds s0, ‖score f s a‖ < ‖score f s0 a‖ + 1 :=
    hscAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖score f s0 a‖))
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKb 0)
  refine continuousAt_of_dominated (bound := fun w : Phase =>
      M * ((‖score f s0 a‖ + 1) * C + C) * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) ?_ ?_ ?_ ?_
  · filter_upwards [hWo.mem_nhds hs0] with s hs
    exact ((tp_dens_continuous_phase hf hs).mul (tp_pairScore_continuous_second hf hKc hs a)).aestronglyMeasurable
  · filter_upwards [hB, hWo.mem_nhds hs0] with s hsB hsW
    refine ae_of_all _ fun w => ?_
    obtain ⟨hpos, hle⟩ := tp_dens_bounds hf hsW w
    have hpn := tp_pairScore_norm_le (f := f) hKb s a w
    have h2 : f s w * ‖score f s w‖ ≤ C * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by
      have := tp_density_score_bound hf hsW w
      rwa [norm_smul, Real.norm_of_nonneg hpos.le] at this
    have h1 : ‖score f s a‖ ≤ ‖score f s0 a‖ + 1 := hsB.le
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    calc f s w * ‖pairScore f K s a w‖ ≤ f s w * (M * (‖score f s a‖ + ‖score f s w‖)) :=
          mul_le_mul_of_nonneg_left hpn hpos.le
      _ = M * (f s w * ‖score f s a‖) + M * (f s w * ‖score f s w‖) := by ring
      _ ≤ M * ((C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * (‖score f s0 a‖ + 1)) +
            M * (C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul hle h1 (norm_nonneg _) (by positivity)) hM0)
            (mul_le_mul_of_nonneg_left h2 hM0)
      _ = M * ((‖score f s0 a‖ + 1) * C + C) * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by ring
  · exact (tp_phase_exp_integrable hc).const_mul _
  · exact Filter.Eventually.of_forall fun w =>
      ((tp_dens_continuous_time hf w).continuousAt (hWo.mem_nhds hs0)).mul
        ((tp_pairScore_continuous_time hKc hf a w).continuousAt (hWo.mem_nhds hs0))

/-- Splitting of an affine integral against two integrable functions. -/
theorem tp_int_affine {A B : ℝ} {f g : Phase → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ w : Phase, (A * f w + B * g w) = A * (∫ w : Phase, f w) + B * (∫ w : Phase, g w) := by
  rw [integral_add (hf.const_mul A) (hg.const_mul B)]
  exact congrArg₂ (· + ·) (integral_const_mul (μ := volume) A f) (integral_const_mul (μ := volume) B g)

/-- Pointwise size bound of the mean `tp_meanA` (uniform in time). -/
theorem tp_meanA_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (a : Phase) :
    ‖tp_meanA f K s a‖ ≤ M * ‖score f s a‖ * (∫ w : Phase, f s w) + M * C * ∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by
  have hc : 0 < c := hf.c_pos
  have hint := (tp_phase_exp_integrable hc)
  have hprob := (hf.probability s hs).1
  have hdom : ∀ w : Phase, ‖f s w * pairScore f K s a w‖ ≤
      M * ‖score f s a‖ * f s w + M * C * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by
    intro w
    obtain ⟨hpos, _⟩ := tp_dens_bounds hf hs w
    have hpn := tp_pairScore_norm_le (f := f) hKb s a w
    have h2 : f s w * ‖score f s w‖ ≤ C * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by
      have := tp_density_score_bound hf hs w
      rwa [norm_smul, Real.norm_of_nonneg hpos.le] at this
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    calc f s w * ‖pairScore f K s a w‖ ≤ f s w * (M * (‖score f s a‖ + ‖score f s w‖)) :=
          mul_le_mul_of_nonneg_left hpn hpos.le
      _ = M * ‖score f s a‖ * f s w + M * (f s w * ‖score f s w‖) := by ring
      _ ≤ M * ‖score f s a‖ * f s w + M * (C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hM0)
      _ = _ := by ring
  have hdomI : Integrable (fun w : Phase => M * ‖score f s a‖ * f s w +
      M * C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) volume :=
    (hprob.const_mul _).add (hint.const_mul _)
  have hX : ∫ w : Phase, f s w = 1 := (hf.probability s hs).2
  calc ‖tp_meanA f K s a‖ = ‖∫ w : Phase, f s w * pairScore f K s a w‖ := rfl
    _ ≤ ∫ w : Phase, ‖f s w * pairScore f K s a w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : Phase, (M * ‖score f s a‖ * f s w + M * C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hdomI (ae_of_all _ hdom)
    _ = M * ‖score f s a‖ * (∫ w : Phase, f s w) + M * C * ∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖)) :=
        tp_int_affine (A := M * ‖score f s a‖) (B := M * C) hprob hint

/-- Continuity in time of the double mean `tp_meanM`, by dominated convergence on the window. -/
theorem tp_meanM_continuousOn {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) :
    ContinuousOn (fun s => tp_meanM f K s) (paddedWindow T pad) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 ≤ C := hf.C_pos.le
  have hI0nn : 0 ≤ ∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖)) :=
    integral_nonneg fun w => (Real.exp_pos _).le
  unfold tp_meanM
  refine continuousOn_of_dominated (bound := fun a : Phase =>
      (M * C + M * C * (∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * C) *
        Real.exp (-c * (‖a.1‖ + ‖a.2‖))) ?_ ?_ ?_ ?_
  · intro s hs
    exact ((tp_dens_continuous_phase hf hs).measurable.mul (tp_meanA_measurable hf hKc hs)).aestronglyMeasurable
  · intro s hs
    refine ae_of_all _ fun a => ?_
    have hdA := tp_meanA_norm_le hf hKb hM0 hs a
    rw [(hf.probability s hs).2, mul_one] at hdA
    obtain ⟨hpos, hle⟩ := tp_dens_bounds hf hs a
    have h2 : f s a * ‖score f s a‖ ≤ C * Real.exp (-c * (‖a.1‖ + ‖a.2‖)) := by
      have := tp_density_score_bound hf hs a
      rwa [norm_smul, Real.norm_of_nonneg hpos.le] at this
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    calc f s a * ‖tp_meanA f K s a‖
        ≤ f s a * (M * ‖score f s a‖ + M * C * (∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖)))) :=
          mul_le_mul_of_nonneg_left hdA hpos.le
      _ = M * (f s a * ‖score f s a‖) + M * C * (∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * f s a := by
          ring
      _ ≤ M * (C * Real.exp (-c * (‖a.1‖ + ‖a.2‖))) +
            M * C * (∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * (C * Real.exp (-c * (‖a.1‖ + ‖a.2‖))) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hM0)
            (mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg hM0 hC) hI0nn))
      _ = (M * C + M * C * (∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * C) *
            Real.exp (-c * (‖a.1‖ + ‖a.2‖)) := by ring
  · exact (tp_phase_exp_integrable hc).const_mul _
  · refine ae_of_all _ fun a => ?_
    exact (tp_dens_continuous_time hf a).mul (tp_meanA_continuousOn hf hKc hKb a)

/-! ### Joint continuity in (time, phase) -/

theorem tp_score_joint_left {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    ContinuousOn (fun p : ℝ × Phase × Phase => score f p.1 p.2.1) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
  ContinuousOn.comp (g := fun q : ℝ × Phase => score f q.1 q.2)
    (f := fun p : ℝ × Phase × Phase => (p.1, p.2.1)) (tp_score_continuousOn hf)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, Set.mem_univ _⟩)

theorem tp_score_joint_right {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    ContinuousOn (fun p : ℝ × Phase × Phase => score f p.1 p.2.2) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
  ContinuousOn.comp (g := fun q : ℝ × Phase => score f q.1 q.2)
    (f := fun p : ℝ × Phase × Phase => (p.1, p.2.2)) (tp_score_continuousOn hf)
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1, Set.mem_univ _⟩)

theorem tp_pairScore_joint {K : Pos → Pos} (hKc : Continuous K) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    ContinuousOn (fun p : ℝ × Phase × Phase => pairScore f K p.1 p.2.1 p.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) := by
  have hc : Continuous (fun p : ℝ × Phase × Phase => (p.2.1.1 - p.2.2.1 : Pos)) := by fun_prop
  unfold pairScore
  exact ContinuousOn.inner ((tp_score_joint_left hf).sub (tp_score_joint_right hf))
    (hKc.comp hc).continuousOn

/-- Joint continuity of the mean `∫ f_s(w) pairScore_s(a, w) dw` in `(s, a)`. -/
theorem tp_meanA_jointContinuousAt {K : Pos → Pos} {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (p0 : ℝ × Phase) (hp0 : p0.1 ∈ paddedWindow T pad) :
    ContinuousAt (fun p : ℝ × Phase => tp_meanA f K p.1 p.2) p0 := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKb 0)
  have hWo : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hnhds : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds p0 :=
    hWo.mem_nhds ⟨hp0, Set.mem_univ _⟩
  have hscAt : ContinuousAt (fun p : ℝ × Phase => score f p.1 p.2) p0 :=
    (tp_score_continuousOn hf).continuousAt hnhds
  have hB : ∀ᶠ p in nhds p0, ‖score f p.1 p.2‖ < ‖score f p0.1 p0.2‖ + 1 :=
    hscAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  unfold tp_meanA
  refine continuousAt_of_dominated (bound := fun w : Phase =>
      M * ((‖score f p0.1 p0.2‖ + 1) * C + C) * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with p hp
    exact ((tp_dens_continuous_phase hf hp.1).mul
      (tp_pairScore_continuous_second hf hKc hp.1 p.2)).aestronglyMeasurable
  · filter_upwards [hnhds, hB] with p hp hBp
    refine ae_of_all _ fun w => ?_
    have hpW : p.1 ∈ paddedWindow T pad := hp.1
    obtain ⟨hpos, hle⟩ := tp_dens_bounds hf hpW w
    have hpn := tp_pairScore_norm_le (f := f) hKb p.1 p.2 w
    have h2 : f p.1 w * ‖score f p.1 w‖ ≤ C * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by
      have := tp_density_score_bound hf hpW w
      rwa [norm_smul, Real.norm_of_nonneg hpos.le] at this
    have h1 : ‖score f p.1 p.2‖ ≤ ‖score f p0.1 p0.2‖ + 1 := hBp.le
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    calc f p.1 w * ‖pairScore f K p.1 p.2 w‖
        ≤ f p.1 w * (M * (‖score f p.1 p.2‖ + ‖score f p.1 w‖)) :=
          mul_le_mul_of_nonneg_left hpn hpos.le
      _ = M * (f p.1 w * ‖score f p.1 p.2‖) + M * (f p.1 w * ‖score f p.1 w‖) := by ring
      _ ≤ M * ((C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) * (‖score f p0.1 p0.2‖ + 1)) +
            M * (C * Real.exp (-c * (‖w.1‖ + ‖w.2‖))) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul hle h1 (norm_nonneg _) (by positivity)) hM0)
            (mul_le_mul_of_nonneg_left h2 hM0)
      _ = M * ((‖score f p0.1 p0.2‖ + 1) * C + C) * Real.exp (-c * (‖w.1‖ + ‖w.2‖)) := by ring
  · exact (tp_phase_exp_integrable hc).const_mul _
  · refine ae_of_all _ fun w => ?_
    have hd : ContinuousAt (fun p : ℝ × Phase => f p.1 w) p0 :=
      (ContinuousOn.comp (tp_dens_continuous_time hf w)
        (continuousOn_fst (s := paddedWindow T pad ×ˢ (univ : Set Phase)))
        (fun p hp => hp.1)).continuousAt hnhds
    have hs : ContinuousAt (fun p : ℝ × Phase => pairScore f K p.1 p.2 w) p0 := by
      have hcont : ContinuousOn (fun p : ℝ × Phase => pairScore f K p.1 p.2 w)
          (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
        ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => pairScore f K q.1 q.2.1 q.2.2)
          (f := fun p : ℝ × Phase => (p.1, p.2, w)) (tp_pairScore_joint hKc hf)
          (Continuous.continuousOn (by fun_prop))
          (fun p hp => ⟨hp.1, Set.mem_univ _, Set.mem_univ _⟩)
      exact hcont.continuousAt hnhds
    exact hd.mul hs

theorem tp_meanA_jointContinuousOn {K : Pos → Pos} {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) :
    ContinuousOn (fun p : ℝ × Phase => tp_meanA f K p.1 p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
  fun p hp => (tp_meanA_jointContinuousAt hf hKc hKb p hp.1).continuousWithinAt

end RepulsiveChaos
