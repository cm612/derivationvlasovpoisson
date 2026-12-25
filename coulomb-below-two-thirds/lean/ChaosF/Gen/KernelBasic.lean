module

public import ChaosF.Gen.Defs

/-! # Part F, general velocity field: projections, centring, pair sum

General-`s` versions of `RepulsiveChaos/Likelihood/Identity.lean` (`centred_eq`, `scoreSum_formula`, `centredScore_facts`).
The projection is `projS = int pairS(z, .) dmu`, which is `s . (K * rho) - int K(x - .) . J_s` (`gen_projS_eq`); its mean
`projMeanS` vanishes for the score. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The projection of the pair kernel: `int pairS(z, a) dmu_t(a)`. -/
noncomputable def projS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (z : Phase) : ℝ :=
  ∫ a, pairS s K t z a ∂(markLaw f t)

/-- The mean of the projection (zero for `s = score f`). -/
noncomputable def projMeanS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) : ℝ :=
  ∫ z, projS s f K t z ∂(markLaw f t)

/-- The second term of the projection, `int s(a) . K(x - y_a) dmu_t(a)`. -/
noncomputable def velMean (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (x : Pos) : ℝ :=
  ∫ a, inner ℝ (s t a) (K (x - a.1)) ∂(markLaw f t)

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

/-! ## The density -/

theorem gen_dens_contDiff (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 4 (f t) :=
  hf.smooth4.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)

theorem gen_dens_continuous_time (hf : DensData T pad C c f) (a : Phase) :
    ContinuousOn (fun t : ℝ => f t a) (paddedWindow T pad) :=
  hf.smooth4.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)

theorem gen_dens_bounds (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 < f t z ∧ f t z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact ⟨hf.positive t ht z, (le_abs_self _).trans h⟩

theorem gen_markLaw_prob (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    IsProbabilityMeasure (markLaw f t) := by
  refine ⟨?_⟩
  obtain ⟨hint, hone⟩ := hf.probability t ht
  rw [markLaw, CoulombCutoff.initialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (hf.positive t ht z).le), hone, ENNReal.ofReal_one]

theorem gen_markLaw_integral_eq (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → ℝ) :
    ∫ a, g a ∂(markLaw f t) = ∫ a, f t a * g a := by
  unfold markLaw CoulombCutoff.initialMeasure
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp (gen_dens_contDiff hf ht).continuous.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

theorem gen_forceMean_measurable (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) : Measurable (forceMean K f t) := by
  have := gen_markLaw_prob hf ht
  have hF : Measurable (fun p : Pos × Phase => K (p.1 - p.2.1)) :=
    hKm.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable

theorem gen_forceMean_norm_le (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (x : Pos) : ‖forceMean K f t x‖ ≤ M := by
  have := gen_markLaw_prob hf ht
  have := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := M)
    (Filter.Eventually.of_forall fun z => hM (x - z.1))
  simpa [forceMean] using this

/-! ## The pair kernel -/

theorem gen_pairS_symm (s : ℝ → Phase → Pos) (K : Pos → Pos) (hKodd : ∀ x, K (-x) = -K x) (t : ℝ) (z z' : Phase) :
    pairS s K t z z' = pairS s K t z' z := by
  unfold pairS
  have hk : K (z.1 - z'.1) = -K (z'.1 - z.1) := by
    rw [← hKodd]
    congr 1
    abel
  rw [hk, inner_neg_right, ← inner_neg_left, neg_sub]

theorem gen_pairS_norm_le' (s : ℝ → Phase → Pos) {K : Pos → Pos} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (t : ℝ) (z z' : Phase) :
    ‖pairS s K t z z'‖ ≤ M * (‖s t z‖ + ‖s t z'‖) := by
  unfold pairS
  calc ‖inner ℝ (s t z - s t z') (K (z.1 - z'.1))‖
      ≤ ‖s t z - s t z'‖ * ‖K (z.1 - z'.1)‖ := norm_inner_le_norm _ _
    _ ≤ (‖s t z‖ + ‖s t z'‖) * M := mul_le_mul (norm_sub_le _ _) (hK _) (norm_nonneg _) (by positivity)
    _ = M * (‖s t z‖ + ‖s t z'‖) := mul_comm _ _

theorem gen_pairS_norm_le (hs : VelData T pad Cs s) {K : Pos → Pos} {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z z' : Phase) : ‖pairS s K t z z'‖ ≤ 2 * Cs * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hK 0)
  refine (gen_pairS_norm_le' s hK t z z').trans ?_
  have h := add_le_add (hs.norm_le ht z) (hs.norm_le ht z')
  exact (mul_le_mul_of_nonneg_left h hM).trans_eq (by ring)

theorem gen_pairS_measurable (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) : Measurable (fun p : Phase × Phase => pairS s K t p.1 p.2) := by
  unfold pairS
  have hS := hs.measurable_slice ht
  exact Measurable.inner ((hS.comp measurable_fst).sub (hS.comp measurable_snd))
    (hKm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem gen_pairS_continuous_phase (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {K : Pos → Pos} (hK : Continuous K) : Continuous (fun p : Phase × Phase => pairS s K t p.1 p.2) := by
  unfold pairS
  have h1 : Continuous (fun p : Phase × Phase => s t p.1 - s t p.2) :=
    ((hs.continuous_slice ht).comp continuous_fst).sub ((hs.continuous_slice ht).comp continuous_snd)
  exact h1.inner (hK.comp (continuous_fst.fst.sub continuous_snd.fst))

theorem gen_pair_integrable_right (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    Integrable (fun z' => pairS s K t z z') (markLaw f t) := by
  have := gen_markLaw_prob hf ht
  exact Integrable.of_bound
    ((gen_pairS_measurable hs ht K hKm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (2 * Cs * M) (Filter.Eventually.of_forall fun z' => gen_pairS_norm_le hs hM ht z z')

/-! ## The projection -/

theorem gen_projS_norm_le (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    ‖projS s f K t z‖ ≤ 2 * Cs * M := by
  have := gen_markLaw_prob hf ht
  have h := norm_integral_le_of_norm_le_const (μ := markLaw f t)
    (Filter.Eventually.of_forall fun a => gen_pairS_norm_le hs hM ht z a)
  simpa [projS] using h

theorem gen_projMeanS_norm_le (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    ‖projMeanS s f K t‖ ≤ 2 * Cs * M := by
  have := gen_markLaw_prob hf ht
  have h := norm_integral_le_of_norm_le_const (μ := markLaw f t)
    (Filter.Eventually.of_forall fun z => gen_projS_norm_le hf hs ht K M hM z)
  simpa [projMeanS] using h

theorem gen_projS_measurable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) : Measurable (projS s f K t) := by
  have := gen_markLaw_prob hf ht
  exact ((gen_pairS_measurable hs ht K hKm).stronglyMeasurable.integral_prod_right' (ν := markLaw f t)).measurable

theorem gen_projS_integrable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) :
    Integrable (projS s f K t) (markLaw f t) := by
  have := gen_markLaw_prob hf ht
  exact Integrable.of_bound (gen_projS_measurable hf hs ht K hKm).aestronglyMeasurable (2 * Cs * M)
    (Filter.Eventually.of_forall fun z => gen_projS_norm_le hf hs ht K M hM z)

/-- The projection is `s . (K * rho) - velMean` (TeX L11615). -/
theorem gen_projS_eq (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) :
    projS s f K t z = inner ℝ (s t z) (forceMean K f t z.1) - velMean s f K t z.1 := by
  have := gen_markLaw_prob hf ht
  have hk : Measurable (fun z' : Phase => K (z.1 - z'.1)) := hKm.comp (measurable_const.sub measurable_fst)
  have hkint : Integrable (fun z' : Phase => K (z.1 - z'.1)) (markLaw f t) :=
    Integrable.of_bound hk.aestronglyMeasurable M (Filter.Eventually.of_forall fun z' => hM _)
  have I1 : Integrable (fun z' : Phase => inner ℝ (s t z) (K (z.1 - z'.1))) (markLaw f t) := by
    refine Integrable.of_bound (Measurable.inner measurable_const hk).aestronglyMeasurable (‖s t z‖ * M)
      (Filter.Eventually.of_forall fun z' => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have I2 : Integrable (fun z' : Phase => inner ℝ (s t z') (K (z.1 - z'.1))) (markLaw f t) := by
    refine Integrable.of_bound (Measurable.inner (hs.measurable_slice ht) hk).aestronglyMeasurable (Cs * M)
      (Filter.Eventually.of_forall fun z' => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hs.norm_le ht z') (hM _) (norm_nonneg _) (hs.C_nonneg ht))
  have hA : ∫ z', inner ℝ (s t z) (K (z.1 - z'.1)) ∂(markLaw f t) = inner ℝ (s t z) (forceMean K f t z.1) := by
    rw [integral_inner hkint (s t z)]
    rfl
  unfold projS pairS velMean
  simp only [inner_sub_left]
  rw [integral_sub I1 I2, hA]

/-! ## Centring -/

/-- No data needed: only the oddness of `K`. -/
theorem gen_centred_eq_pieces (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (hKodd : ∀ x, K (-x) = -K x) (t : ℝ) (z z' : Phase) :
    centredS s f K t z z' = pairS s K t z z' - projS s f K t z - projS s f K t z' + projMeanS s f K t := by
  have h2 : ∫ a, pairS s K t a z' ∂(markLaw f t) = projS s f K t z' := by
    unfold projS
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => gen_pairS_symm s K hKodd t a z')
  unfold centredS centreKernel
  rw [h2]
  rfl

theorem gen_centred_symm (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (hKodd : ∀ x, K (-x) = -K x) (t : ℝ) (z z' : Phase) : centredS s f K t z z' = centredS s f K t z' z := by
  rw [gen_centred_eq_pieces s f K hKodd, gen_centred_eq_pieces s f K hKodd t z' z,
    gen_pairS_symm s K hKodd t z z']
  ring

theorem gen_centred_norm_le (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKodd : ∀ x, K (-x) = -K x) (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (z z' : Phase) : ‖centredS s f K t z z'‖ ≤ 8 * Cs * M := by
  rw [gen_centred_eq_pieces s f K hKodd]
  have h1 := gen_pairS_norm_le hs hM ht z z'
  have h2 := gen_projS_norm_le hf hs ht K M hM z
  have h3 := gen_projS_norm_le hf hs ht K M hM z'
  have h4 := gen_projMeanS_norm_le hf hs ht K M hM
  have h := (norm_add_le _ (projMeanS s f K t)).trans (add_le_add
    ((norm_sub_le _ (projS s f K t z')).trans (add_le_add (norm_sub_le (pairS s K t z z') (projS s f K t z)) le_rfl))
    le_rfl)
  linarith

theorem gen_centred_measurable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) :
    Measurable (Function.uncurry (centredS s f K t)) := by
  have hfun : Function.uncurry (centredS s f K t) = fun p : Phase × Phase =>
      pairS s K t p.1 p.2 - projS s f K t p.1 - projS s f K t p.2 + projMeanS s f K t := by
    funext p
    exact gen_centred_eq_pieces s f K hKodd t p.1 p.2
  rw [hfun]
  have hP := gen_projS_measurable hf hs ht K hKm
  exact (((gen_pairS_measurable hs ht K hKm).sub (hP.comp measurable_fst)).sub
    (hP.comp measurable_snd)).add measurable_const

theorem gen_centred_integrable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) : Integrable (centredS s f K t z) (markLaw f t) := by
  have := gen_markLaw_prob hf ht
  exact Integrable.of_bound
    ((gen_centred_measurable hf hs ht K hKm hKodd).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (8 * Cs * M) (Filter.Eventually.of_forall fun z' => gen_centred_norm_le hf hs ht K hKodd M hM z z')

theorem gen_centred_zero_mean (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M) (z : Phase) : ∫ z', centredS s f K t z z' ∂(markLaw f t) = 0 := by
  have := gen_markLaw_prob hf ht
  have I1 := gen_pair_integrable_right hf hs ht K hKm M hM z
  have I2 : Integrable (fun _ : Phase => projS s f K t z) (markLaw f t) := integrable_const _
  have I3 := gen_projS_integrable hf hs ht K hKm M hM
  have hJ : Integrable (fun z' : Phase => pairS s K t z z' - projS s f K t z) (markLaw f t) := I1.sub I2
  have hK : Integrable (fun z' : Phase => pairS s K t z z' - projS s f K t z - projS s f K t z') (markLaw f t) :=
    hJ.sub I3
  simp only [gen_centred_eq_pieces s f K hKodd]
  rw [integral_add hK (integrable_const _), integral_sub hJ I3, integral_sub I1 I2, integral_const, integral_const]
  simp only [probReal_univ, one_smul]
  change projS s f K t z - projS s f K t z - projMeanS s f K t + projMeanS s f K t = 0
  ring

/-- Replaces `scoreSum_formula`: the extra constant vanishes for the score. -/
theorem gen_scoreSum_formula (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (_hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (_hM : ∀ x, ‖K x‖ ≤ M) {N : ℕ} (Z : Config N) (hN : 1 ≤ N) :
    scoreSumS s f K t Z =
      (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairS s K t (Z i) (Z j)) -
      (1 - charge N) * ∑ i, projS s f K t (Z i) + ((N : ℝ) - 1) / 2 * projMeanS s f K t := by
  have _ := hf
  have _ := hs
  have _ := ht
  set p : Fin N → ℝ := fun i => projS s f K t (Z i) with hp
  set m := projMeanS s f K t with hm
  have hI : ∀ i : Fin N, Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by
    intro i; ext j; simp
  have hcN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hsum : scoreSumS s f K t Z = charge N * ∑ i, ∑ j ∈ Finset.Ioi i,
      (pairS s K t (Z i) (Z j) - (p i + p j) + m) := by
    unfold scoreSumS pairSum
    simp only [hI]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gen_centred_eq_pieces s f K hKodd t (Z i) (Z j)]
    simp only [hp, hm]
    ring
  have hc : charge N * (N : ℝ) = 1 := inv_mul_cancel₀ hcN
  have hcount : ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, m = (N : ℝ) * ((N : ℝ) - 1) / 2 * m := by
    have h := pair_sum_comb (N := N) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ∑ i : Fin N, ((Finset.Ioi i).card : ℝ) * (1 + 1) = ((N : ℝ) - 1) * N := h
    rw [← Finset.sum_mul] at h'
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have e : ∑ i : Fin N, ((Finset.Ioi i).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by linarith
    rw [e]
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 := pair_sum_comb p
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib (s := Finset.Ioi i) (f := fun _ => p i) (g := p)),
    Finset.sum_add_distrib] at h2
  rw [h2, hcount]
  linear_combination (-(∑ i, p i) + ((N : ℝ) - 1) / 2 * m) * hc

/-- Replaces `centredScore_facts` (same order of the conjuncts). -/
theorem gen_centredS_facts (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    ∀ t ∈ paddedWindow T pad,
      Measurable (Function.uncurry (centredS s f K t)) ∧
      (∀ z, Integrable (pairS s K t z) (markLaw f t) ∧
        (∫ z', pairS s K t z z' ∂markLaw f t) = projS s f K t z) ∧
      (∫ z, ∫ z', pairS s K t z z' ∂markLaw f t ∂markLaw f t) = projMeanS s f K t ∧
      (∀ z z', centredS s f K t z z' = centredS s f K t z' z) ∧
      (∀ z, Integrable (centredS s f K t z) (markLaw f t) ∧
        (∫ z', centredS s f K t z z' ∂markLaw f t) = 0) ∧
      (∀ {N : ℕ} (Z : Config N), 1 ≤ N →
        scoreSumS s f K t Z =
          (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairS s K t (Z i) (Z j)) -
          (1 - charge N) * ∑ i, projS s f K t (Z i) + ((N : ℝ) - 1) / 2 * projMeanS s f K t) := by
  obtain ⟨M, _hM0, hM⟩ := hKb
  intro t ht
  exact ⟨gen_centred_measurable hf hs ht K hKm hKodd,
    fun z => ⟨gen_pair_integrable_right hf hs ht K hKm M hM z, rfl⟩, rfl,
    fun z z' => gen_centred_symm s f K hKodd t z z',
    fun z => ⟨gen_centred_integrable hf hs ht K hKm hKodd M hM z, gen_centred_zero_mean hf hs ht K hKm hKodd M hM z⟩,
    fun {N} Z hN => gen_scoreSum_formula hf hs ht K hKm hKodd M hM Z hN⟩

/-! ## The score case -/

theorem gen_projS_score (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M)
    (z : Phase) : projS (score f) f K t z = inner ℝ (score f t z) (forceMean K f t z.1) :=
  ((centredScore_facts hf K hKm hKodd hKb t ht).2.1 z).2

theorem gen_projMeanS_score (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x) (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    projMeanS (score f) f K t = 0 :=
  (centredScore_facts hf K hKm hKodd hKb t ht).2.2.1

end ChaosF
