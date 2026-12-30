module

public import RieszChaos.Setting.C2Profile
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import RieszChaos.Setting.ProfileDefs

/-!
# Mass conservation for the base profile (task 2 helper)

Integration by parts with the constant test function `1` gives `∫ ∂_v g = 0` for
line derivatives. This is the tool used both for the velocity centring and for the
conservation of the total mass `∫ f_t = 1` (TeX 85, 106–114).
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Topology Set

/-- Phase space carries an additive Haar measure (product of two Haar measures on `ℝ³`). -/
instance pr_phase_haar : (volume : Measure (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- `∫ g' = 0` for a line derivative `g'` of an integrable `g` with integrable derivative. -/
theorem pr_integral_lineDeriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {g g' : E → ℝ} {v : E} (hg : Integrable g μ) (hg' : Integrable g' μ)
    (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v) :
    ∫ x, g' x ∂μ = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := fun _ : E => (1 : ℝ)) (f' := fun _ : E => (0 : ℝ)) (g := g) (g' := g') (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := μ)
    (by simp) (by simpa using hg') (by simpa using hg)
    (fun x _ => by unfold HasLineDerivAt; exact hasDerivAt_const _ _) (fun x _ => hd x)
  simpa using h

/-- The time derivative of the base profile at interior times, from the Vlasov equation:
`∂_t f_t(z) = -Df_t(z) (v, E_t(x))` (TeX 88–90, 106–110). -/
theorem pr_hasDerivAt_time {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (T + 1)) (z : Phase) :
    HasDerivAt (fun s => f s z)
      (-(fderiv ℝ (f t) z (velocity z, rieszField α f t (position z)))) t := by
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hF
  have hS : (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) ∈ 𝓝 (t, z) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hC : ContDiffAt ℝ 1 F (t, z) := h.classical.contDiffOn.contDiffAt hS
  have hFd : HasFDerivAt F (fderiv ℝ F (t, z)) (t, z) :=
    (hC.differentiableAt one_ne_zero).hasFDerivAt
  have heq := h.classical.equation t (Set.Ioo_subset_Icc_self ht) z
  rw [fderivWithin_of_mem_nhds hS] at heq
  have hsum : (1, (velocity z, rieszField α f t (position z))) =
      ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (velocity z, rieszField α f t (position z))) := by
    simp
  rw [hsum, map_add] at heq
  have hpath : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × Phase)) ((1 : ℝ), (0 : Phase)) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)
  have hdt : HasDerivAt (F ∘ fun s : ℝ => ((s, z) : ℝ × Phase)) (fderiv ℝ F (t, z) (1, 0)) t :=
    hFd.comp_hasDerivAt t hpath
  have hz := hFd.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have hdzw : ∀ w : Phase, fderiv ℝ (f t) z w = fderiv ℝ F (t, z) (0, w) := by
    intro w
    have e : fderiv ℝ (f t) z = fderiv ℝ (F ∘ fun w' : Phase => ((t, w') : ℝ × Phase)) z := rfl
    rw [e, hz.fderiv]
    simp
  have hd2 : HasDerivAt (fun s => F (s, z)) (fderiv ℝ F (t, z) (1, 0)) t := hdt
  rw [show fderiv ℝ F (t, z) (1, 0) =
      -(fderiv ℝ (f t) z (velocity z, rieszField α f t (position z))) from by
    rw [hdzw]
    exact eq_neg_of_add_eq_zero_left heq] at hd2
  exact hd2

/-- Coordinate expansion of a vector of `Pos = ℝ³`. -/
theorem pr_pos_sum_coord (w : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, w i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = w := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h

/-- A continuous linear functional on phase space, evaluated on `(w, 0)`, expands in the
coordinates of `w`. -/
theorem pr_clm_fst_sum (L : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    L (w, 0) = ∑ i : Fin 3, w i * L ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0) := by
  have hw : (w, (0 : EuclideanSpace ℝ (Fin 3))) =
      ∑ i : Fin 3, w i • ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
        (0 : EuclideanSpace ℝ (Fin 3))) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.smul_fst]
      exact (pr_pos_sum_coord w).symm
    · rw [Prod.snd_sum]
      simp
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- The same expansion for vectors in the velocity slot `(0, w)`. -/
theorem pr_clm_snd_sum (L : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    L (0, w) = ∑ i : Fin 3, w i * L (0, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
  have hw : ((0 : EuclideanSpace ℝ (Fin 3)), w) =
      ∑ i : Fin 3, w i • ((0 : EuclideanSpace ℝ (Fin 3)),
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      simp only [Prod.smul_snd]
      exact (pr_pos_sum_coord w).symm
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Integration by parts along a line on which the coefficient `c` is constant:
`∫ c(z) ∂_dir F(z) = 0`. -/
theorem pr_integral_coeff_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E → ℝ} {c : E → ℝ} {dir : E} (hF : Differentiable ℝ F)
    (hc : ∀ (z : E) (s : ℝ), c (z + s • dir) = c z)
    (hint1 : Integrable (fun z => c z * F z) μ)
    (hint2 : Integrable (fun z => c z * fderiv ℝ F z dir) μ) :
    ∫ z, c z * fderiv ℝ F z dir ∂μ = 0 := by
  refine pr_integral_lineDeriv_eq_zero (v := dir) (g := fun z => c z * F z) hint1 hint2 ?_
  intro z
  have hl : HasLineDerivAt ℝ F (fderiv ℝ F z dir) z dir :=
    (hF z).hasFDerivAt.hasLineDerivAt dir
  have hfun : (fun s : ℝ => c (z + s • dir) * F (z + s • dir)) =
      fun s : ℝ => c z * F (z + s • dir) := by
    funext s; rw [hc z s]
  unfold HasLineDerivAt at hl ⊢
  show HasDerivAt (fun s : ℝ => c (z + s • dir) * F (z + s • dir)) _ 0
  rw [hfun]
  exact hl.const_mul (c z)

/-- Lower bound of the Japanese bracket by the phase norm: `(1 + ‖z‖)/2 ≤ ⟨z⟩`. -/
theorem pr_jb_ge (z : Phase) : (1 + ‖z‖) / 2 ≤ japaneseBracket z := by
  unfold japaneseBracket phaseNormSq
  rw [Prod.norm_def]
  have hm : (1 + max ‖z.1‖ ‖z.2‖) / 2 = Real.sqrt (((1 + max ‖z.1‖ ‖z.2‖) / 2) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  rw [hm]
  apply Real.sqrt_le_sqrt
  rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] <;>
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

/-- `⟨z⟩^{-r}` is integrable on phase space for `r > 6` (the phase space has dimension 6). -/
theorem pr_jb_rpow_integrable {r : ℝ} (hr : 6 < r) :
    Integrable (fun z : Phase => japaneseBracket z ^ (-r)) := by
  have hfin : (Module.finrank ℝ Phase : ℝ) < r := by
    have : Module.finrank ℝ Phase = 6 := by
      simp [Module.finrank_prod]
    rw [this]; exact hr
  haveI : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hI := (integrable_one_add_norm (μ := (volume : Measure Phase)) hfin).const_mul ((2 : ℝ) ^ r)
  refine hI.mono' ?_ ?_
  · have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact (hc.measurable.pow_const (-r)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have hpos : 0 < (1 + ‖z‖) / 2 := by positivity
    have hjb : 0 < japaneseBracket z := lt_of_lt_of_le hpos (pr_jb_ge z)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hjb.le _)]
    calc japaneseBracket z ^ (-r) ≤ ((1 + ‖z‖) / 2) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos hpos (pr_jb_ge z) (by linarith)
      _ = (2 : ℝ) ^ r * (1 + ‖z‖) ^ (-r) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_inv_eq_mul]
          ring

/-- `b^(-k) = (b^k)⁻¹` for natural `k`, `b > 0`. -/
theorem pr_rpow_neg_nat {b : ℝ} (hb : 0 < b) (k : ℕ) : b ^ (-(k : ℝ)) = (b ^ k)⁻¹ := by
  rw [Real.rpow_neg hb.le, Real.rpow_natCast]

/-- Decay of the velocity derivative `‖Df_t(z)‖ ≤ C ⟨z⟩^{-8}` on `[0, T+1]`. -/
theorem pr_decay_fderiv {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 1 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 8 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Decay of the value `‖f_t(z)‖ ≤ C ⟨z⟩^{-8}` on `[0, T+1]`. -/
theorem pr_decay_value {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤ ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Integrability from a continuous pointwise decay bound `|g| ≤ K ⟨z⟩^{-7}`. -/
theorem pr_integrable_of_decay {g : Phase → ℝ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ z : Phase, ‖g z‖ ≤ K * japaneseBracket z ^ (-(7 : ℝ))) :
    Integrable g := by
  have hI := (pr_jb_rpow_integrable (r := 7) (by norm_num)).const_mul K
  exact hI.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hK)

/-- The Riesz field, as a function of the phase variable, is continuous (Lipschitz bound). -/
theorem pr_field_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous fun z : Phase => rieszField α f t (position z) := by
  obtain ⟨L, _, hL⟩ := h.field_boundedLipschitz.lipschitz
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  have hd : Continuous fun z : Phase => phaseDist z z0 := by
    unfold phaseDist phaseNorm phaseNormSq
    fun_prop
  have h0 : phaseDist z0 z0 = 0 := by simp [phaseDist, phaseNorm, phaseNormSq]
  have hlim : Filter.Tendsto (fun z : Phase => L * phaseDist z z0) (nhds z0) (nhds 0) := by
    have := (hd.const_mul L).tendsto z0
    simpa [h0] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hlim
  exact hL t ht z z0

/-- `⟨z⟩^{-8} * ⟨z⟩ = ⟨z⟩^{-7}`. -/
theorem pr_rpow_neg_succ {b : ℝ} (hb : 0 < b) :
    b ^ (-(8 : ℝ)) * b = b ^ (-(7 : ℝ)) := by
  rw [show (-(7 : ℝ)) = -(8 : ℝ) + 1 by norm_num, Real.rpow_add_one hb.ne']

/-- A velocity coordinate is bounded by `2⟨z⟩`. -/
theorem pr_norm_velocity_le (z : Phase) (i : Fin 3) :
    ‖velocity z i‖ ≤ 2 * japaneseBracket z := by
  have h1 : ‖velocity z i‖ ≤ ‖z‖ := (PiLp.norm_apply_le _ _).trans (norm_snd_le z)
  have h2 := pr_jb_ge z
  have h3 := norm_nonneg z
  linarith

/-- `c · f_t` is integrable for a continuous coefficient with linear growth bound. -/
theorem pr_int_coeff_value {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {c : Phase → ℝ} (hc : Continuous c)
    {K : ℝ} (hK0 : 0 ≤ K) (hcb : ∀ z : Phase, ‖c z‖ ≤ K * japaneseBracket z) :
    Integrable fun z => c z * f t z := by
  obtain ⟨CF, hCF0, hCF⟩ := pr_decay_value h
  refine pr_integrable_of_decay (K := K * CF) (hc.mul (h.contDiff_two t ht).continuous)
    (fun z => ?_)
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by positivity) (pr_jb_ge z)
  rw [norm_mul]
  calc ‖c z‖ * ‖f t z‖ ≤ (K * japaneseBracket z) * (CF * japaneseBracket z ^ (-(8 : ℝ))) :=
        mul_le_mul (hcb z) (hCF t ht z) (norm_nonneg _) (by positivity)
    _ = K * CF * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = K * CF * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- `c · ∂_dir f_t` is integrable for `‖dir‖ ≤ 1`. -/
theorem pr_int_coeff_fderiv {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {c : Phase → ℝ} (hc : Continuous c)
    {K : ℝ} (hK0 : 0 ≤ K) (hcb : ∀ z : Phase, ‖c z‖ ≤ K * japaneseBracket z)
    {dir : Phase} (hdir : ‖dir‖ ≤ 1) :
    Integrable fun z => c z * fderiv ℝ (f t) z dir := by
  obtain ⟨CD, hCD0, hCD⟩ := pr_decay_fderiv h
  have hfd : Continuous fun z => fderiv ℝ (f t) z :=
    (h.contDiff_two t ht).continuous_fderiv (by simp)
  refine pr_integrable_of_decay (K := K * CD) (hc.mul (hfd.clm_apply continuous_const))
    (fun z => ?_)
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by positivity) (pr_jb_ge z)
  rw [norm_mul]
  have hL : ‖fderiv ℝ (f t) z dir‖ ≤ ‖fderiv ℝ (f t) z‖ := by
    calc ‖fderiv ℝ (f t) z dir‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖dir‖ :=
          (fderiv ℝ (f t) z).le_opNorm dir
      _ ≤ ‖fderiv ℝ (f t) z‖ * 1 := mul_le_mul_of_nonneg_left hdir (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) z‖ := mul_one _
  calc ‖c z‖ * ‖fderiv ℝ (f t) z dir‖ ≤ (K * japaneseBracket z) * (CD * japaneseBracket z ^ (-(8 : ℝ))) :=
        mul_le_mul (hcb z) (hL.trans (hCD t ht z)) (norm_nonneg _) (by positivity)
    _ = K * CD * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = K * CD * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- Pointwise splitting of the Vlasov drift: `Df(v, E) = Σ_i v_i Df(e_i,0) + Σ_j E_j Df(0,e_j)`. -/
theorem pr_split_drift (L : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)
    (v E : EuclideanSpace ℝ (Fin 3)) :
    L (v, E) = (∑ i : Fin 3, v i * L ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0))
      + ∑ j : Fin 3, E j * L (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
  have : (v, E) = (v, (0 : EuclideanSpace ℝ (Fin 3))) + ((0 : EuclideanSpace ℝ (Fin 3)), E) := by
    simp
  rw [this, map_add, pr_clm_fst_sum, pr_clm_snd_sum]

/-- `1 ≤ ⟨z⟩`. -/
theorem pr_jb_one_le (z : Phase) : 1 ≤ japaneseBracket z := by
  unfold japaneseBracket phaseNormSq
  have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)

/-- The core centring identity: `∫ Df_t(z)(v, E_t(x)) dz = 0` for `t ∈ [0, T+1]`
(TeX 380–382, velocity integration of a gradient). -/
theorem pr_core_identity {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ z : Phase, fderiv ℝ (f t) z (velocity z, rieszField α f t (position z)) = 0 := by
  have hF : Differentiable ℝ (f t) := (h.contDiff_two t ht).differentiable (by simp)
  obtain ⟨CE, hCE0, hCE⟩ := h.field_boundedLipschitz.bounded
  have hEc : Continuous fun z : Phase => rieszField α f t (position z) :=
    pr_field_continuous h ht
  have hEb : ∀ z : Phase, ‖rieszField α f t (position z)‖ ≤ CE * japaneseBracket z := by
    intro z
    have h1 := hCE t ht z
    have h2 := pr_jb_one_le z
    nlinarith
  have hvc : ∀ i : Fin 3, Continuous fun z : Phase => velocity z i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd
  have hEcj : ∀ j : Fin 3, Continuous fun z : Phase => rieszField α f t (position z) j :=
    fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp hEc
  have hdir1 : ∀ i : Fin 3, ‖((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 := by
    intro i; rw [Prod.norm_def]; simp
  have hdir2 : ∀ j : Fin 3, ‖((0 : EuclideanSpace ℝ (Fin 3)), (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 := by
    intro j; rw [Prod.norm_def]; simp
  have hA : ∀ i : Fin 3, Integrable fun z : Phase =>
      velocity z i * fderiv ℝ (f t) z ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0) :=
    fun i => pr_int_coeff_fderiv h ht (hvc i) (by norm_num) (fun z => pr_norm_velocity_le z i) (hdir1 i)
  have hB : ∀ j : Fin 3, Integrable fun z : Phase =>
      rieszField α f t (position z) j *
        fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :=
    fun j => pr_int_coeff_fderiv h ht (hEcj j) hCE0
      (fun z => (PiLp.norm_apply_le _ _).trans (hEb z)) (hdir2 j)
  have hsplit : (fun z : Phase => fderiv ℝ (f t) z (velocity z, rieszField α f t (position z))) =
      fun z => (∑ i : Fin 3, velocity z i * fderiv ℝ (f t) z
          ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0))
        + ∑ j : Fin 3, rieszField α f t (position z) j *
          fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    funext z
    exact pr_split_drift (fderiv ℝ (f t) z) (velocity z) (rieszField α f t (position z))
  have hzA : ∀ i : Fin 3, ∫ z : Phase, velocity z i * fderiv ℝ (f t) z
      ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)), 0) = 0 := fun i =>
    pr_integral_coeff_lineDeriv hF (c := fun z : Phase => velocity z i)
      (fun z s => by simp [velocity])
      (pr_int_coeff_value h ht (hvc i) (by norm_num) (fun z => pr_norm_velocity_le z i))
      (hA i)
  have hzB : ∀ j : Fin 3, ∫ z : Phase, rieszField α f t (position z) j *
      fderiv ℝ (f t) z (0, (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) = 0 :=
    fun j => pr_integral_coeff_lineDeriv hF (c := fun z : Phase => rieszField α f t (position z) j)
      (fun z s => by simp [position])
      (pr_int_coeff_value h ht (hEcj j) hCE0
        (fun z => (PiLp.norm_apply_le _ _).trans (hEb z)))
      (hB j)
  rw [hsplit, integral_add (integrable_finsetSum _ fun i _ => hA i)
      (integrable_finsetSum _ fun j _ => hB j),
    integral_finsetSum _ (fun i _ => hA i), integral_finsetSum _ (fun j _ => hB j)]
  simp only [hzA, hzB, Finset.sum_const_zero, add_zero]

/-- The Vlasov drift is bounded by `K ⟨z⟩^{-7}` uniformly for `s ∈ [0, T+1]`. -/
theorem pr_drift_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖-(fderiv ℝ (f s) z (velocity z, rieszField α f s (position z)))‖ ≤
        K * japaneseBracket z ^ (-(7 : ℝ)) := by
  obtain ⟨CD, hCD0, hCD⟩ := pr_decay_fderiv h
  obtain ⟨CE, hCE0, hCE⟩ := h.field_boundedLipschitz.bounded
  refine ⟨CD * (2 + CE), by positivity, fun s hs z => ?_⟩
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le (by linarith [pr_jb_one_le z]) le_rfl
  have hb1 := pr_jb_one_le z
  have hz2 : ‖z‖ ≤ 2 * japaneseBracket z := by
    have := pr_jb_ge z; linarith [norm_nonneg z]
  have hvE : ‖(velocity z, rieszField α f s (position z))‖ ≤ 2 * japaneseBracket z + CE := by
    rw [Prod.norm_def]
    apply max_le
    · have : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
      linarith
    · have := hCE s hs z
      linarith
  rw [norm_neg]
  have hL : ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖ ≤
      ‖fderiv ℝ (f s) z‖ * (2 * japaneseBracket z + CE) :=
    ((fderiv ℝ (f s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hvE (norm_nonneg _))
  have hD := hCD s hs z
  calc ‖fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))‖
      ≤ (CD * japaneseBracket z ^ (-(8 : ℝ))) * (2 * japaneseBracket z + CE) :=
        hL.trans (mul_le_mul hD le_rfl (by linarith) (by positivity))
    _ ≤ (CD * japaneseBracket z ^ (-(8 : ℝ))) * ((2 + CE) * japaneseBracket z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = CD * (2 + CE) * (japaneseBracket z ^ (-(8 : ℝ)) * japaneseBracket z) := by ring
    _ = CD * (2 + CE) * japaneseBracket z ^ (-(7 : ℝ)) := by rw [pr_rpow_neg_succ hb]

/-- Time derivative of the mass at interior times vanishes. -/
theorem pr_mass_hasDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (T + 1)) :
    HasDerivAt (fun s => ∫ z : Phase, f s z) 0 t := by
  obtain ⟨K, hK0, hK⟩ := pr_drift_bound h
  have hIcc : t ∈ profileTimeInterval T := Set.Ioo_subset_Icc_self ht
  have hbI : Integrable (fun z : Phase => K * japaneseBracket z ^ (-(7 : ℝ))) :=
    (pr_jb_rpow_integrable (r := 7) (by norm_num)).const_mul K
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Phase)) (F := fun s z => f s z)
    (F' := fun s z => -(fderiv ℝ (f s) z (velocity z, rieszField α f s (position z))))
    (x₀ := t) (s := Set.Ioo 0 (T + 1)) (bound := fun z => K * japaneseBracket z ^ (-(7 : ℝ)))
    (Ioo_mem_nhds ht.1 ht.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs =>
      (h.contDiff_two s (Set.Ioo_subset_Icc_self hs)).continuous.aestronglyMeasurable)
    (h.classical.integrable t hIcc)
    ((((h.contDiff_two t hIcc).continuous_fderiv (by simp)).clm_apply
      ((continuous_snd).prodMk (pr_field_continuous h hIcc))).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z s hs => hK s (Set.Ioo_subset_Icc_self hs) z)
    hbI
    (Filter.Eventually.of_forall fun z s hs => pr_hasDerivAt_time h hs z)
  have hz : ∫ z : Phase, -(fderiv ℝ (f t) z (velocity z, rieszField α f t (position z))) = 0 := by
    rw [integral_neg, pr_core_identity h hIcc, neg_zero]
  have := hmain.2
  rw [hz] at this
  exact this

/-- Continuity of the mass `s ↦ ∫ f_s` on `[0, T+1]` (dominated convergence). -/
theorem pr_mass_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ContinuousOn (fun s => ∫ z : Phase, f s z) (profileTimeInterval T) := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_value h
  have hbI : Integrable (fun z : Phase => C * japaneseBracket z ^ (-(8 : ℝ))) :=
    (pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul C
  refine continuousOn_of_dominated (bound := fun z => C * japaneseBracket z ^ (-(8 : ℝ)))
    (fun s hs => (h.contDiff_two s hs).continuous.aestronglyMeasurable)
    (fun s hs => Filter.Eventually.of_forall fun z => hC s hs z) hbI
    (Filter.Eventually.of_forall fun z => ?_)
  exact h.classical.contDiffOn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    (fun s hs => ⟨hs, Set.mem_univ z⟩)

/-- Mass conservation (TeX 85, 106–114): `∫ f_t dz = 1` for all `t ∈ [0, T+1]`. -/
theorem pr_mass_one {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∀ t ∈ profileTimeInterval T, ∫ z : Phase, f t z = 1 := by
  have hT := h.hT
  have hpos : (0 : ℝ) < T + 1 := by linarith
  have hcont := pr_mass_continuousOn h
  have hconst : Set.EqOn (fun s => ∫ z : Phase, f s z)
      (fun _ => ∫ z : Phase, f ((T + 1) / 2) z) (Set.Ioo 0 (T + 1)) := by
    intro x hx
    have hmid : (T + 1) / 2 ∈ Set.Ioo 0 (T + 1) := ⟨by linarith, by linarith⟩
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo (convex_Ioo _ _).isPreconnected
      (fun y hy => (pr_mass_hasDerivAt h hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (pr_mass_hasDerivAt h hy).deriv) hx hmid
  have hEq : Set.EqOn (fun s => ∫ z : Phase, f s z)
      (fun _ => ∫ z : Phase, f ((T + 1) / 2) z) (profileTimeInterval T) := by
    refine Set.EqOn.of_subset_closure hconst hcont continuousOn_const
      Set.Ioo_subset_Icc_self ?_
    rw [closure_Ioo hpos.ne]
    exact fun x hx => hx
  intro t ht
  have h1 : ∫ z : Phase, f t z = ∫ z : Phase, f ((T + 1) / 2) z := hEq ht
  have h0 : ∫ z : Phase, f 0 z = ∫ z : Phase, f ((T + 1) / 2) z :=
    hEq (show (0 : ℝ) ∈ profileTimeInterval T from ⟨le_rfl, by linarith⟩)
  rw [h1, ← h0, h.initial_mass_one]

end RieszChaos.Proofs
