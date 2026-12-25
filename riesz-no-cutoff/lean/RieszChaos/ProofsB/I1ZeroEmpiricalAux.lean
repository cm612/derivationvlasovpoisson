module

public import RieszChaos.ProofsB.I1KC
public import RieszChaos.Main.ProcessData
public import RieszChaos.ProofsB.HSVolterra

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

/-- The fourth moment of a difference of two coordinates of an isonormal
process is `gaussFourth * ‖a - b‖^4`. -/
lemma isonormal_fourth_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : RieszChaos.IsonormalProcess μ W) (a b : H) :
    ∫ ω, |W a ω - W b ω| ^ 4 ∂μ =
      (‖a - b‖ ^ 2) ^ 2 * RieszChaos.ProofsB.Wiener.gaussFourth := by
  let Z : Ω → ℝ := fun ω => W a ω - W b ω
  have hm2a : MemLp (W a) 2 μ := (hW.memLp_coord a).mono_exponent (by norm_num)
  have hm2b : MemLp (W b) 2 μ := (hW.memLp_coord b).mono_exponent (by norm_num)
  have hm2Z : MemLp Z 2 μ := by
    have hfun : Z = W a - W b := by ext ω; rfl
    rw [hfun]
    exact hm2a.sub hm2b
  have hm4a : MemLp (W a) 4 μ := hW.memLp_coord a
  have hm4b : MemLp (W b) 4 μ := hW.memLp_coord b
  have hint_Z : ∫ ω, Z ω ∂μ = 0 := by
    have ha : Integrable (W a) μ := hm4a.integrable (by norm_num)
    have hb : Integrable (W b) μ := hm4b.integrable (by norm_num)
    simp only [Z]
    rw [integral_sub ha hb, hW.integral_coord a, hW.integral_coord b, sub_zero]
  have hvar : Var[Z; μ] = ‖a - b‖ ^ 2 := by
    rw [← covariance_self hm2Z.aemeasurable]
    change cov[W a - W b, W a - W b; μ] = ‖a - b‖ ^ 2
    rw [covariance_sub_sub hm2a hm2b hm2a hm2b,
      hW.covariance_coord a a, hW.covariance_coord a b,
      hW.covariance_coord b a, hW.covariance_coord b b]
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq a,
      real_inner_self_eq_norm_sq b, real_inner_comm b a]
    ring
  -- law of Z
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
  have hZlaw : HasGaussianLaw Z μ := by
    have hpair := RieszChaos.hasGaussianLaw_pair hW a b
    have hmap := hpair.map_fun L
    convert hmap using 1
    ext ω
    simp [Z, L]
  have hmapZ := hZlaw.map_eq_gaussianReal
  rw [hint_Z, hvar] at hmapZ
  have h1 : ∫ ω, Z ω ^ 4 ∂μ = ∫ x, x ^ 4 ∂(μ.map Z) := by
    symm
    exact integral_map hZlaw.aemeasurable (by fun_prop)
  have habs : (fun ω => |W a ω - W b ω| ^ 4) = fun ω => Z ω ^ 4 := by
    funext ω
    have hsq : |Z ω| ^ 2 = Z ω ^ 2 := sq_abs (Z ω)
    calc |W a ω - W b ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
      _ = (Z ω ^ 2) ^ 2 := by rw [hsq]
      _ = Z ω ^ 4 := by ring
  rw [habs, h1, hmapZ]
  have hv : ((‖a - b‖ ^ 2).toNNReal : ℝ) = ‖a - b‖ ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  -- rewrite the integral using the explicit NNReal
  have hint_eq := RieszChaos.ProofsB.Wiener.integral_pow_four_gaussianReal
    (‖a - b‖ ^ 2).toNNReal
  rw [hint_eq, hv]

end RieszChaos.I1

namespace RieszChaos.I1

open RieszChaos

/-- Pointwise Lipschitz bound in time for an admissible `ProcessTest`. -/
lemma processTest_pointwise_lipschitz {T : ℝ} {f : ℝ → Phase → ℝ}
    (φ : ProcessTest f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ z : Phase, |φ.toFun t z - φ.toFun s z| ≤ C * |t - s| := by
  obtain ⟨C, hC0, hC⟩ := φ.bound_time_deriv
  refine ⟨C, hC0, fun s hs t ht z => ?_⟩
  have hline : ContDiff ℝ 1 (fun r : ℝ => (r, z)) := by fun_prop
  have hmaps : Set.MapsTo (fun r : ℝ => (r, z)) (Set.Icc (0 : ℝ) T)
      (processTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro r hr
    exact ⟨hr, Set.mem_univ _⟩
  have hcontDiff_line : ContDiffOn ℝ 1 (fun r : ℝ => φ.toFun r z) (Set.Icc (0 : ℝ) T) :=
    φ.contDiff.comp hline.contDiffOn hmaps
  have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r' : ℝ => φ.toFun r' z) (timeDerivOn T φ.toFun r z)
        (Set.Icc (0 : ℝ) T) r := by
    intro r hr
    have hdiff : DifferentiableWithinAt ℝ (fun r' : ℝ => φ.toFun r' z)
        (Set.Icc (0 : ℝ) T) r :=
      (hcontDiff_line.differentiableOn (by norm_num)) r hr
    have hfd := hdiff.hasFDerivWithinAt.hasDerivWithinAt
    simpa [timeDerivOn, processTimeInterval] using hfd
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖timeDerivOn T φ.toFun r z‖ ≤ C := by
    intro r hr
    rw [Real.norm_eq_abs]
    exact hC r hr z
  have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => φ.toFun r z) (f' := fun r : ℝ => timeDerivOn T φ.toFun r z)
    hderiv hbound hs ht
  simpa [Real.norm_eq_abs, Real.dist_eq] using hmvt

/-- `L²(f_0 dz)` Lipschitz bound in time for an admissible `ProcessTest`. -/
lemma processTest_toLp_lipschitz {T : ℝ} {f : ℝ → Phase → ℝ}
    (φ : ProcessTest f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖φ.toLp t - φ.toLp s‖ ≤ C * |t - s| := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := φ.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  obtain ⟨C1, hC10, hC1⟩ := processTest_pointwise_lipschitz φ
  refine ⟨C1 * Real.sqrt (μ.real Set.univ), mul_nonneg hC10 (Real.sqrt_nonneg _),
    fun s hs t ht => ?_⟩
  set K : ℝ := C1 * |t - s| with hK
  have hK0 : 0 ≤ K := mul_nonneg hC10 (abs_nonneg _)
  have hpoint : ∀ z : Phase, |φ.toFun t z - φ.toFun s z| ≤ K := by
    intro z
    exact hC1 s hs t ht z
  have hsq_eq : ‖φ.toLp t - φ.toLp s‖ ^ 2 =
      ∫ z, (((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ⟪((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z,
      ((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z⟫_ℝ = _
    rw [RCLike.inner_apply]
    simp [sq]
  have hae_bound : (fun z : Phase =>
      (((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2) ≤ᵐ[μ]
      fun _ : Phase => K ^ 2 := by
    filter_upwards [Lp.coeFn_sub (φ.toLp t) (φ.toLp s),
      φ.ae_eq_toLp t ht, φ.ae_eq_toLp s hs] with z hsub hzt hzs
    have hval : ((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z =
        φ.toFun t z - φ.toFun s z := by
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [hzt, hzs]
    rw [hval]
    have habs := hpoint z
    have hnonneg : 0 ≤ |φ.toFun t z - φ.toFun s z| := abs_nonneg _
    nlinarith [sq_abs (φ.toFun t z - φ.toFun s z), abs_nonneg (φ.toFun t z - φ.toFun s z),
      hK0, sq_nonneg (|φ.toFun t z - φ.toFun s z|)]
  have hint_u : Integrable (fun z : Phase =>
      (((φ.toLp t - φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2) μ :=
    (Lp.memLp (φ.toLp t - φ.toLp s)).integrable_sq
  have hint_const : Integrable (fun _ : Phase => K ^ 2) μ := integrable_const _
  have hle := integral_mono_ae hint_u hint_const hae_bound
  have hconst_int : ∫ _ : Phase, K ^ 2 ∂μ = μ.real Set.univ * K ^ 2 := by
    rw [integral_const, smul_eq_mul]
  have hsq_le : ‖φ.toLp t - φ.toLp s‖ ^ 2 ≤ μ.real Set.univ * K ^ 2 := by
    rw [hsq_eq]
    exact hle.trans (le_of_eq hconst_int)
  have hsqrt_le : ‖φ.toLp t - φ.toLp s‖ ≤ Real.sqrt (μ.real Set.univ * K ^ 2) := by
    have h0 : 0 ≤ (μ.real Set.univ * K ^ 2) := by
      apply mul_nonneg (measureReal_nonneg) (sq_nonneg K)
    exact (Real.le_sqrt (norm_nonneg _) h0).2 hsq_le
  have hsimp : Real.sqrt (μ.real Set.univ * K ^ 2) =
      Real.sqrt (μ.real Set.univ) * K := by
    rw [Real.sqrt_mul (measureReal_nonneg), Real.sqrt_sq hK0]
  rw [hsimp] at hsqrt_le
  simpa [hK, mul_assoc, mul_left_comm, mul_comm] using hsqrt_le

end RieszChaos.I1


namespace RieszChaos.I1

open RieszChaos

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Strong continuity of `s ↦ U_{s,0} x` on `[0,t]` for a packaged
`LinearisedData`. -/
lemma I1_U_continuousOn_apply (D : LinearisedData α T f) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- Uniform bound on `‖D.Tfam s‖` over the profile interval. -/
lemma I1_Tfam_uniform_bound (D : LinearisedData α T f) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Tfam s‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn D.T_continuous
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hC s hs).trans (le_max_left _ _)

/-- Uniform operator-norm bound for `D.Ufam s 0` on `profileTimeInterval T`. -/
lemma I1_Ufam_norm_bound (D : LinearisedData α T f) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨MT, hMT0, hMT⟩ := I1_Tfam_uniform_bound D hT
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have hsp : s ∈ profileTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) :=
      (I1_U_continuousOn_apply D hT hmem x).norm
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
        g u ≤ ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ profileTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, MT * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
        intro r hr
        exact ((D.Tfam r).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hMT r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, MT * g r := by linarith
        _ = ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T + 1) (A := ‖x‖) (K := MT)
      (by linarith) hMT0 hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (MT * s) := hs'
      _ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hMT0)
  refine ⟨Real.exp (MT * (T + 1)), (Real.exp_pos _).le, fun s hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s ⟨hs.1, hs.2⟩
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := h
    _ = Real.exp (MT * (T + 1)) * ‖x‖ := by ring

end PropagatorBounds

end RieszChaos.I1

namespace RieszChaos.I1

open RieszChaos

lemma inner_intervalIntegral_left_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {y : E} {s t : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) :
    ⟪∫ r in s..t, f r, y⟫_ℝ = ∫ r in s..t, ⟪f r, y⟫_ℝ := by
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  have hint : Integrable f (volume.restrict (Set.Ioc s t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hf
  have hcomm : (fun r : ℝ => ⟪f r, y⟫_ℝ) = fun r : ℝ => ⟪y, f r⟫_ℝ := by
    funext r
    exact real_inner_comm _ _
  change ⟪∫ r, f r ∂(volume.restrict (Set.Ioc s t)), y⟫_ℝ =
    ∫ r, ⟪f r, y⟫_ℝ ∂(volume.restrict (Set.Ioc s t))
  rw [hcomm, integral_inner hint y, real_inner_comm]

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Duhamel difference bound for the adjoint propagator. -/
lemma I1_adjoint_diff_norm_le (D : LinearisedData α T f) (hT : 0 ≤ T)
    {MT MU : ℝ} (hMT0 : 0 ≤ MT)
    (hMT : ∀ r ∈ profileTimeInterval T, ‖D.Tfam r‖ ≤ MT)
    (hMU0 : 0 ≤ MU) (hMU : ∀ r ∈ profileTimeInterval T, ‖D.Ufam r 0‖ ≤ MU)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hst : s ≤ t) (y : Lp ℝ 2 (vlasovMeasure f 0)) :
    ‖((D.Ufam t 0)†) y - ((D.Ufam s 0)†) y‖ ≤ MU * MT * (t - s) * ‖y‖ := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let E := Lp ℝ 2 (vlasovMeasure f 0)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hT]⟩
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hT]⟩
  have hmemTop : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  have hDuhamel : ∀ x : E,
      D.Ufam t 0 x - D.Ufam s 0 x =
        - ∫ r in s..t, D.Tfam r (D.Ufam r 0 x) := by
    intro x
    have hcomp_ts : D.Ufam t s (D.Ufam s 0 x) = D.Ufam t 0 x := by
      have h := congrArg (fun L : E →L[ℝ] E => L x)
        (D.propagator.composition t ht' s hs' 0 h0)
      simpa [ContinuousLinearMap.comp_apply] using h
    have hcongr : ∀ r ∈ Set.uIcc s t,
        D.Tfam r (D.Ufam r s (D.Ufam s 0 x)) =
          D.Tfam r (D.Ufam r 0 x) := by
      intro r hr
      rw [Set.uIcc_of_le hst] at hr
      have hr' : r ∈ profileTimeInterval T :=
        ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2, hT]⟩
      have hcomp := congrArg (fun L : E →L[ℝ] E => L x)
        (D.propagator.composition r hr' s hs' 0 h0)
      have : D.Ufam r s (D.Ufam s 0 x) = D.Ufam r 0 x := by
        simpa [ContinuousLinearMap.comp_apply] using hcomp
      rw [this]
    have hIntEq : (∫ r in s..t, D.Tfam r (D.Ufam r s (D.Ufam s 0 x))) =
        ∫ r in s..t, D.Tfam r (D.Ufam r 0 x) :=
      intervalIntegral.integral_congr hcongr
    have h1 := D.propagator.integral_eq s hs' t ht' (D.Ufam s 0 x)
    rw [hIntEq, hcomp_ts] at h1
    rw [h1]
    abel
  let w : E := ((D.Ufam t 0)†) y - ((D.Ufam s 0)†) y
  have hinner : ∀ x : E,
      ⟪x, w⟫_ℝ = - ∫ r in s..t, ⟪D.Ufam r 0 x, ((D.Tfam r)†) y⟫_ℝ := by
    intro x
    have hfirst : ⟪x, w⟫_ℝ = ⟪D.Ufam t 0 x - D.Ufam s 0 x, y⟫_ℝ := by
      simp only [w]
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right (D.Ufam t 0) x y,
        ContinuousLinearMap.adjoint_inner_right (D.Ufam s 0) x y, inner_sub_left]
    have hint_int : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume s t := by
      have hUcont : ContinuousOn (fun r : ℝ => D.Ufam r 0 x) (profileTimeInterval T) :=
        I1_U_continuousOn_apply D hT hmemTop x
      have hsub : Set.Icc s t ⊆ profileTimeInterval T := fun r hr =>
        ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2, hT]⟩
      have hcont : ContinuousOn (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) (Set.Icc s t) :=
        (D.T_continuous.clm_apply hUcont).mono hsub
      have hcontU : ContinuousOn (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) (Set.uIcc s t) :=
        hcont.mono (by rw [Set.uIcc_of_le hst])
      exact hcontU.intervalIntegrable
    have hcongr : ∀ r ∈ Set.uIcc s t,
        ⟪D.Tfam r (D.Ufam r 0 x), y⟫_ℝ =
          ⟪D.Ufam r 0 x, ((D.Tfam r)†) y⟫_ℝ := by
      intro r hr
      exact (ContinuousLinearMap.adjoint_inner_right (D.Tfam r) (D.Ufam r 0 x) y).symm
    calc ⟪x, w⟫_ℝ = ⟪D.Ufam t 0 x - D.Ufam s 0 x, y⟫_ℝ := hfirst
      _ = ⟪- ∫ r in s..t, D.Tfam r (D.Ufam r 0 x), y⟫_ℝ := by rw [hDuhamel x]
      _ = - ⟪∫ r in s..t, D.Tfam r (D.Ufam r 0 x), y⟫_ℝ := inner_neg_left _ _
      _ = - ∫ r in s..t, ⟪D.Tfam r (D.Ufam r 0 x), y⟫_ℝ := by
          rw [inner_intervalIntegral_left_aux hst hint_int]
      _ = - ∫ r in s..t, ⟪D.Ufam r 0 x, ((D.Tfam r)†) y⟫_ℝ := by
          congr 1
          exact intervalIntegral.integral_congr hcongr
  have hinner_w := hinner w
  have hnorm_sq : ‖w‖ ^ 2 =
      - (∫ r in s..t, ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner_w
  have hpt : ∀ r ∈ Set.Icc s t,
      ‖⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖ ≤ MU * MT * ‖w‖ * ‖y‖ := by
    intro r hr
    have hr' : r ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2, hT]⟩
    have hU : ‖D.Ufam r 0 w‖ ≤ MU * ‖w‖ :=
      ((D.Ufam r 0).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hMU r hr') (norm_nonneg _))
    have hAdj : ‖((D.Tfam r)†) y‖ ≤ MT * ‖y‖ := by
      have hnorm_adj : ‖((D.Tfam r)†)‖ = ‖D.Tfam r‖ :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).norm_map (D.Tfam r)
      calc ‖((D.Tfam r)†) y‖ ≤ ‖(D.Tfam r)†‖ * ‖y‖ := ((D.Tfam r)†).le_opNorm y
        _ = ‖D.Tfam r‖ * ‖y‖ := by rw [hnorm_adj]
        _ ≤ MT * ‖y‖ := mul_le_mul_of_nonneg_right (hMT r hr') (norm_nonneg _)
    calc ‖⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖
        ≤ ‖D.Ufam r 0 w‖ * ‖((D.Tfam r)†) y‖ := abs_real_inner_le_norm _ _
      _ ≤ (MU * ‖w‖) * (MT * ‖y‖) :=
          mul_le_mul hU hAdj (norm_nonneg _) (mul_nonneg hMU0 (norm_nonneg _))
      _ = MU * MT * ‖w‖ * ‖y‖ := by ring
  have hcont_inner : ContinuousOn (fun r : ℝ =>
      ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ) (Set.Icc s t) := by
    have hUcont : ContinuousOn (fun r : ℝ => D.Ufam r 0 w) (profileTimeInterval T) :=
      I1_U_continuousOn_apply D hT hmemTop w
    have hTa : ContinuousOn (fun r : ℝ => (D.Tfam r)†) (profileTimeInterval T) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_continuousOn
        D.T_continuous
    have hTcont : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) y) (profileTimeInterval T) :=
      hTa.clm_apply continuousOn_const
    have hsub : Set.Icc s t ⊆ profileTimeInterval T := fun r hr =>
      ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2, hT]⟩
    exact hUcont.inner hTcont |>.mono hsub
  have hint_main : IntervalIntegrable (fun r : ℝ =>
      ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ) volume s t := by
    have hcontU : ContinuousOn (fun r : ℝ =>
        ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ) (Set.uIcc s t) :=
      hcont_inner.mono (by rw [Set.uIcc_of_le hst])
    exact hcontU.intervalIntegrable
  have hint_bound : IntervalIntegrable (fun r : ℝ =>
      ‖⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖) volume s t := hint_main.norm
  have hint_rhs : IntervalIntegrable (fun _ : ℝ => MU * MT * ‖w‖ * ‖y‖) volume s t :=
    intervalIntegrable_const
  have hnorm_bound : ‖∫ r in s..t, ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖ ≤
      (t - s) * (MU * MT * ‖w‖ * ‖y‖) := by
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hst
      (f := fun r : ℝ => ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ)
    have hmono := intervalIntegral.integral_mono_on hst hint_bound hint_rhs hpt
    have hconst : ∫ r in s..t, (MU * MT * ‖w‖ * ‖y‖) =
        (t - s) * (MU * MT * ‖w‖ * ‖y‖) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    calc ‖∫ r in s..t, ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖
        ≤ ∫ r in s..t, ‖⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖ := hnorm_le
      _ ≤ ∫ r in s..t, (MU * MT * ‖w‖ * ‖y‖) := hmono
      _ = (t - s) * (MU * MT * ‖w‖ * ‖y‖) := hconst
  have hquad : ‖w‖ ^ 2 ≤ (t - s) * (MU * MT * ‖w‖ * ‖y‖) := by
    rw [hnorm_sq]
    calc - (∫ r in s..t, ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ)
        ≤ ‖∫ r in s..t, ⟪D.Ufam r 0 w, ((D.Tfam r)†) y⟫_ℝ‖ := by
          rw [Real.norm_eq_abs]
          exact neg_le_abs _
      _ ≤ (t - s) * (MU * MT * ‖w‖ * ‖y‖) := hnorm_bound
  by_cases hw0 : ‖w‖ = 0
  · change ‖w‖ ≤ MU * MT * (t - s) * ‖y‖
    rw [hw0]
    positivity
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have hrewrite : (t - s) * (MU * MT * ‖w‖ * ‖y‖) =
        (MU * MT * (t - s) * ‖y‖) * ‖w‖ := by ring
    rw [hrewrite] at hquad
    have hquad' : ‖w‖ * ‖w‖ ≤ (MU * MT * (t - s) * ‖y‖) * ‖w‖ := by
      simpa [sq] using hquad
    exact le_of_mul_le_mul_right hquad' hwpos

end PropagatorBounds


/-- Uniform `L²(f_0 dz)` norm bound for an admissible `ProcessTest`. -/
lemma processTest_toLp_norm_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (φ : ProcessTest f T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ‖φ.toLp s‖ ≤ B := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := φ.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  obtain ⟨Cb, hCb0, hCb⟩ := φ.bound_value
  refine ⟨Cb * Real.sqrt (μ.real Set.univ), mul_nonneg hCb0 (Real.sqrt_nonneg _),
    fun s hs => ?_⟩
  have hsq_eq : ‖φ.toLp s‖ ^ 2 =
      ∫ z, (((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq]
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change ⟪((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z,
      ((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z⟫_ℝ = _
    rw [RCLike.inner_apply]
    simp [sq]
  have hae_bound : (fun z : Phase =>
      (((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2) ≤ᵐ[μ]
      fun _ : Phase => Cb ^ 2 := by
    filter_upwards [φ.ae_eq_toLp s hs] with z hzs
    have hval : ((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z = φ.toFun s z := hzs
    rw [hval]
    have habs : |φ.toFun s z| ≤ Cb := hCb s hs z
    have hnonneg : 0 ≤ |φ.toFun s z| := abs_nonneg _
    nlinarith [sq_abs (φ.toFun s z), sq_nonneg (|φ.toFun s z|)]
  have hint_u : Integrable (fun z : Phase =>
      (((φ.toLp s : Lp ℝ 2 μ) : Phase → ℝ) z) ^ 2) μ :=
    (Lp.memLp (φ.toLp s)).integrable_sq
  have hint_const : Integrable (fun _ : Phase => Cb ^ 2) μ := integrable_const _
  have hle := integral_mono_ae hint_u hint_const hae_bound
  have hconst_int : ∫ _ : Phase, Cb ^ 2 ∂μ = μ.real Set.univ * Cb ^ 2 := by
    rw [integral_const, smul_eq_mul]
  have hsq_le : ‖φ.toLp s‖ ^ 2 ≤ μ.real Set.univ * Cb ^ 2 := by
    rw [hsq_eq]
    exact hle.trans (le_of_eq hconst_int)
  have hsqrt_le : ‖φ.toLp s‖ ≤ Real.sqrt (μ.real Set.univ * Cb ^ 2) := by
    have h0 : 0 ≤ (μ.real Set.univ * Cb ^ 2) :=
      mul_nonneg measureReal_nonneg (sq_nonneg Cb)
    exact (Real.le_sqrt (norm_nonneg _) h0).2 hsq_le
  have hsimp : Real.sqrt (μ.real Set.univ * Cb ^ 2) =
      Real.sqrt (μ.real Set.univ) * Cb := by
    rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq hCb0]
  rw [hsimp] at hsqrt_le
  simpa [mul_comm] using hsqrt_le

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- `L²` Lipschitz bound in time for `U_t^* φ_t` (the adjoint test class). -/
lemma adjointTestClass_lipschitz (D : LinearisedData α T f) (hT : 0 ≤ T)
    (φ : ProcessTest f T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖adjointTestClass D φ t - adjointTestClass D φ s‖ ≤ L * |t - s| := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let E := Lp ℝ 2 (vlasovMeasure f 0)
  obtain ⟨MT, hMT0, hMT⟩ := I1_Tfam_uniform_bound D hT
  obtain ⟨MU, hMU0, hMU⟩ := I1_Ufam_norm_bound D hT
  obtain ⟨Cφ, hCφ0, hCφ⟩ := processTest_toLp_lipschitz φ
  obtain ⟨B, hB0, hB⟩ := processTest_toLp_norm_bound φ
  refine ⟨MU * (Cφ + MT * B), mul_nonneg hMU0 (by positivity), fun s hs t ht => ?_⟩
  have bound_le : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) T → b ∈ Set.Icc (0 : ℝ) T →
      a ≤ b →
      ‖adjointTestClass D φ b - adjointTestClass D φ a‖ ≤
        MU * (Cφ + MT * B) * |b - a| := by
    intro a b ha hb hab
    have hnorm_adj : ‖((D.Ufam b 0)†)‖ = ‖D.Ufam b 0‖ :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).norm_map (D.Ufam b 0)
    have hsplit : adjointTestClass D φ b - adjointTestClass D φ a =
        ((D.Ufam b 0)†) (φ.toLp b - φ.toLp a) +
          ((((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a))) := by
      simp only [adjointTestClass, U_t]
      rw [map_sub ((D.Ufam b 0)†) (φ.toLp b) (φ.toLp a)]
      abel
    have h1 : ‖((D.Ufam b 0)†) (φ.toLp b - φ.toLp a)‖ ≤ MU * (Cφ * |b - a|) := by
      have hle := ((D.Ufam b 0)†).le_opNorm (φ.toLp b - φ.toLp a)
      rw [hnorm_adj] at hle
      have hMU' : ‖D.Ufam b 0‖ ≤ MU := hMU b ⟨hb.1, by linarith [hb.2, hT]⟩
      have h2 : ‖φ.toLp b - φ.toLp a‖ ≤ Cφ * |b - a| := hCφ a ha b hb
      calc ‖((D.Ufam b 0)†) (φ.toLp b - φ.toLp a)‖
          ≤ ‖D.Ufam b 0‖ * ‖φ.toLp b - φ.toLp a‖ := hle
        _ ≤ MU * (Cφ * |b - a|) :=
            mul_le_mul hMU' h2 (norm_nonneg _) hMU0
    have h2 : ‖(((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a))‖ ≤
        MU * MT * (b - a) * B := by
      have hduh := I1_adjoint_diff_norm_le D hT hMT0 hMT hMU0 hMU ha hb hab (φ.toLp a)
      have hB' : ‖φ.toLp a‖ ≤ B := hB a ha
      have hnonneg : 0 ≤ MU * MT * (b - a) :=
        mul_nonneg (mul_nonneg hMU0 hMT0) (sub_nonneg.mpr hab)
      calc ‖(((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a))‖
          ≤ MU * MT * (b - a) * ‖φ.toLp a‖ := hduh
        _ ≤ MU * MT * (b - a) * B := mul_le_mul_of_nonneg_left hB' hnonneg
    have hsum := norm_add_le (((D.Ufam b 0)†) (φ.toLp b - φ.toLp a))
      ((((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a)))
    have habs : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
    have h1' : ‖((D.Ufam b 0)†) (φ.toLp b - φ.toLp a)‖ ≤ MU * (Cφ * (b - a)) := by
      simpa [habs] using h1
    rw [habs]
    calc ‖adjointTestClass D φ b - adjointTestClass D φ a‖
        = ‖((D.Ufam b 0)†) (φ.toLp b - φ.toLp a) +
            ((((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a)))‖ := by
          rw [hsplit]
      _ ≤ ‖((D.Ufam b 0)†) (φ.toLp b - φ.toLp a)‖ +
            ‖(((D.Ufam b 0)†) (φ.toLp a)) - (((D.Ufam a 0)†) (φ.toLp a))‖ := hsum
      _ ≤ MU * (Cφ * (b - a)) + MU * MT * (b - a) * B := add_le_add h1' h2
      _ = MU * (Cφ + MT * B) * (b - a) := by ring
  rcases le_total s t with hst | hts
  · have := bound_le hs ht hst
    simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using this
  · have h := bound_le ht hs hts
    have hsym : adjointTestClass D φ t - adjointTestClass D φ s =
        -(adjointTestClass D φ s - adjointTestClass D φ t) := by abel
    rw [hsym, norm_neg]
    have habs : |s - t| = |t - s| := abs_sub_comm s t
    rw [← habs]
    exact h

end PropagatorBounds


/-- Integrability of `|W a - W b|^4` for an isonormal process. -/
lemma isonormal_abs_pow_four_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : RieszChaos.IsonormalProcess μ W)
    (a b : H) :
    Integrable (fun ω => |W a ω - W b ω| ^ 4) μ := by
  let Z : Ω → ℝ := fun ω => W a ω - W b ω
  have hm4a : MemLp (W a) 4 μ := hW.memLp_coord a
  have hm4b : MemLp (W b) 4 μ := hW.memLp_coord b
  have hm4Z : MemLp Z 4 μ := by
    have hfun : Z = W a - W b := by ext ω; rfl
    rw [hfun]
    exact hm4a.sub hm4b
  have hint_norm : Integrable (fun ω => ‖Z ω‖ ^ 4) μ :=
    hm4Z.integrable_norm_pow'
  refine hint_norm.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [Z, Real.norm_eq_abs]

end RieszChaos.I1
