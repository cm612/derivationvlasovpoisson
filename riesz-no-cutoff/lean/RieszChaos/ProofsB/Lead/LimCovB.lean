module

public import RieszChaos.ProofsB.Lead.LimCovA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ RieszChaos.LimNorm RieszChaos.LimCovA

namespace RieszChaos.LimCovB

/-- Layer limit: `ℓ_N · softBeta f (u/ℓ_N) → softKappa f · u`. -/
theorem lim_beta_layer {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ => L N * softBeta f (u / L N)) atTop (𝓝 (softKappa f * u)) := by
  have hcI : ContinuousOn (landauCoefficient f) (Icc 0 T0) :=
    continuousOn_landauCoefficientAux hf hT0
  have h0 : (0:ℝ) ∈ Icc 0 T0 := ⟨le_rfl, hT0.le⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T0)).exists_bound_of_continuousOn hcI
  have hLpos : ∀ᶠ N in atTop, 1 ≤ L N := hL.eventually_ge_atTop 1
  have hid : ∀ N : ℕ, 0 < L N →
      L N * softBeta f (u / L N) = Real.pi * ∫ x in (0:ℝ)..u, landauCoefficient f (x / L N) := by
    intro N hpos
    have hc := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := u)
      (f := landauCoefficient f) hpos.ne'
    rw [zero_div] at hc
    rw [hc, smul_eq_mul]
    unfold softBeta
    ring
  have hsmall : ∀ᶠ N in atTop, u / L N ≤ T0 :=
    ((Tendsto.div_atTop tendsto_const_nhds hL).eventually (Iic_mem_nhds hT0))
  have hlim : Tendsto (fun N : ℕ => ∫ x in (0:ℝ)..u, landauCoefficient f (x / L N)) atTop
      (𝓝 (∫ x in (0:ℝ)..u, landauCoefficient f 0)) := by
    simp only [intervalIntegral.integral_of_le hu]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [hLpos, hsmall] with N hN1 hN2
      have hcont : ContinuousOn (fun a : ℝ => landauCoefficient f (a / L N)) (Ioc 0 u) := by
        refine hcI.comp (continuous_id.div_const (L N)).continuousOn ?_
        intro a ha
        refine ⟨div_nonneg ha.1.le (by linarith), ?_⟩
        exact (div_le_div_of_nonneg_right (ha.2.trans (le_refl u)) (by linarith)).trans hN2
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hLpos, hsmall] with N hN1 hN2
      refine (ae_restrict_mem measurableSet_Ioc).mono (fun a ha => ?_)
      refine hM _ ⟨div_nonneg ha.1.le (by linarith), ?_⟩
      exact (div_le_div_of_nonneg_right ha.2 (by linarith)).trans hN2
    · exact integrable_const M
    · refine (ae_restrict_mem measurableSet_Ioc).mono (fun a ha => ?_)
      have hg : Tendsto (fun N : ℕ => a / L N) atTop (𝓝[Icc 0 T0] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨Tendsto.div_atTop tendsto_const_nhds hL, ?_⟩
        filter_upwards [hLpos, hsmall] with N hN1 hN2
        refine ⟨div_nonneg ha.1.le (by linarith), ?_⟩
        exact (div_le_div_of_nonneg_right ha.2 (by linarith)).trans hN2
      exact (hcI 0 h0).tendsto.comp hg
  have hfin := (hlim.const_mul Real.pi).congr' (by
    filter_upwards [hLpos] with N hN1
    exact (hid N (by linarith)).symm)
  have hκ : softKappa f * u = Real.pi * ∫ x in (0:ℝ)..u, landauCoefficient f 0 := by
    simp only [softKappa, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hκ]
  exact hfin


lemma qfun_eq_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : qfun t = t - t * Real.log t := by
  rcases h0.eq_or_lt with h | h
  · subst h
    simp [qfun]
  · have hl : Real.log t ≤ 0 := Real.log_nonpos h0 h1
    unfold qfun
    rw [abs_of_nonpos hl]
    ring

theorem tendsto_qfun_comp {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hg0 : ∀ᶠ N in atTop, 0 ≤ g N) : Tendsto (fun N => qfun (g N)) atTop (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ => x - x * Real.log x) :=
    continuous_id.sub Real.continuous_mul_log
  have hc : Tendsto (fun N => g N - g N * Real.log (g N)) atTop (𝓝 0) := by
    have h0 : (0:ℝ) - 0 * Real.log 0 = 0 := by simp
    have := (hcont.tendsto 0).comp hg
    rw [h0] at this
    exact this
  refine hc.congr' ?_
  filter_upwards [hg0, hg.eventually (Iic_mem_nhds one_pos)] with N h1 h2
  exact (qfun_eq_of_mem h1 h2).symm

lemma tendsto_sqrt_abs_add {x q : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 c))
    (hq : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun N => Real.sqrt (|x N| + q N)) atTop (𝓝 (Real.sqrt (|c| + 0))) :=
  (Real.continuous_sqrt.tendsto _).comp (((continuous_abs.tendsto c).comp hx).add hq)

lemma sqrt_term_le' {ℓ β q : ℝ} (hℓ : 1 ≤ ℓ) (hq : 0 ≤ q) :
    Real.sqrt (|ℓ * β| + q) / Real.sqrt ℓ ≤ Real.sqrt (|β| + q) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hsℓ : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ0
  have habs : |ℓ * β| = ℓ * |β| := by rw [abs_mul, abs_of_pos hℓ0]
  have hin : |ℓ * β| + q ≤ ℓ * (|β| + q) := by
    rw [habs]
    nlinarith [abs_nonneg β]
  have h1 : Real.sqrt (|ℓ * β| + q) ≤ Real.sqrt ℓ * Real.sqrt (|β| + q) := by
    rw [← Real.sqrt_mul hℓ0.le]
    exact Real.sqrt_le_sqrt hin
  rw [div_le_iff₀ hsℓ]
  linarith [h1, mul_comm (Real.sqrt ℓ) (Real.sqrt (|β| + q))]

/-- Ordered (2b): `∫ P_{u/ℓ} P_{u'/ℓ} → 4 κ u` for `0 ≤ u ≤ u'`. -/
theorem lim_covB_ord {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') :
    Tendsto (fun N : ℕ =>
        ∫ p : Phase × Phase, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            * D.ops.Pkernel N 0 (u' / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      atTop (𝓝 (4 * softKappa f * u)) := by
  obtain ⟨C, hC0, hC⟩ := lim_norm_bound h D
  have hσ : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hℓ := tendsto_softLogScale_atTop hσ
  have hu' : 0 ≤ u' := hu.trans huu
  have hlayu := lim_beta_layer hf hT0 hℓ hu
  have hlayu' := lim_beta_layer hf hT0 hℓ hu'
  have hs : Tendsto (fun N : ℕ => u / softLogScale σ N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hℓ
  have hr : Tendsto (fun N : ℕ => u' / softLogScale σ N) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hℓ
  have hℓ0 : ∀ᶠ N in atTop, 0 ≤ softLogScale σ N := hℓ.eventually_ge_atTop 0
  have hqs := tendsto_qfun_comp hs (by filter_upwards [hℓ0] with N hN; exact div_nonneg hu hN)
  have hqr := tendsto_qfun_comp hr (by filter_upwards [hℓ0] with N hN; exact div_nonneg hu' hN)
  have hSr := tendsto_sqrt_abs_add hlayu' hqr
  have hSs := tendsto_sqrt_abs_add hlayu hqs
  have hU : Tendsto (fun N : ℕ => C * (qfun (u / softLogScale σ N)
      + (u / softLogScale σ N) ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f (u' / softLogScale σ N)|
          + qfun (u' / softLogScale σ N))
      + (u' / softLogScale σ N) ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
          + qfun (u / softLogScale σ N))
      + (u / softLogScale σ N) ^ 2 * (u' / softLogScale σ N) ^ 2)) atTop (𝓝 0) := by
    have e1 := (hs.pow 2).mul hSr
    have e2 := (hr.pow 2).mul hSs
    have e3 := (hs.pow 2).mul (hr.pow 2)
    have := ((hqs.add e1).add e2).add e3
    have := this.const_mul C
    simpa using this
  have hdiff : Tendsto (fun N : ℕ =>
      ∫ p : Phase × Phase, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
          * D.ops.Pkernel N 0 (u' / softLogScale σ N) p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        - 4 * softLogScale σ N * softBeta f (u / softLogScale σ N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hU
    filter_upwards [hℓ.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2,
      hr.eventually (Iic_mem_nhds (limT_pos B hT0))] with N hN1 hN2 hN3
    have hℓ0 : 0 < softLogScale σ N := lt_of_lt_of_le one_pos hN1
    have hst : u / softLogScale σ N ≤ u' / softLogScale σ N :=
      div_le_div_of_nonneg_right huu hℓ0.le
    have hs0 : 0 ≤ u / softLogScale σ N := div_nonneg hu hℓ0.le
    have hR := (hC N hN2).2.2 (u / softLogScale σ N) (u' / softLogScale σ N) hs0 hst hN3
    rw [Real.norm_eq_abs]
    exact hR
  have hlam : Tendsto (fun N : ℕ => 4 * softLogScale σ N * softBeta f (u / softLogScale σ N))
      atTop (𝓝 (4 * (softKappa f * u))) :=
    Tendsto.congr (fun N => by ring) (hlayu.const_mul 4)
  have key := hdiff.add hlam
  rw [zero_add] at key
  have e : 4 * softKappa f * u = 4 * (softKappa f * u) := by ring
  rw [e]
  exact Tendsto.congr (fun N => sub_add_cancel _ _) key

/-- (2b): `∫ P_{u/ℓ} P_{u'/ℓ} → 4 κ min(u,u')`. -/
theorem lim_covB {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    Tendsto (fun N : ℕ =>
        ∫ p : Phase × Phase, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            * D.ops.Pkernel N 0 (u' / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      atTop (𝓝 (4 * softKappa f * min u u')) := by
  rcases le_total u u' with huu | huu
  · rw [min_eq_left huu]
    exact lim_covB_ord h D hu huu
  · rw [min_eq_right huu]
    have key := lim_covB_ord h D hu' huu
    refine key.congr (fun N => ?_)
    congr 1
    funext p
    ring


/-- (2c): `(∫ P_t P_{u/ℓ}) / √ℓ → 0` for `t ∈ [0, T]`, `u ≥ 0`. -/
theorem lim_covC {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ limT T0 B) (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ =>
        (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2
            * D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / Real.sqrt (softLogScale σ N))
      atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := lim_norm_bound h D
  have hσ : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hℓ := tendsto_softLogScale_atTop hσ
  have hsq : Tendsto (fun N : ℕ => Real.sqrt (softLogScale σ N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hℓ
  rcases ht0.eq_or_lt with h0 | hpos
  · subst h0
    have hmem : (0:ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
    have hz : ∀ᶠ N in atTop, (∫ p : Phase × Phase, D.ops.Pkernel N 0 0 p.1 p.2
            * D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) / Real.sqrt (softLogScale σ N) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp [ec_Pkernel_diagonal_zero D hN hmem]
    exact tendsto_const_nhds.congr' (hz.mono fun N hN => hN.symm)
  · have hr : Tendsto (fun N : ℕ => u / softLogScale σ N) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hℓ
    have hℓ0 : ∀ᶠ N in atTop, 0 ≤ softLogScale σ N := hℓ.eventually_ge_atTop 0
    have hr0 : ∀ᶠ N in atTop, 0 ≤ u / softLogScale σ N := by
      filter_upwards [hℓ0] with N hN
      exact div_nonneg hu hN
    have hqr := tendsto_qfun_comp hr hr0
    have hβr : Tendsto (fun N : ℕ => softBeta f (u / softLogScale σ N)) atTop (𝓝 0) := by
      have := (lim_beta_layer hf hT0 hℓ hu).div_atTop hℓ
      refine this.congr' ?_
      filter_upwards [hℓ.eventually_ge_atTop 1] with N hN
      have hne : softLogScale σ N ≠ 0 := by linarith
      field_simp
    have hSr := tendsto_sqrt_abs_add hβr hqr
    have hSr0 : Tendsto (fun N : ℕ => Real.sqrt (|softBeta f (u / softLogScale σ N)| + qfun (u / softLogScale σ N)))
        atTop (𝓝 0) := by
      simpa using hSr
    have hlay_abs : Tendsto (fun N : ℕ => |softLogScale σ N * softBeta f (u / softLogScale σ N)|)
        atTop (𝓝 |softKappa f * u|) :=
      (continuous_abs.tendsto _).comp (lim_beta_layer hf hT0 hℓ hu)
    have T1 : Tendsto (fun N : ℕ => qfun (u / softLogScale σ N) / Real.sqrt (softLogScale σ N))
        atTop (𝓝 0) := Tendsto.div_atTop hqr hsq
    have T2 : Tendsto (fun N : ℕ => (u / softLogScale σ N) ^ 2
        * Real.sqrt (|softBeta f t| + qfun t)) atTop (𝓝 0) := by
      simpa using (hr.pow 2).mul_const (Real.sqrt (|softBeta f t| + qfun t))
    have T3 : Tendsto (fun N : ℕ => t ^ 2
        * Real.sqrt (|softBeta f (u / softLogScale σ N)| + qfun (u / softLogScale σ N)))
        atTop (𝓝 0) := by
      simpa using hSr0.const_mul (t ^ 2)
    have T4 : Tendsto (fun N : ℕ => (u / softLogScale σ N) ^ 2 * t ^ 2 / Real.sqrt (softLogScale σ N))
        atTop (𝓝 0) := by
      refine Tendsto.div_atTop (a := 0) ?_ hsq
      simpa using (hr.pow 2).mul_const (t ^ 2)
    have T5 : Tendsto (fun N : ℕ =>
        |softLogScale σ N * softBeta f (u / softLogScale σ N)| / Real.sqrt (softLogScale σ N))
        atTop (𝓝 0) := Tendsto.div_atTop hlay_abs hsq
    have hU : Tendsto (fun N : ℕ =>
        C * (qfun (u / softLogScale σ N) / Real.sqrt (softLogScale σ N))
        + C * ((u / softLogScale σ N) ^ 2 * Real.sqrt (|softBeta f t| + qfun t))
        + C * (t ^ 2 * Real.sqrt (|softBeta f (u / softLogScale σ N)| + qfun (u / softLogScale σ N)))
        + C * ((u / softLogScale σ N) ^ 2 * t ^ 2 / Real.sqrt (softLogScale σ N))
        + 4 * (|softLogScale σ N * softBeta f (u / softLogScale σ N)| / Real.sqrt (softLogScale σ N)))
        atTop (𝓝 0) := by
      have := ((((T1.const_mul C).add (T2.const_mul C)).add (T3.const_mul C)).add
        (T4.const_mul C)).add (T5.const_mul 4)
      simpa using this
    refine squeeze_zero_norm' ?_ hU
    filter_upwards [hℓ.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2,
      hr.eventually (Iic_mem_nhds hpos)] with N hN1 hN2 hN3
    have hℓpos : 0 < softLogScale σ N := lt_of_lt_of_le one_pos hN1
    have hs : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.mpr hℓpos
    have hr0N : 0 ≤ u / softLogScale σ N := div_nonneg hu hℓpos.le
    have hR := (hC N hN2).2.2 (u / softLogScale σ N) t hr0N hN3 ht
    have hcomm : (∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2
            * D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        = ∫ p : Phase × Phase, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            * D.ops.Pkernel N 0 t p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
      congr 1
      funext p
      ring
    have hYa : |4 * softLogScale σ N * softBeta f (u / softLogScale σ N)|
        = 4 * |softLogScale σ N * softBeta f (u / softLogScale σ N)| := by
      rw [show (4:ℝ) * softLogScale σ N * softBeta f (u / softLogScale σ N)
          = 4 * (softLogScale σ N * softBeta f (u / softLogScale σ N)) by ring, abs_mul]
      norm_num
    have hsplit := abs_add_le
      ((∫ p : Phase × Phase, D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            * D.ops.Pkernel N 0 t p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        - 4 * softLogScale σ N * softBeta f (u / softLogScale σ N))
      (4 * softLogScale σ N * softBeta f (u / softLogScale σ N))
    rw [sub_add_cancel] at hsplit
    have h1 : |∫ p : Phase × Phase, D.ops.Pkernel N 0 t p.1 p.2
            * D.ops.Pkernel N 0 (u / softLogScale σ N) p.1 p.2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))|
        ≤ C * (qfun (u / softLogScale σ N) + (u / softLogScale σ N) ^ 2
            * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
            + t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
                + qfun (u / softLogScale σ N))
            + (u / softLogScale σ N) ^ 2 * t ^ 2)
          + 4 * |softLogScale σ N * softBeta f (u / softLogScale σ N)| := by
      rw [hcomm]
      linarith [hsplit, hR, hYa]
    have h2 := div_le_div_of_nonneg_right h1 hs.le
    have ha1 : (u / softLogScale σ N) ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
        / Real.sqrt (softLogScale σ N))
        ≤ (u / softLogScale σ N) ^ 2 * Real.sqrt (|softBeta f t| + qfun t) :=
      mul_le_mul_of_nonneg_left (sqrt_term_le' hN1 (qfun_nonneg ht0)) (sq_nonneg _)
    have ha2 : t ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
        + qfun (u / softLogScale σ N)) / Real.sqrt (softLogScale σ N))
        ≤ t ^ 2 * Real.sqrt (|softBeta f (u / softLogScale σ N)| + qfun (u / softLogScale σ N)) :=
      mul_le_mul_of_nonneg_left (sqrt_term_le' hN1 (qfun_nonneg hr0N)) (sq_nonneg _)
    have hexp : (C * (qfun (u / softLogScale σ N) + (u / softLogScale σ N) ^ 2
            * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
            + t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
                + qfun (u / softLogScale σ N))
            + (u / softLogScale σ N) ^ 2 * t ^ 2)
          + 4 * |softLogScale σ N * softBeta f (u / softLogScale σ N)|) / Real.sqrt (softLogScale σ N)
        = C * (qfun (u / softLogScale σ N) / Real.sqrt (softLogScale σ N))
          + C * ((u / softLogScale σ N) ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
            / Real.sqrt (softLogScale σ N)))
          + C * (t ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
            + qfun (u / softLogScale σ N)) / Real.sqrt (softLogScale σ N)))
          + C * ((u / softLogScale σ N) ^ 2 * t ^ 2 / Real.sqrt (softLogScale σ N))
          + 4 * (|softLogScale σ N * softBeta f (u / softLogScale σ N)| / Real.sqrt (softLogScale σ N)) := by
      ring
    have hc1 := mul_le_mul_of_nonneg_left ha1 hC0
    have hc2 := mul_le_mul_of_nonneg_left ha2 hC0
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs]
    have hfin : C * (qfun (u / softLogScale σ N) / Real.sqrt (softLogScale σ N))
        + C * ((u / softLogScale σ N) ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
            / Real.sqrt (softLogScale σ N)))
        + C * (t ^ 2 * (Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
            + qfun (u / softLogScale σ N)) / Real.sqrt (softLogScale σ N)))
        + C * ((u / softLogScale σ N) ^ 2 * t ^ 2 / Real.sqrt (softLogScale σ N))
        + 4 * (|softLogScale σ N * softBeta f (u / softLogScale σ N)| / Real.sqrt (softLogScale σ N))
        = (C * (qfun (u / softLogScale σ N) + (u / softLogScale σ N) ^ 2
            * Real.sqrt (|softLogScale σ N * softBeta f t| + qfun t)
            + t ^ 2 * Real.sqrt (|softLogScale σ N * softBeta f (u / softLogScale σ N)|
                + qfun (u / softLogScale σ N))
            + (u / softLogScale σ N) ^ 2 * t ^ 2)
          + 4 * |softLogScale σ N * softBeta f (u / softLogScale σ N)|) / Real.sqrt (softLogScale σ N) := by
      rw [hexp]
    linarith [h2, hfin, hc1, hc2]

end RieszChaos.LimCovB
