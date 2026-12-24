module

public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Estimates.BackwardDefs

/-!
# Regularised backward lemma, part 2: the operator backward equation

Proves `lemma_backward_operator_proof`, the proof of the frozen `lemma_backward_operator`
(TeX 507–510): `∂_s P_{s,t}^R = -b_s^R + (T_s^R)^* P + P T_s^R`.

Route: the regularised generator is norm-continuous on `[0,T+1]` (`RegBackward1`), so the
propagator is the Dyson sum `pr_U` (uniqueness, `IsLinearisedPropagator.unique`); its
first-variable derivative comes from `pr_W_hasDerivAt`, and the base-point derivative of
`U_{s,r}` at `r = s` follows from the inverse identity `U_{r,s} U_{s,r} = 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- Derivative of the inverse of a differentiable family in a normed real algebra, at a point
where its inverse is known: if `G` has derivative `g` at `s` within `I`, `H r * G r = 1` on `I`,
`G s * H s = 1`, and `H` is bounded on `I`, then `H` has derivative `-H s g H s` at `s`. -/
theorem rb_inv_hasDerivWithinAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {I : Set ℝ} {s : ℝ} {G H : ℝ → 𝔸} {g : 𝔸} {C : ℝ}
    (hG : HasDerivWithinAt G g I s)
    (hGH : G s * H s = 1)
    (hHG : ∀ r ∈ I, H r * G r = 1)
    (hHb : ∀ r ∈ I, ‖H r‖ ≤ C) :
    HasDerivWithinAt H (-(H s * g * H s)) I s := by
  set D : ℝ → 𝔸 := fun r => G r - G s - (r - s) • g with hD
  -- the difference quotient of `G` tends to `g`, normalised by `(r - s)⁻¹`
  have hsl : Tendsto (fun r => (r - s)⁻¹ • D r) (𝓝[I \ {s}] s) (𝓝 0) := by
    have h : Tendsto (fun r => slope G s r - g) (𝓝[I \ {s}] s) (𝓝 0) := by
      simpa using (hasDerivWithinAt_iff_tendsto_slope.1 hG).sub_const g
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hne : r - s ≠ 0 := sub_ne_zero.2 (by simpa using hr.2)
    simp only [hD, slope_def_module, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  -- the algebraic identities `H r - H s = H r (G s - G r) H s` and its expanded form
  have hkey2 : ∀ r ∈ I, H r - H s = H r * (G s - G r) * H s := by
    intro r hr
    have e1 : H r * G r * H s = H s := by rw [hHG r hr, one_mul]
    have e2 : H r * G s * H s = H r := by rw [mul_assoc, hGH, mul_one]
    simp only [mul_sub, sub_mul, e1, e2]
  have hkey : ∀ r ∈ I, H r - H s = -(H r * D r * H s) - (r - s) • (H r * g * H s) := by
    intro r hr
    have e1 : H r * G r * H s = H s := by rw [hHG r hr, one_mul]
    have e2 : H r * G s * H s = H r := by rw [mul_assoc, hGH, mul_one]
    simp only [hD, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2]
    abel
  -- `H r → H s` within `I`
  have hGt : Tendsto G (𝓝[I \ {s}] s) (𝓝 (G s)) :=
    (hG.continuousWithinAt).mono_left (nhdsWithin_mono s diff_subset)
  have hGc : Tendsto (fun r => G s - G r) (𝓝[I \ {s}] s) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := G s)).sub hGt
  have hHlim : Tendsto (fun r => ‖H r - H s‖) (𝓝[I \ {s}] s) (𝓝 0) := by
    have hbd0 : Tendsto (fun r => C * ‖G s - G r‖ * ‖H s‖) (𝓝[I \ {s}] s) (𝓝 0) := by
      simpa using (hGc.norm.const_mul C).mul_const ‖H s‖
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun r _ => norm_nonneg _) ?_ hbd0
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrI : r ∈ I := hr.1
    rw [hkey2 r hrI]
    have hb := hHb r hrI
    calc ‖H r * (G s - G r) * H s‖ ≤ ‖H r * (G s - G r)‖ * ‖H s‖ := norm_mul_le _ _
      _ ≤ (‖H r‖ * ‖G s - G r‖) * ‖H s‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (C * ‖G s - G r‖) * ‖H s‖ := by gcongr
      _ = C * ‖G s - G r‖ * ‖H s‖ := rfl
  -- the slope of `H` in terms of the two small quantities
  have hslope : ∀ r ∈ I \ {s}, slope H s r - (-(H s * g * H s)) =
      -(H r * ((r - s)⁻¹ • D r) * H s) - (H r - H s) * g * H s := by
    intro r hr
    have hne : r - s ≠ 0 := sub_ne_zero.2 (by simpa using hr.2)
    have h1 : (r - s)⁻¹ • (H r - H s) =
        -((r - s)⁻¹ • (H r * D r * H s)) - H r * g * H s := by
      rw [hkey r hr.1, smul_sub, smul_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have h2 : H r * ((r - s)⁻¹ • D r) * H s = (r - s)⁻¹ • (H r * D r * H s) := by
      rw [mul_smul_comm, smul_mul_assoc]
    have h3 : (H r - H s) * g * H s = H r * g * H s - H s * g * H s := by
      rw [sub_mul, sub_mul]
    rw [slope_def_module, h1, h2, h3]
    abel
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsl' : Tendsto (fun r => ‖(r - s)⁻¹ • D r‖) (𝓝[I \ {s}] s) (𝓝 0) := by
    simpa using hsl.norm
  have hbd : Tendsto (fun r => C * ‖(r - s)⁻¹ • D r‖ * ‖H s‖ + ‖H r - H s‖ * ‖g‖ * ‖H s‖)
      (𝓝[I \ {s}] s) (𝓝 0) := by
    simpa using ((hsl'.const_mul C).mul_const ‖H s‖).add ((hHlim.mul_const ‖g‖).mul_const ‖H s‖)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun r _ => norm_nonneg _) ?_ hbd
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hslope r hr]
  have hb := hHb r hr.1
  calc ‖-(H r * ((r - s)⁻¹ • D r) * H s) - (H r - H s) * g * H s‖
      ≤ ‖H r * ((r - s)⁻¹ • D r) * H s‖ + ‖(H r - H s) * g * H s‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ C * ‖(r - s)⁻¹ • D r‖ * ‖H s‖ + ‖H r - H s‖ * ‖g‖ * ‖H s‖ := by
        gcongr
        · calc ‖H r * ((r - s)⁻¹ • D r) * H s‖
              ≤ ‖H r * ((r - s)⁻¹ • D r)‖ * ‖H s‖ := norm_mul_le _ _
            _ ≤ (‖H r‖ * ‖(r - s)⁻¹ • D r‖) * ‖H s‖ := by
                gcongr; exact norm_mul_le _ _
            _ ≤ (C * ‖(r - s)⁻¹ • D r‖) * ‖H s‖ := by gcongr
        · calc ‖(H r - H s) * g * H s‖ ≤ ‖(H r - H s) * g‖ * ‖H s‖ := norm_mul_le _ _
            _ ≤ (‖H r - H s‖ * ‖g‖) * ‖H s‖ := by gcongr; exact norm_mul_le _ _

/-- The adjoint of a differentiable operator-valued family is differentiable, with derivative
the adjoint of the derivative. -/
theorem rb_adjoint_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {I : Set ℝ} {s : ℝ} {H : ℝ → (E →L[ℝ] E)} {H' : E →L[ℝ] E}
    (h : HasDerivWithinAt H H' I s) :
    HasDerivWithinAt (fun r => ContinuousLinearMap.adjoint (H r))
      (ContinuousLinearMap.adjoint H') I s := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have hc := (ContinuousLinearMap.adjoint.continuous.tendsto H').comp h
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub]

/-- The Dyson propagator `pr_U` of a norm-continuous generator is a linearised propagator on
`[a,b]` (the construction of `exists_isLinearisedPropagator_proof`, with the generator
restricted to `[a,b]` through `projIcc`). -/
theorem rb_isLinearisedPropagator_pr {μ : Measure Phase} {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hrep : ∀ t ∈ Set.Icc a b, RepresentsIntegralOperator (K t) (T t))
    (hcont : ContinuousOn T (Set.Icc a b)) :
    IsLinearisedPropagator (Set.Icc a b) K T
      (fun t s => pr_U (fun r => T (Set.projIcc a b hab r)) t s) := by
  set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r => T (Set.projIcc a b hab r) with hTt
  have hTc : Continuous Tt :=
    hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc a b hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc a b hab r).2
  have hTeq : ∀ r ∈ Set.Icc a b, Tt r = T r := fun r hr => by
    simp [hTt, Set.projIcc_of_mem hab hr]
  have hUc : ∀ s, Continuous fun r => pr_U Tt r s := fun s =>
    continuous_iff_continuousAt.2 fun x => (pr_W_hasDerivAt hTc hTb s x).continuousAt
  refine ⟨fun s _ => pr_U_self Tt s, fun t _ s _ r _ => ?_,
    fun s hs t ht f => ?_, fun s hs t ht f => ?_, fun t ht => hrep t ht⟩
  · exact pr_U_comp hTc hTb t s r
  · show pr_U Tt t s f = f - ∫ r in s..t, T r (pr_U Tt r s f)
    have hint : IntervalIntegrable (fun r => Tt r * pr_U Tt r s) volume s t :=
      (hTc.mul (hUc s)).intervalIntegrable s t
    have hL : (∫ r in s..t, Tt r * pr_U Tt r s) f = ∫ r in s..t, (Tt r * pr_U Tt r s) f :=
      ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f).intervalIntegral_comp_comm hint).symm
    have h1 : pr_U Tt t s f = (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f := by
      rw [← pr_U_integral_eq hTc hTb s t]
    have h2 : (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f =
        f - (∫ r in s..t, Tt r * pr_U Tt r s) f := rfl
    rw [h1, h2, hL]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
    rw [hTeq r (Set.uIcc_subset_Icc hs ht hr)]
  · show IntervalIntegrable (fun r => T r (pr_U Tt r s f)) volume s t
    have hc : Continuous fun r => Tt r (pr_U Tt r s f) :=
      hTc.clm_apply ((hUc s).clm_apply continuous_const)
    refine (hc.intervalIntegrable s t).congr_ae ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => ?_)
    show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
    rw [hTeq r (Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr))]

/-- A uniform norm bound for the Dyson propagator of a norm-bounded generator, on pairs of
times at distance at most `L`. -/
theorem rb_pr_U_norm_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (hM0 : 0 ≤ M)
    {L : ℝ} :
    ∃ K0 : ℝ, ∀ s t : ℝ, |t - s| ≤ L → ‖pr_U T t s‖ ≤ K0 := by
  by_cases hL0 : 0 ≤ L
  · refine ⟨∑' n : ℕ, ‖(1 : 𝔸)‖ * ((M * L) ^ n / n.factorial), fun s t hst => ?_⟩
    have hsum : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * ((M * L) ^ n / n.factorial) :=
      (Real.summable_pow_div_factorial (M * L)).mul_left _
    unfold pr_U
    refine tsum_of_norm_bounded hsum.hasSum (fun n => ?_)
    calc ‖pr_dyson T s n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t - s|) ^ n / n.factorial :=
          pr_dyson_norm_le hT hM s n t
      _ ≤ ‖(1 : 𝔸)‖ * ((M * L) ^ n / n.factorial) := by
          rw [mul_div_assoc]
          gcongr
  · refine ⟨0, fun s t hst => ?_⟩
    exact (hL0 ((abs_nonneg (t - s)).trans hst)).elim

/-- **Operator backward equation (proof of `lemma_backward_operator`, TeX 507–510).**
The regularised propagator is the Dyson sum of the norm-continuous generator, its base-point
derivative at `r = s` is `T_s^R`, and the algebra of `P_{s,t}^R = 1 - (U_{t,s})^* U_{t,s}`
gives the stated formula. -/
theorem lemma_backward_operator_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      backwardOperatorDerivative D s t =
        -b_s D.TR s + (D.TR s)† ∘L P_R D.UR s t + P_R D.UR s t ∘L D.TR s := by
  intro s hs t ht
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  have hT0 : (0 : ℝ) < T := hbase.hT
  have hab : (0 : ℝ) ≤ T + 1 := by linarith
  have hJ : (0 : ℝ) < T + 1 := by linarith
  have hTc : ContinuousOn D.TR (profileTimeInterval T) :=
    rb_regTR_continuousOn hα hbase hχ hR D.base.frame D.regularisedPropagator.represents
  -- the propagator is the Dyson sum of the (clamped) generator
  have hTc' : ContinuousOn D.TR (Set.Icc 0 (T + 1)) := hTc
  have hV := rb_isLinearisedPropagator_pr (K := regularisedPulledBackKernel α χ R f D.base.Φ)
    (T := D.TR) hab D.regularisedPropagator.represents hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1)
    (K := regularisedPulledBackKernel α χ R f D.base.Φ) (T := D.TR)
    D.regularisedPropagator hV hTc'
  set Tt : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => D.TR (Set.projIcc 0 (T + 1) hab r) with hTt
  have hid' : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      D.UR r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 (T + 1) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := T + 1) hTcont hTb hC0
  have hUb : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.UR r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- the Dyson sum at the base point and its first-variable derivative
  have hTs : Tt s = D.TR s := by
    show D.TR ((Set.projIcc 0 (T + 1) hab s : Set.Icc (0 : ℝ) (T + 1)) : ℝ) = D.TR s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => D.UR r s) (-(D.TR s)) (profileTimeInterval T) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : D.UR s s = 1 := D.regularisedPropagator.identity s hs
  have hHd : HasDerivWithinAt (fun r => D.UR s r) (D.TR s) (profileTimeInterval T) s := by
    have hGH : (fun r => D.UR r s) s * (fun r => D.UR s r) s = 1 := by
      show D.UR s s * D.UR s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ profileTimeInterval T, (fun r => D.UR s r) r * (fun r => D.UR r s) r = 1 := by
      intro r hr
      have hc := D.regularisedPropagator.composition s hs r hr s hs
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ profileTimeInterval T, ‖(fun r => D.UR s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  -- the algebra: `P_{r,t}^R = 1 - (U_{s,r})^* Q U_{s,r}` on the interval
  set Q : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    (D.UR t s)† * D.UR t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => (D.UR s r)† * Q * D.UR s r)
      ((D.TR s)† * Q + Q * D.TR s) (profileTimeInterval T) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (profileTimeInterval T) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ profileTimeInterval T,
      P_R D.UR r t = 1 - (D.UR s r)† * Q * D.UR s r := by
    intro r hr
    have hc := D.regularisedPropagator.composition t ht s hs r hr
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R D.UR r t) (-((D.TR s)† * Q + Q * D.TR s))
      (profileTimeInterval T) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc hJ).uniqueDiffWithinAt hs
  have hPs : P_R D.UR s t = 1 - Q := rfl
  unfold backwardOperatorDerivative
  rw [(hPd.hasFDerivWithinAt).fderivWithin hu]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hPs]
  unfold b_s
  change -((D.TR s)† * Q + Q * D.TR s) =
    -(D.TR s + (D.TR s)†) + (D.TR s)† * (1 - Q) + (1 - Q) * D.TR s
  noncomm_ring

end RieszChaos.Proofs
