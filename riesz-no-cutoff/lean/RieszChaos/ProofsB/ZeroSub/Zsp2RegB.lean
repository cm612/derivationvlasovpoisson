module

public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.ProofsB.ZeroSub.Zsp4Force

/-! # zsp_2, (R2) and (R3): norm continuity of the generator and integrability -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- Norm continuity of an integral-operator family whose kernels have the majorant `G x`
with `G ∈ L²`. -/
theorem zsp2r_norm_continuousOn {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {G : Phase → ℝ} (hGm : Measurable G)
    (hG2 : ∫⁻ x, ENNReal.ofReal ((2 * G x) ^ 2) ∂μ ≠ ⊤)
    (hrep : ∀ t ∈ S, RepresentsIntegralOperator (K t) (T t))
    (hmeas : ∀ t ∈ S, Measurable (Function.uncurry (K t)))
    (hbound : ∀ t ∈ S, ∀ x y, |K t x y| ≤ G x)
    (hcont : ∀ x y, ContinuousOn (fun t => K t x y) S) :
    ContinuousOn T S := by
  intro t0 ht0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set F : ℝ → Phase × Phase → ℝ≥0∞ :=
    fun t p => ENNReal.ofReal (‖K t p.1 p.2 - K t0 p.1 p.2‖ ^ 2) with hF
  have hFm : ∀ t ∈ S, Measurable (F t) := by
    intro t ht
    have hd : Measurable (fun p : Phase × Phase => K t p.1 p.2 - K t0 p.1 p.2) :=
      (hmeas t ht).sub (hmeas t0 ht0)
    exact ENNReal.measurable_ofReal.comp (hd.norm.pow_const 2)
  have hFb : ∀ t ∈ S, ∀ p : Phase × Phase, F t p ≤ ENNReal.ofReal ((2 * G p.1) ^ 2) := by
    intro t ht p
    have h1 : ‖K t p.1 p.2 - K t0 p.1 p.2‖ ≤ 2 * G p.1 := by
      have h2 := norm_sub_le (K t p.1 p.2) (K t0 p.1 p.2)
      have h3 : ‖K t p.1 p.2‖ ≤ G p.1 := by
        rw [Real.norm_eq_abs]; exact hbound t ht p.1 p.2
      have h4 : ‖K t0 p.1 p.2‖ ≤ G p.1 := by
        rw [Real.norm_eq_abs]; exact hbound t0 ht0 p.1 p.2
      linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hlim : ∀ p, Tendsto (fun t => F t p) (𝓝[S] t0) (𝓝 0) := by
    intro p
    have hc : ContinuousWithinAt (fun t => K t p.1 p.2 - K t0 p.1 p.2) S t0 := by
      have := (hcont p.1 p.2).sub (continuousOn_const (c := K t0 p.1 p.2))
      exact this t0 ht0
    have hg : Tendsto (fun t => K t p.1 p.2 - K t0 p.1 p.2) (𝓝[S] t0) (𝓝 0) := by
      simpa using hc.tendsto
    have hr : Tendsto (fun t => ‖K t p.1 p.2 - K t0 p.1 p.2‖ ^ 2) (𝓝[S] t0) (𝓝 0) := by
      have h := (((continuous_norm (E := ℝ)).pow 2).tendsto 0).comp hg
      simpa [Function.comp_def] using h
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hr
    simpa [F, Function.comp_def] using h
  have hbfin : ∫⁻ p : Phase × Phase, ENNReal.ofReal ((2 * G p.1) ^ 2) ∂(μ.prod μ) ≠ ⊤ := by
    have hm : Measurable (fun p : Phase × Phase => ENNReal.ofReal ((2 * G p.1) ^ 2)) :=
      (((hGm.comp measurable_fst).const_mul 2).pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable]
    simpa using hG2
  have hint : Tendsto (fun t => ∫⁻ p, F t p ∂(μ.prod μ)) (𝓝[S] t0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.prod μ)
      (l := 𝓝[S] t0) (F := F) (f := fun _ => (0 : ℝ≥0∞))
      (fun p => ENNReal.ofReal ((2 * G p.1) ^ 2))
      (eventually_nhdsWithin_of_forall fun t ht => hFm t ht)
      (eventually_nhdsWithin_of_forall fun t ht => Filter.Eventually.of_forall fun p => hFb t ht p)
      hbfin
      (Filter.Eventually.of_forall fun p => hlim p)
    simpa using h
  have hrow : ∀ t ∈ S, ∀ (g : Lp ℝ 2 μ) (x : Phase),
      Integrable (fun y => K t x y * (g : Phase → ℝ) y) μ := by
    intro t ht g x
    have hg : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
    refine hg.bdd_mul (c := G x) ?_ ?_
    · exact ((hmeas t ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hbound t ht x y
  have hsq : ∀ t ∈ S, ‖T t - T t0‖ ≤ Real.sqrt (∫⁻ p, F t p ∂(μ.prod μ)).toReal := by
    intro t ht
    have hrepd := pr_represent_sub (hrep t ht) (hrep t0 ht0)
      (fun g => Filter.Eventually.of_forall fun x => hrow t ht g x)
      (fun g => Filter.Eventually.of_forall fun x => hrow t0 ht0 g x)
    have hKm : Measurable (Function.uncurry (fun x y => K t x y - K t0 x y)) :=
      (hmeas t ht).sub (hmeas t0 ht0)
    have hLprod : (∫⁻ p, F t p ∂(μ.prod μ)) =
        ∫⁻ x, (∫⁻ y, ‖(fun x y => K t x y - K t0 x y) x y‖ₑ ^ 2 ∂μ) ∂μ := by
      rw [lintegral_prod _ (hFm t ht).aemeasurable]
      refine lintegral_congr fun x => lintegral_congr fun y => ?_
      show ENNReal.ofReal (‖K t x y - K t0 x y‖ ^ 2) = ‖K t x y - K t0 x y‖ₑ ^ 2
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hfin : ∫⁻ p, F t p ∂(μ.prod μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hbfin (lintegral_mono fun p => hFb t ht p)
    exact pr_hs_op_le (μ := μ) (K := fun x y => K t x y - K t0 x y) hKm hrepd hfin hLprod
  have hsqrt : Tendsto (fun t => Real.sqrt (∫⁻ p, F t p ∂(μ.prod μ)).toReal) (𝓝[S] t0)
      (𝓝 0) := by
    have h1 : Tendsto (fun t => (∫⁻ p, F t p ∂(μ.prod μ)).toReal) (𝓝[S] t0) (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hint
      simpa [Function.comp_def] using this
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht => hsq t ht) hsqrt

/-- **(R3)**, generic form: integrability of `Q · k` over `μ0 ⊗ μ0`, where `Q` has the weights
of `ZsbRegular` and `k` is dominated by the score weight times the Riesz kernel. -/
theorem zsp2r_R3 {α : ℝ} (hα : IsRieszExponent α) {μ0 μs : Measure Phase}
    [SFinite μ0] {F0 Fs : Phase → ℝ} {X : Phase → Phase}
    (hF0 : Measurable F0) (hFs : Measurable Fs) (hF0p : ∀ z, 0 < F0 z) (hFsp : ∀ z, 0 < Fs z)
    (hX : MeasurePreserving X μ0 μs) (hdens : ∀ w, Fs (X w) = F0 w)
    {a l : ℝ} {c : ℝ≥0∞} (hc : c < ⊤)
    (houter : ∫⁻ z, ENNReal.ofReal (F0 z ^ (-(a + l))) ∂μ0 ≤ c)
    (hmass : ∫⁻ w, ENNReal.ofReal (Fs w ^ (-a)) ∂μs ≤ c)
    (hrow : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      (∫⁻ w, ENNReal.ofReal (Fs w ^ (-a)) * g (x - w.1) ∂μs) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y))
    {Q k : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q))
    (hkm : Measurable (Function.uncurry k))
    {CQ Ck M : ℝ} (hCQ : 0 ≤ CQ) (hCk : 0 ≤ Ck) (hM : 0 ≤ M)
    (hQ : ∀ z w, |Q z w| ≤ CQ * F0 z ^ (-a) * F0 w ^ (-a))
    (hk : ∀ z w, |k z w| ≤ Ck * F0 z ^ (-l) * (‖rieszKernel α ((X z).1 - (X w).1)‖ + M)) :
    Integrable (fun p : Phase × Phase => Q p.1 p.2 * k p.1 p.2) (μ0.prod μ0) := by
  obtain ⟨Cr, hCr, hr⟩ := zsp4_riesz_row hα
  set g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal ‖rieszKernel α u‖ with hg
  have hgm : Measurable g := (pr_rieszKernel_measurable α).norm.ennreal_ofReal
  set B : ℝ≥0∞ := c * Cr + ENNReal.ofReal M * c with hB
  have hBt : B < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top hc hCr, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc⟩
  have hmeas : Measurable (fun p : Phase × Phase => Q p.1 p.2 * k p.1 p.2) := hQm.mul hkm
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas.enorm.aemeasurable]
  have hinner : ∀ z, ∫⁻ w, ‖Q z w * k z w‖ₑ ∂μ0 ≤
      ENNReal.ofReal (CQ * Ck) * ENNReal.ofReal (F0 z ^ (-(a + l))) * B := by
    intro z
    set x : Pos := (X z).1 with hx
    set h : Phase → ℝ≥0∞ := fun w => ENNReal.ofReal (Fs w ^ (-a)) * (g (x - w.1) + ENNReal.ofReal M)
      with hh
    have hgx : Measurable (fun w : Phase => g (x - w.1)) :=
      hgm.comp (measurable_const.sub measurable_fst)
    have hw : Measurable (fun w : Phase => ENNReal.ofReal (Fs w ^ (-a))) :=
      (hFs.pow_const _).ennreal_ofReal
    have hhm : Measurable h := hw.mul (hgx.add measurable_const)
    have hpt : ∀ w, ‖Q z w * k z w‖ₑ ≤
        (ENNReal.ofReal (CQ * Ck) * ENNReal.ofReal (F0 z ^ (-(a + l)))) * h (X w) := by
      intro w
      have hz0 := hF0p z
      have hw0 := hF0p w
      have e : h (X w) = ENNReal.ofReal (F0 w ^ (-a) * (‖rieszKernel α (x - (X w).1)‖ + M)) := by
        simp only [hh, hg, hdens]
        rw [← ENNReal.ofReal_add (norm_nonneg _) hM,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hw0.le _)]
      rw [e, ← ENNReal.ofReal_mul (mul_nonneg hCQ hCk),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCQ hCk) (Real.rpow_nonneg hz0.le _)),
        ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul (hQ z w) (hk z w) (abs_nonneg _)
        ((abs_nonneg _).trans (hQ z w))).trans_eq ?_
      rw [show -(a + l) = -a + -l by ring, Real.rpow_add hz0]
      ring
    have hint : ∫⁻ w, h (X w) ∂μ0 ≤ B := by
      rw [hX.lintegral_comp hhm]
      have e : ∫⁻ w, h w ∂μs = (∫⁻ w, ENNReal.ofReal (Fs w ^ (-a)) * g (x - w.1) ∂μs)
          + ENNReal.ofReal M * ∫⁻ w, ENNReal.ofReal (Fs w ^ (-a)) ∂μs := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left (hw.fun_mul hgx)]
        refine lintegral_congr fun w => ?_
        simp only [hh]
        ring
      rw [e, hB]
      refine add_le_add ((hrow g hgm x).trans (mul_le_mul_right ?_ c))
        (mul_le_mul_right hmass _)
      exact hr x
    calc ∫⁻ w, ‖Q z w * k z w‖ₑ ∂μ0
        ≤ ∫⁻ w, (ENNReal.ofReal (CQ * Ck) * ENNReal.ofReal (F0 z ^ (-(a + l)))) * h (X w) ∂μ0 :=
          lintegral_mono hpt
      _ = (ENNReal.ofReal (CQ * Ck) * ENNReal.ofReal (F0 z ^ (-(a + l)))) * ∫⁻ w, h (X w) ∂μ0 :=
          lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right hint _
  refine lt_of_le_of_lt (lintegral_mono hinner) ?_
  have hm : Measurable (fun z => ENNReal.ofReal (F0 z ^ (-(a + l)))) :=
    (hF0.pow_const _).ennreal_ofReal
  rw [lintegral_mul_const' _ _ hBt.ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt houter hc)) hBt

end RieszChaos.ProofsB
