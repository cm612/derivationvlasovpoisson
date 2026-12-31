module

public import RieszChaos.ProofsB.ZeroSub.ZsbLayers
public import RieszChaos.ProofsB.Zero.ZerTVMain

/-! # zsp_2_back, part 1: the backward kernel vanishes at equal times

`P_{t,t} = 0` pointwise (first clause of `ZspBack`). The kernel is continuous and represents the
zero operator; a sign argument on open sets where the density is positive gives vanishing on
`{F N 0 > 0}`, and the weight bound of `ZsbRegular` gives vanishing where the density is zero. -/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- Sign argument: a continuous kernel whose integrals over measurable sets vanish almost everywhere
in the first variable vanishes at points of `W` where `μ` charges nonempty open subsets of `W`. -/
lemma zsp2_sign_zero {μ : Measure Phase} [IsFiniteMeasure μ] {W : Set Phase} (hW : IsOpen W)
    (hpos : ∀ U : Set Phase, IsOpen U → U ⊆ W → U.Nonempty → μ U ≠ 0)
    {K : Phase → Phase → ℝ} (hK : Continuous fun p : Phase × Phase => K p.1 p.2)
    (hrep : ∀ V : Set Phase, MeasurableSet V → ∀ᵐ x ∂μ, ∫ y in V, K x y ∂μ = 0)
    {x0 y0 : Phase} (hx0 : x0 ∈ W) (hy0 : y0 ∈ W) : K x0 y0 = 0 := by
  have key : ∀ L : Phase → Phase → ℝ, Continuous (fun p : Phase × Phase => L p.1 p.2) →
      (∀ V : Set Phase, MeasurableSet V → ∀ᵐ x ∂μ, ∫ y in V, L x y ∂μ = 0) →
      ∀ a b : Phase, a ∈ W → b ∈ W → 0 < L a b → False := by
    intro L hL hLrep a b ha hb h
    have hev : ∀ᶠ p in 𝓝 (a, b), 0 < L p.1 p.2 :=
      (hL.tendsto (a, b)).eventually (lt_mem_nhds h)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨δ1, hδ1, hW1⟩ := Metric.isOpen_iff.1 hW a ha
    obtain ⟨δ2, hδ2, hW2⟩ := Metric.isOpen_iff.1 hW b hb
    set δ : ℝ := min (ε / 2) (min δ1 δ2) with hδdef
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min hδ1 hδ2)
    have hδε : δ ≤ ε / 2 := min_le_left _ _
    have hδ1' : δ ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2' : δ ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
    set U : Set Phase := ball a δ with hUdef
    set V : Set Phase := ball b δ with hVdef
    have hUW : U ⊆ W := (Metric.ball_subset_ball hδ1').trans hW1
    have hVW : V ⊆ W := (Metric.ball_subset_ball hδ2').trans hW2
    have hxy : ∀ x ∈ U, ∀ y ∈ V, 0 < L x y := by
      intro x hx y hy
      have h1 : dist x a < δ := mem_ball.1 hx
      have h2 : dist y b < δ := mem_ball.1 hy
      have hd : dist (x, y) (a, b) < ε := by
        rw [Prod.dist_eq]
        exact max_lt (by linarith) (by linarith)
      exact hball hd
    have hVm : MeasurableSet V := measurableSet_ball
    have hVopen : IsOpen V := isOpen_ball
    have hUopen : IsOpen U := isOpen_ball
    have hpos_int : ∀ x ∈ U, 0 < ∫ y in V, L x y ∂μ := by
      intro x hx
      have hcont : Continuous fun y => L x y :=
        hL.comp (continuous_const.prodMk continuous_id)
      have hint : IntegrableOn (fun y => L x y) V μ :=
        (ContinuousOn.integrableOn_compact (isCompact_closedBall b δ)
          hcont.continuousOn).mono_set ball_subset_closedBall
      have hnn : 0 ≤ᵐ[μ.restrict V] (fun y => L x y) :=
        (ae_restrict_mem hVm).mono fun y hy => (hxy x hx y hy).le
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
      have hsub : V ⊆ Function.support (fun y => L x y) ∩ V := fun y hy =>
        ⟨fun h0 => (hxy x hx y hy).ne' h0, hy⟩
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos V hVopen hVW ⟨b, mem_ball_self hδ⟩))
        (measure_mono hsub)
    have hnull : μ U = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hLrep V hVm] with x hx hxU
      exact (hpos_int x hxU).ne' hx
    exact hpos U hUopen hUW ⟨a, mem_ball_self hδ⟩ hnull
  rcases lt_trichotomy (K x0 y0) 0 with h | h | h
  · exfalso
    refine key (fun x y => -K x y) hK.neg (fun V hV => ?_) x0 y0 hx0 hy0 (by simp; linarith)
    filter_upwards [hrep V hV] with x hx
    simp [integral_neg, hx]
  · exact h
  · exact (key K hK hrep x0 y0 hx0 hy0 h).elim

lemma zsp2_sum_ge (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ≤ a + b + c + d := by linarith

/-- The density measure is nonzero on nonempty open sets where the density is positive. -/
lemma zsp2_withDensity_ne {g : Phase → ℝ} (hc : Continuous g) {U : Set Phase} (hU : IsOpen U)
    (hUg : ∀ z ∈ U, 0 < g z) (hne : U.Nonempty) :
    (volume.withDensity fun z => ENNReal.ofReal (g z)) U ≠ 0 := by
  intro h
  have hm : Measurable fun z => ENNReal.ofReal (g z) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [withDensity_apply_eq_zero hm] at h
  have hsub : U ⊆ {x | ENNReal.ofReal (g x) ≠ 0} := fun x hx =>
    (ENNReal.ofReal_pos.2 (hUg x hx)).ne'
  rw [Set.inter_eq_right.2 hsub] at h
  exact (Measure.IsOpenPosMeasure.open_pos (μ := volume) U hU hne) h

/-- **zsp_2_back, first clause.** At equal times the backward kernel vanishes everywhere. -/
theorem zsp2_zero_kernel {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} (hT : 0 < T)
    (hdens : ∀ N : ℕ, 1 ≤ N → ZerProbDens (F N 0))
    (hcont : ∀ N : ℕ, 1 ≤ N → Continuous (F N 0))
    (P : ZsbArray D F χ) (hP : ZsbRegular P)
    (R : ℝ) (hR : 0 < R) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (z w : Phase) :
    (P R hR N hN).P t t z w = 0 := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hF0 : Continuous (F N 0) := hcont N hN
  have hZ := hdens N hN
  have hnn : ∀ x, 0 ≤ F N 0 x := hZ.1
  have : IsFiniteMeasure (vlasovMeasure (F N) 0) :=
    isFiniteMeasure_withDensity_ofReal hZ.2.1.hasFiniteIntegral
  -- the weight bound of `ZsbRegular` at `s = t` with exponent `2 l = 1/8`
  obtain ⟨C, _, hCb⟩ := hP.2.1 R hR (1 / 16) (by norm_num) (by norm_num)
  have hbound : ∀ x y, |(P R hR N hN).P t t x y| ≤
      C * (F N 0 x) ^ (-(2 * (1 / 16 : ℝ))) * (F N 0 y) ^ (-(2 * (1 / 16 : ℝ))) := by
    intro x y
    have hb := hCb N hN t ht t ht
    dsimp only at hb
    have hxy := (hb.2.2 x y).2.2
    exact le_trans (zsp2_sum_ge _ _ _ _ (norm_nonneg _) (abs_nonneg _) (norm_nonneg _)) hxy
  by_cases hzw : 0 < F N 0 z ∧ 0 < F N 0 w
  · -- both points lie in the open set where the density is positive
    have hW : IsOpen {x : Phase | 0 < F N 0 x} := isOpen_lt continuous_const hF0
    have hK : Continuous fun p : Phase × Phase => (P R hR N hN).P t t p.1 p.2 :=
      (hP.1 R hR N hN).comp_continuous (f := fun p : Phase × Phase => ((t, t), p))
        (continuous_const.prodMk continuous_id) (fun p => ⟨⟨ht, ht⟩, mem_univ _⟩)
    have hrep : ∀ V : Set Phase, MeasurableSet V → ∀ᵐ x ∂(vlasovMeasure (F N) 0),
        ∫ y in V, (P R hR N hN).P t t x y ∂(vlasovMeasure (F N) 0) = 0 := by
      intro V hV
      have hμV : vlasovMeasure (F N) 0 V ≠ ∞ := measure_ne_top _ _
      have hT0 : P_R (P R hR N hN).UR t t = 0 := by
        unfold P_R
        rw [(P R hR N hN).prop.identity t ht]
        ext x
        simp
      have hcoe : ⇑(indicatorConstLp 2 hV hμV (1 : ℝ)) =ᵐ[vlasovMeasure (F N) 0]
          V.indicator fun _ => (1 : ℝ) :=
        indicatorConstLp_coeFn
      have hconv : ∀ x : Phase,
          ∫ y, (P R hR N hN).P t t x y * (indicatorConstLp 2 hV hμV (1 : ℝ) : Phase → ℝ) y
            ∂(vlasovMeasure (F N) 0)
          = ∫ y in V, (P R hR N hN).P t t x y ∂(vlasovMeasure (F N) 0) := by
        intro x
        rw [← integral_indicator hV]
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with y hy
        rw [hy]
        by_cases hyV : y ∈ V <;> simp [Set.indicator, hyV]
      have hzero : (P_R (P R hR N hN).UR t t) (indicatorConstLp 2 hV hμV (1 : ℝ)) = 0 := by
        rw [hT0]
        simp
      filter_upwards [(P R hR N hN).represents t ht t ht (indicatorConstLp 2 hV hμV (1 : ℝ)),
        Lp.coeFn_zero ℝ 2 (vlasovMeasure (F N) 0)] with x hxh hx0
      rw [hzero, hx0, hconv x] at hxh
      simp only [Pi.zero_apply] at hxh
      exact hxh.symm
    have hpos : ∀ U : Set Phase, IsOpen U → U ⊆ {x : Phase | 0 < F N 0 x} → U.Nonempty →
        vlasovMeasure (F N) 0 U ≠ 0 :=
      fun U hU hUW hne => zsp2_withDensity_ne hF0 hU (fun x hx => hUW hx) hne
    exact zsp2_sign_zero hW hpos hK hrep hzw.1 hzw.2
  · -- one of the two points is a zero of the density: the weight bound kills the kernel
    have hz0 : F N 0 z = 0 ∨ F N 0 w = 0 := by
      by_contra hc
      push Not at hc
      exact hzw ⟨lt_of_le_of_ne (hnn z) (Ne.symm hc.1), lt_of_le_of_ne (hnn w) (Ne.symm hc.2)⟩
    have hb := hbound z w
    rcases hz0 with h | h
    · rw [h, Real.zero_rpow (by norm_num)] at hb
      simpa using hb
    · rw [h, Real.zero_rpow (by norm_num)] at hb
      simpa using hb

end RieszChaos.ProofsB
