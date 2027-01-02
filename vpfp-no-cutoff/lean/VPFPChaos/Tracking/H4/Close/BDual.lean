module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar duality: a pointwise bound from a bound on test integrals

If two locally integrable functions `f`, `F` on a proper metric space satisfy
`∫ f ψ ≤ ∫ F ψ` for every nonnegative continuous compactly supported test function `ψ`,
then `f ≤ F` almost everywhere.

Main declaration: `trkH4b_dual`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-- Cut-off functions `max 0 (1 - (n+1) dist(·, K))`: continuous, in `[0,1]`, equal to `1` on `K`. -/
lemma trkH4b_cut_cont {X : Type*} [MetricSpace X] (K : Set X) (n : ℕ) :
    Continuous (fun x : X => max 0 (1 - ((n : ℝ) + 1) * infDist x K)) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))

lemma trkH4b_cut_support {X : Type*} [MetricSpace X] {K : Set X} (hK : K.Nonempty) (n : ℕ)
    {x : X} (hx : max 0 (1 - ((n : ℝ) + 1) * infDist x K) ≠ 0) :
    x ∈ cthickening 1 K := by
  have hpos : 0 < 1 - ((n : ℝ) + 1) * infDist x K := by
    by_contra h
    exact hx (max_eq_left (not_lt.mp h))
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hd : infDist x K < 1 := by
    have h1 : ((n : ℝ) + 1) * infDist x K < 1 := by linarith
    have h2 : infDist x K ≤ ((n : ℝ) + 1) * infDist x K :=
      le_mul_of_one_le_left infDist_nonneg hn
    linarith
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hK).mp hd
  exact mem_cthickening_of_dist_le x y 1 K hy hxy.le

/-- For a compact `K` and a locally integrable `g`, `∫_K g ≥ 0` once all nonnegative test integrals are. -/
lemma trkH4b_compact_nonneg {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] {g : X → ℝ}
    (hg : LocallyIntegrable g μ)
    (htest : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      0 ≤ ∫ z, ψ z * g z ∂μ)
    {K : Set X} (hK : IsCompact K) : 0 ≤ ∫ z in K, g z ∂μ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hC : IsCompact (cthickening 1 K) := hK.cthickening
  have hgC : IntegrableOn g (cthickening 1 K) μ := hg.integrableOn_isCompact hC
  have hbound : Integrable (fun x => (cthickening 1 K).indicator (fun x => ‖g x‖) x) μ :=
    (integrable_indicator_iff hC.isClosed.measurableSet).mpr hgC.norm
  have hlim : Tendsto (fun n : ℕ => ∫ z, max 0 (1 - ((n : ℝ) + 1) * infDist z K) * g z ∂μ)
      atTop (𝓝 (∫ z in K, g z ∂μ)) := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun x => (cthickening 1 K).indicator
      (fun x => ‖g x‖) x)
    · intro n
      exact (trkH4b_cut_cont K n).aestronglyMeasurable.mul hg.aestronglyMeasurable
    · exact hbound
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : max 0 (1 - ((n : ℝ) + 1) * infDist x K) = 0
      · rw [hx, zero_mul, norm_zero]
        exact indicator_nonneg (fun y _ => norm_nonneg (g y)) _
      · have hmem := trkH4b_cut_support hKne n hx
        rw [indicator_of_mem hmem, norm_mul]
        have h01 : ‖max 0 (1 - ((n : ℝ) + 1) * infDist x K)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor
          · linarith [le_max_left 0 (1 - ((n : ℝ) + 1) * infDist x K)]
          · exact max_le zero_le_one (by
              have : 0 ≤ ((n : ℝ) + 1) * infDist x K := mul_nonneg (by positivity) infDist_nonneg
              linarith)
        exact mul_le_of_le_one_left (norm_nonneg _) h01
    · refine ae_of_all _ fun x => ?_
      by_cases hxK : x ∈ K
      · have hev : ∀ n : ℕ, max 0 (1 - ((n : ℝ) + 1) * infDist x K) = 1 := by
          intro n
          simp [infDist_zero_of_mem hxK]
        simp only [hev, one_mul]
        rw [indicator_of_mem hxK]
        exact tendsto_const_nhds
      · have hpos : 0 < infDist x K := by
          rw [← infDist_pos_iff_notMem_closure hKne, hK.isClosed.closure_eq]
          exact hxK
        have hev : ∀ᶠ n : ℕ in atTop, max 0 (1 - ((n : ℝ) + 1) * infDist x K) = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x K)
          refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
          apply max_eq_left
          have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
          have h1 : 1 / infDist x K < (n : ℝ) := lt_of_lt_of_le hN hnN
          have h2 : 1 < (n : ℝ) * infDist x K := (div_lt_iff₀ hpos).mp h1
          nlinarith [infDist_nonneg (x := x) (s := K)]
        have hz : ∀ᶠ n : ℕ in atTop,
            max 0 (1 - ((n : ℝ) + 1) * infDist x K) * g x = 0 := by
          filter_upwards [hev] with n hn
          simp [hn]
        rw [indicator_of_notMem hxK]
        exact tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm)
  exact ge_of_tendsto' hlim fun n => htest _ (trkH4b_cut_cont K n)
    (HasCompactSupport.intro hC fun x hx => by
      by_contra hne
      exact hx (trkH4b_cut_support hKne n hne))
    (fun z => le_max_left _ _)



open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-- Nonnegativity of the integral of `g` over a measurable subset of a compact set, from the
compact case, by inner regularity and absolute continuity of the integral. -/
lemma trkH4b_set_nonneg {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {g : X → ℝ} (hg : LocallyIntegrable g μ)
    (hK : ∀ K : Set X, IsCompact K → 0 ≤ ∫ z in K, g z ∂μ)
    {B : Set X} (hB : IsCompact B) {S : Set X} (hS : MeasurableSet S) (hSB : S ⊆ B)
    (hμS : μ S ≠ ∞) : 0 ≤ ∫ z in S, g z ∂μ := by
  have hgB : IntegrableOn g B μ := hg.integrableOn_isCompact hB
  have hgS : IntegrableOn g S μ := hgB.mono_set hSB
  have hε : ∀ n : ℕ, ∃ K : Set X, K ⊆ S ∧ IsCompact K ∧
      μ S < μ K + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    hS.exists_isCompact_lt_add hμS (by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity)
  choose Kf hKsub hKc hKlt using hε
  have htail : ∀ n : ℕ, μ (S \ Kf n) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hfin : μ (Kf n) ≠ ∞ := ne_top_of_le_ne_top hμS (measure_mono (hKsub n))
    rw [measure_diff (hKsub n) (hKc n).isClosed.measurableSet.nullMeasurableSet hfin]
    exact ENNReal.sub_lt_of_lt_add (measure_mono (hKsub n)) (by rw [add_comm]; exact hKlt n)
  have hε0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (ENNReal.tendsto_ofReal h1)
  have hνlim : Tendsto (fun n : ℕ => (μ.restrict B) (S \ Kf n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε0 (fun n => zero_le)
      (fun n => ((Measure.restrict_apply_le _ _).trans (htail n).le))
  have hgν : Integrable g (μ.restrict B) := hgB
  have key : ∀ n : ℕ, ∫ z in S \ Kf n, g z ∂(μ.restrict B) = ∫ z in S \ Kf n, g z ∂μ :=
    fun n => by
      rw [Measure.restrict_restrict_of_subset]
      exact fun z hz => hSB hz.1
  have htail_int : Tendsto (fun n : ℕ => ∫ z in S \ Kf n, g z ∂μ) atTop (𝓝 0) := by
    have := hgν.tendsto_setIntegral_nhds_zero (l := atTop) (s := fun n => S \ Kf n) hνlim
    exact Tendsto.congr (fun n => key n) this
  refine le_of_tendsto' htail_int fun n => ?_
  have hsplit := integral_inter_add_sdiff (μ := μ) (hKc n).isClosed.measurableSet hgS
  rw [inter_eq_right.mpr (hKsub n)] at hsplit
  have := hK (Kf n) (hKc n)
  linarith


open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

/-- Integrability of a compactly supported continuous function times a locally integrable one. -/
lemma trkH4b_integrable_mul_of_compact {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) {u ψ : X → ℝ} (hu : LocallyIntegrable u μ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) : Integrable (fun z => ψ z * u z) μ := by
  have hK : IsCompact (tsupport ψ) := hψc
  have h1 : IntegrableOn (fun z => u z) (tsupport ψ) μ := hu.integrableOn_isCompact hK
  have h2 : IntegrableOn (fun z => ψ z * u z) (tsupport ψ) μ := by
    have := h1.mul_continuousOn hψ.continuousOn hK
    simpa [mul_comm] using this
  have hsupp : Function.support (fun z => ψ z * u z) ⊆ tsupport ψ := fun z hz =>
    subset_tsupport ψ (fun h0 => hz (by simp [h0]))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp h2

/-- **Scalar duality.** Locally integrable `f`, `F` with `∫ f ψ ≤ ∫ F ψ` for all nonnegative
continuous compactly supported `ψ` satisfy `f ≤ F` almost everywhere. -/
theorem trkH4b_dual {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (x0 : X) {f F : X → ℝ} (hf : LocallyIntegrable f μ) (hF : LocallyIntegrable F μ)
    (htest : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∫ z, f z * ψ z ∂μ ≤ ∫ z, F z * ψ z ∂μ) :
    ∀ᵐ z ∂μ, f z ≤ F z := by
  set g : X → ℝ := fun z => F z - f z with hgdef
  have hg : LocallyIntegrable g μ := hF.sub hf
  have htestg : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      0 ≤ ∫ z, ψ z * g z ∂μ := by
    intro ψ hψc hψs hψ0
    have e1 : ∫ z, ψ z * g z ∂μ = ∫ z, ψ z * F z ∂μ - ∫ z, ψ z * f z ∂μ := by
      rw [← integral_sub (trkH4b_integrable_mul_of_compact μ hF hψc hψs)
        (trkH4b_integrable_mul_of_compact μ hf hψc hψs)]
      congr 1
      ext z
      simp only [hgdef]
      ring
    rw [e1]
    have e2 : ∀ v : X → ℝ, ∫ z, v z * ψ z ∂μ = ∫ z, ψ z * v z ∂μ :=
      fun v => integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    have := htest ψ hψc hψs hψ0
    rw [e2 f, e2 F] at this
    linarith
  have hK := fun K (hKc : IsCompact K) => trkH4b_compact_nonneg μ hg htestg hKc
  have hball : ∀ R : ℕ, ∀ᵐ z ∂(μ.restrict (closedBall x0 (R : ℝ))), 0 ≤ g z := by
    intro R
    have hB : IsCompact (closedBall x0 (R : ℝ)) := isCompact_closedBall _ _
    refine ae_nonneg_of_forall_setIntegral_nonneg ?_ ?_
    · exact hg.integrableOn_isCompact hB
    · intro s hs hsfin
      rw [Measure.restrict_restrict hs]
      have hμS : μ (s ∩ closedBall x0 (R : ℝ)) ≠ ∞ := by
        rw [Measure.restrict_apply hs] at hsfin
        exact hsfin.ne
      exact trkH4b_set_nonneg μ hg hK hB (hs.inter measurableSet_closedBall)
        inter_subset_right hμS
  have hall : ∀ᵐ z ∂μ, 0 ≤ g z := by
    have hu : (⋃ R : ℕ, closedBall x0 (R : ℝ)) = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨R, hR⟩ := exists_nat_ge (dist y x0)
      exact mem_iUnion.mpr ⟨R, by simpa [mem_closedBall, dist_comm] using hR⟩
    rw [← Measure.restrict_univ (μ := μ), ← hu]
    exact (ae_restrict_iUnion_iff _ _).mpr hball
  filter_upwards [hall] with z hz
  simp only [hgdef] at hz
  linarith

end VPFPChaos.Tracking.H4.Close
