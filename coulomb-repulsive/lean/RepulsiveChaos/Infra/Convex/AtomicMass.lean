module

public import RepulsiveChaos.Infra.Convex.AtomicDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-! First variations of the finite-site dual. Coincident scores of distinct
sites lie in Haar-null affine hyperplanes. Away from ties the finite maximum
is affine in a sufficiently small one-coordinate perturbation. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem score_tie_null {d n : ℕ} {z : Fin n → Space d} (hz : Function.Injective z)
    (b : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (volume : Measure (Space d)) {v | inner ℝ (z i) v - b i = inner ℝ (z j) v - b j} = 0 := by
  let w := z i - z j
  let L := (InnerProductSpace.toDual ℝ (Space d) w).toLinearMap.toAffineMap
  let H := ({b i-b j} : AffineSubspace ℝ ℝ).comap L
  have he : (H : Set (Space d)) =
      {v | inner ℝ (z i) v - b i = inner ℝ (z j) v - b j} := by
    ext v
    change (L v = b i-b j) ↔ _
    change (inner ℝ w v = b i-b j) ↔ _
    dsimp [w]
    rw [inner_sub_left]
    constructor <;> intro h <;> linarith
  have hH : H ≠ ⊤ := by
    intro h
    have hall (x : Space d) : L x = b i - b j := by
      have : x ∈ H := h.symm ▸ AffineSubspace.mem_top ℝ (Space d) x
      exact this
    have h0 := hall 0
    have hw := hall w
    change inner ℝ w (0 : Space d) = _ at h0
    change inner ℝ w w = _ at hw
    rw [inner_zero_right] at h0
    rw [← h0, real_inner_self_eq_norm_sq, pow_eq_zero_iff (by norm_num)] at hw
    exact hij (hz (sub_eq_zero.mp (norm_eq_zero.mp hw)))
  rw [← he]
  exact Measure.addHaar_affineSubspace volume H hH

private theorem scores_distinct_ae {d n : ℕ} {z : Fin n → Space d} (hz : Function.Injective z)
    (b : Fin n → ℝ) : ∀ᵐ v ∂(volume : Measure (Space d)),
      ∀ i j, i ≠ j → inner ℝ (z i) v - b i ≠ inner ℝ (z j) v - b j := by
  apply eventually_all.2
  intro i
  apply eventually_all.2
  intro j
  by_cases h : i = j
  · exact Eventually.of_forall (fun _ hh => (hh h).elim)
  · have he : ∀ᵐ v ∂(volume : Measure (Space d)),
        inner ℝ (z i) v - b i ≠ inner ℝ (z j) v - b j := by
      rw [ae_iff]
      simpa only [not_not] using score_tie_null hz b h
    exact he.mono (fun _ hv _ => hv)

theorem winningCell_measurable {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (winningCell z b i) := by
  have h : winningCell z b i = Metric.closedBall (0 : Space d) 1 ∩
      ⋂ j, {v | inner ℝ (z j) v - b j ≤ inner ℝ (z i) v - b i} := by
    ext v; simp [winningCell]
  rw [h]
  exact measurableSet_closedBall.inter (MeasurableSet.iInter fun j =>
    measurableSet_le
      ((((continuous_const (y := z j)).inner continuous_id).sub continuous_const).measurable)
      ((((continuous_const (y := z i)).inner continuous_id).sub continuous_const).measurable))

noncomputable def offsetStep {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun j => b j + if j = i then t else 0

@[simp] theorem offsetStep_zero {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    offsetStep b i 0 = b := by ext j; simp [offsetStep]

private theorem score_step_continuous {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ)
    (v : Space d) (i j : Fin n) :
    Continuous (fun t => inner ℝ (z j) v - offsetStep b i t j) := by
  by_cases h : j = i <;> simp [offsetStep,h] <;> fun_prop

private theorem step_max_limit {d n : ℕ} [NeZero n] {z : Fin n → Space d} {b : Fin n → ℝ}
    {v : Space d} (hv : v ∈ Metric.closedBall (0 : Space d) 1)
    (htie : ∀ i j, i ≠ j → inner ℝ (z i) v - b i ≠ inner ℝ (z j) v - b j) (i : Fin n) :
    Tendsto (fun t => (siteMax z (offsetStep b i t) v - siteMax z b v) / t)
      (𝓝[≠] 0) (𝓝 ((winningCell z b i).indicator (fun _ => (-1 : ℝ)) v)) := by
  obtain ⟨j,hj⟩ := siteMax_attained z b v
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k,
      inner ℝ (z k) v - offsetStep b i t k ≤ inner ℝ (z j) v - offsetStep b i t j := by
    apply eventually_all.2
    intro k
    by_cases h : k = j
    · subst k; exact Eventually.of_forall (fun _ => le_rfl)
    · have hlt : inner ℝ (z k) v - offsetStep b i 0 k <
          inner ℝ (z j) v - offsetStep b i 0 j := by
        rw [offsetStep_zero, hj]
        exact lt_of_le_of_ne (score_le_siteMax z b v k) (by rw [← hj]; exact htie k j h)
      exact ((score_step_continuous z b v i k).continuousAt.eventually_lt
        (score_step_continuous z b v i j).continuousAt hlt).mono (fun _ h => h.le)
  have he (t : ℝ) (ht : t ≠ 0) (h : ∀ k,
      inner ℝ (z k) v - offsetStep b i t k ≤ inner ℝ (z j) v - offsetStep b i t j) :
      (siteMax z (offsetStep b i t) v - siteMax z b v) / t =
        (winningCell z b i).indicator (fun _ => (-1 : ℝ)) v := by
    have hm : siteMax z (offsetStep b i t) v = inner ℝ (z j) v - offsetStep b i t j :=
      (siteMax_le _ _ _ h).antisymm (score_le_siteMax _ _ _ _)
    rw [hm, ← hj]
    by_cases hji : j = i
    · subst j
      have hwin : v ∈ winningCell z b i :=
        ⟨hv, fun k => (score_le_siteMax _ _ _ k).trans_eq hj.symm⟩
      rw [indicator_of_mem hwin, offsetStep, if_pos rfl]
      field_simp
      <;> ring
    · have hlose : v ∉ winningCell z b i := by
        intro hw
        exact htie j i hji ((hw.2 j).antisymm (by rw [hj]; exact score_le_siteMax _ _ _ _))
      rw [indicator_of_notMem hlose, offsetStep, if_neg hji]
      simp
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds,hn] with t hp ht
  exact (he t ht hp).symm

/-- At a minimizing offset, the winning cells have exactly the prescribed masses. -/
theorem winningCell_mass {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (hz : Function.Injective z) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hm : ∑ i, a i = 1)
    (hb : ∀ b', atomicDual z a b ≤ atomicDual z a b') :
    ∀ i, volume (winningCell z b i) =
      ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  intro i
  let S := Metric.closedBall (0 : Space d) 1
  let μ := (volume : Measure (Space d)).restrict S
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let W := winningCell z b i
  have hW := winningCell_measurable z b i
  have hWS : W ⊆ S := fun _ h => h.1
  let C := (volume S).toReal
  have hC : 0 < C := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos (volume : Measure (Space d)) (0 : Space d) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  let F (t : ℝ) (v : Space d) := (siteMax z (offsetStep b i t) v - siteMax z b v) / t
  have hF (t : ℝ) : Measurable (F t) :=
    ((siteMax_continuous z (offsetStep b i t)).measurable.sub (siteMax_continuous z b).measurable).div_const _
  have hbound (t : ℝ) (v : Space d) : ‖F t v‖ ≤ 1 := by
    by_cases ht : t = 0
    · simp [F,ht]
    · have hnorm : ‖offsetStep b i t - b‖ ≤ |t| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro j
        by_cases h : j = i <;> simp [offsetStep, h, Real.norm_eq_abs]
      change ‖(siteMax z (offsetStep b i t) v - siteMax z b v) / t‖ ≤ 1
      rw [norm_div, Real.norm_eq_abs t, div_le_iff₀ (abs_pos.mpr ht), one_mul]
      exact (siteMax_offset_norm z (offsetStep b i t) b v).trans hnorm
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun t => F t v) (𝓝[≠] (0 : ℝ))
      (𝓝 (W.indicator (fun _ => (-1 : ℝ)) v)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall,
      ae_mono Measure.restrict_le_self (scores_distinct_ae hz b)] with v hv ht
    exact step_max_limit hv ht i
  have hInt := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ : Space d => (1 : ℝ)) (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hbound t)) (integrable_const _) hlim
  have hI : (∫ v, W.indicator (fun _ => (-1 : ℝ)) v ∂μ) = -(volume W).toReal := by
    rw [integral_indicator_const _ hW, smul_eq_mul, mul_neg, mul_one, Measure.real_def,
      Measure.restrict_apply hW, inter_eq_left.mpr hWS]
  rw [hI] at hInt
  have hFint (t : ℝ) : (∫ v, F t v ∂μ) =
      ((∫ v, siteMax z (offsetStep b i t) v ∂μ) - (∫ v, siteMax z b v ∂μ)) / t := by
    unfold F
    rw [integral_div]
    congr 1
    exact integral_sub (siteMax_integrable z _) (siteMax_integrable z _)
  let Q (t : ℝ) := atomicDual z a (offsetStep b i t)
  have hs (t : ℝ) :
      (∑ j, a j * offsetStep b i t j) = (∑ j, a j * b j) + a i * t := by
    simp only [offsetStep,mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  have hq (t : ℝ) (ht : t ≠ 0) : t⁻¹ • (Q (0+t) - Q 0) =
      (∫ v, F t v ∂μ) / C + a i := by
    have hQ (s : ℝ) : Q s = (∫ v, siteMax z (offsetStep b i s) v ∂μ) / C +
        (∑ j, a j * b j) + a i * s := by
      change (∫ v, siteMax z (offsetStep b i s) v ∂μ) / C +
        (∑ j, a j * offsetStep b i s j) = _
      rw [hs]
      ring
    rw [zero_add,hQ t,hQ 0,offsetStep_zero,hFint,smul_eq_mul]
    field_simp [hC.ne',ht]
    <;> ring
  have hder : HasDerivAt Q (-(volume W).toReal/C + a i) 0 := by
    apply hasDerivAt_iff_tendsto_slope_zero.2
    refine ((hInt.div_const C).add_const (a i)).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
    exact (hq t ht).symm
  have hmin : IsLocalMin Q 0 := Eventually.of_forall (fun t => by simpa [Q] using hb (offsetStep b i t))
  have he : -(volume W).toReal / C + a i = 0 := hmin.hasDerivAt_eq_zero hder
  have hmass : (volume W).toReal = a i * C := by
    apply (div_eq_iff hC.ne').1
    rw [neg_div] at he
    linarith
  have hfin : volume W ≠ ⊤ := ((measure_mono hWS).trans_lt measure_closedBall_lt_top).ne
  rw [← ENNReal.ofReal_toReal hfin, hmass, ENNReal.ofReal_mul (ha i).le,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

end RepulsiveChaos.ConvexProof
