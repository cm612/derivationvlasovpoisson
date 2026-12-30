module

public import RieszChaos.ProofsB.S2.S2QTimeAux
public import RieszChaos.ProofsB.S2.S2Uniform
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs

/-!
# Core helper lemmas for the third conditional mean
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos

/-- Uniform pointwise bound `‖Q_l(Y,W)‖ ≤ C (max l ‖Y‖)^{-α}`. -/
lemma s2_predictionQ_max_bound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {lval : ℝ}, IsS2Radius row N lval →
        ∀ Y W : Pos,
          ‖predictionQ α χ row N lval Y W‖ ≤ C * (max lval ‖Y‖) ^ (-α) := by
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  have hd1 : (row.d : ℝ) < 1 := by linarith
  obtain ⟨Cq, hCq0, hCq⟩ := s2_predictionQ_bracket_uniform hα hχ row hd1
  refine ⟨Cq, hCq0, ?_⟩
  intro N hN lval hlval Y W
  have hN1 : 1 ≤ N := by omega
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  by_cases hY : ‖Y‖ ≤ lval
  · have hYleB : ‖Y‖ ≤ predictionRadius row N lval W := by
      have hBge := s2_predictionRadius_ge_lval hrow hlpos W hθ0 hθ1
      linarith
    rw [predictionQ_eq_zero_of_norm_le hχ row hN1 hlpos Y W hYleB, norm_zero]
    have hmaxpos : 0 < max lval ‖Y‖ := lt_of_lt_of_le hlpos (le_max_left _ _)
    exact mul_nonneg hCq0 (Real.rpow_nonneg hmaxpos.le _)
  · have hYpos : 0 < ‖Y‖ := lt_of_le_of_lt hlpos.le (lt_of_not_ge hY)
    have hbase : 0 < predictionRadius row N lval W + ‖Y‖ := by
      have hBpos : 0 < predictionRadius row N lval W :=
        s2_predictionRadius_pos row hN1 hlpos W
      linarith
    have hBnonneg : 0 ≤ predictionRadius row N lval W :=
      (s2_predictionRadius_pos row hN1 hlpos W).le
    have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤ ‖Y‖ ^ (-α) := by
      have hle : ‖Y‖ ≤ predictionRadius row N lval W + ‖Y‖ := by linarith
      exact Real.rpow_le_rpow_of_nonpos hYpos hle (by linarith [hα.pos] : -α ≤ 0)
    have hmax : max lval ‖Y‖ = ‖Y‖ := max_eq_right (le_of_lt (lt_of_not_ge hY))
    rw [hmax]
    calc ‖predictionQ α χ row N lval Y W‖
        ≤ Cq * (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
          hCq hN1 hlpos hlh.le Y W
      _ ≤ Cq * ‖Y‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow hCq0

/-- Weighted Cauchy-Schwarz for a finite sum. -/
lemma s2_weighted_sum_sq_le {ι : Type*} (s : Finset ι) (a r J : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hr : ∀ i ∈ s, 0 < r i) :
    (∑ i ∈ s, a i * J i) ^ 2 ≤
      (∑ i ∈ s, a i * r i ^ 2) * (∑ i ∈ s, a i / r i ^ 2 * (J i) ^ 2) := by
  classical
  let f : ι → ℝ := fun i => Real.sqrt (a i) * r i
  let g : ι → ℝ := fun i => Real.sqrt (a i) / r i * J i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hfg : (∑ i ∈ s, f i * g i) = ∑ i ∈ s, a i * J i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i :=
      Real.mul_self_sqrt (ha i hi)
    have hrne : r i ≠ 0 := (hr i hi).ne'
    dsimp only [f, g]
    rw [div_eq_mul_inv]
    calc Real.sqrt (a i) * r i *
          (Real.sqrt (a i) * (r i)⁻¹ * J i)
        = (Real.sqrt (a i) * Real.sqrt (a i)) * (r i * (r i)⁻¹) * J i := by ring
      _ = a i * J i := by simp [hsq, mul_inv_cancel₀ hrne]
  have hf2 : (∑ i ∈ s, f i ^ 2) = ∑ i ∈ s, a i * r i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  have hg2 : (∑ i ∈ s, g i ^ 2) = ∑ i ∈ s, a i / r i ^ 2 * (J i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [g]
    rw [mul_pow, div_pow, Real.sq_sqrt (ha i hi)]
  rw [hfg, hf2, hg2] at hcs
  exact hcs

/-- The dyadic cutoff `l * 2^K` lies in `[1, 2)`. -/
lemma s2_dyadic_K_upper {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    l * (2 : ℝ) ^ (Nat.ceil (Real.log (1 / l) / Real.log 2)) < 2 := by
  set K : ℕ := Nat.ceil (Real.log (1 / l) / Real.log 2)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hloginv_nn : 0 ≤ Real.log (1 / l) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hl0]
    linarith
  have hx0 : 0 ≤ Real.log (1 / l) / Real.log 2 := div_nonneg hloginv_nn hlog2pos.le
  have hKlt : (K : ℝ) < Real.log (1 / l) / Real.log 2 + 1 := Nat.ceil_lt_add_one hx0
  have hmul : (K : ℝ) * Real.log 2 < Real.log (1 / l) + Real.log 2 := by
    have h := mul_lt_mul_of_pos_right hKlt hlog2pos
    have h1 : (Real.log (1 / l) / Real.log 2 + 1) * Real.log 2 =
        Real.log (1 / l) + Real.log 2 := by
      field_simp [hlog2pos.ne']
    linarith
  have h2lpos : 0 < 2 / l := by positivity
  have hlog_lt : Real.log ((2 : ℝ) ^ K) < Real.log (2 / l) := by
    have hlogpow : Real.log ((2 : ℝ) ^ K) = (K : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlog2l : Real.log (2 / l) = Real.log 2 + Real.log (1 / l) := by
      rw [show (2 : ℝ) / l = 2 * (1 / l) by ring, Real.log_mul (by norm_num) (by positivity)]
    rw [hlogpow, hlog2l]
    linarith
  have h2kpos : 0 < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  have hlt : (2 : ℝ) ^ K < 2 / l := (Real.log_lt_log_iff h2kpos h2lpos).mp hlog_lt
  have := mul_lt_mul_of_pos_left hlt hl0
  rwa [show l * (2 / l) = 2 by field_simp [hl0.ne']] at this

/-- Measurability of the real occupation time of the visit set `s2VisSet`. -/
lemma s2_vis_occupation_aestronglyMeasurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s r h : ℝ} (hh0 : 0 ≤ h) (w' : Phase) :
    AEStronglyMeasurable (fun w : Phase =>
        ∫ u in (0 : ℝ)..h,
          (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume)
      (vlasovMeasure f 0) := by
  classical
  have hT : 0 < T := hbase.hT
  let S : Set (ℝ × Phase) := {q : ℝ × Phase |
    ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
      position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r}
  have hSmeas : MeasurableSet S := s2VisSet_joint_measurable hframe hT s r w'
  let SR : ℝ × Phase → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hSRmeas : Measurable SR := measurable_const.indicator hSmeas
  have hpointeq : ∀ (u : ℝ) (w : Phase),
      (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w = SR (u, w) := by
    intro u w
    by_cases hw : w ∈ s2VisSet T Φ s r w' u
    · have hmem : (u, w) ∈ S := by simpa [S, s2VisSet] using hw
      simp [SR, Set.indicator, hw, hmem]
    · have hmem : (u, w) ∉ S := by
        intro hm; exact hw (by simpa [S, s2VisSet] using hm)
      simp [SR, Set.indicator, hw, hmem]
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) h)
  have hstrong : StronglyMeasurable (fun w : Phase => ∫ u : ℝ, SR (u, w) ∂ρ) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' (μ := ρ) hSRmeas.stronglyMeasurable
  have heq : (fun w : Phase => ∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) =
      fun w : Phase => ∫ u : ℝ, SR (u, w) ∂ρ := by
    funext w
    rw [intervalIntegral.integral_of_le (μ := volume) hh0]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact (hpointeq u w).symm
  rw [heq]
  exact hstrong.aestronglyMeasurable

/-- Indicator function of a visit set is interval integrable on `[0,h]`. -/
lemma s2_vis_indicator_intervalIntegrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s r h : ℝ} (hh0 : 0 ≤ h) (w' : Phase) (w : Phase) :
    IntervalIntegrable (fun u : ℝ =>
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w) volume 0 h := by
  classical
  have hT : 0 < T := hbase.hT
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0]
  have hSmeas : MeasurableSet {q : ℝ × Phase |
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} :=
    s2VisSet_joint_measurable hframe hT s r w'
  have hpairw : Measurable (fun u : ℝ => (u, w)) :=
    measurable_id.prodMk (measurable_const (a := w))
  have hpred : MeasurableSet {u : ℝ | (u, w) ∈
      {q : ℝ × Phase |
        ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
          position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r}} :=
    hSmeas.preimage hpairw
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) h)) := by
    have heq : (fun u : ℝ => (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w) =
        fun u : ℝ => if (u, w) ∈ {q : ℝ × Phase |
          ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
            position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} then (1 : ℝ) else 0 := by
      funext u
      by_cases hw : w ∈ s2VisSet T Φ s r w' u
      · have hmem : (u, w) ∈ {q : ℝ × Phase |
            ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
              position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
          simpa [s2VisSet] using hw
        simp [Set.indicator, hw, hmem]
      · have hmem : (u, w) ∉ {q : ℝ × Phase |
            ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
              position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
          intro hm; exact hw (by simpa [s2VisSet] using hm)
        simp [Set.indicator, hw, hmem]
    rw [heq]
    exact (measurable_const.ite hpred measurable_const).aestronglyMeasurable
  have hfin : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) h) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 ?_
  refine Eventually.of_forall fun u => ?_
  by_cases hw : w ∈ s2VisSet T Φ s r w' u <;> simp [hw, Set.indicator]

/-- Sum of the dyadic weights times squared radii is at most `K+1`. -/
lemma s2_dyadic_weight_sum_le {α l : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    let K : ℕ := Nat.ceil (Real.log (1 / l) / Real.log 2)
    (∑ k ∈ Finset.range (K + 1),
        (l * (2 : ℝ) ^ k) ^ (-α) * (min (l * (2 : ℝ) ^ k) 1) ^ 2)
      ≤ (K : ℝ) + 1 := by
  intro K
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (l * (2 : ℝ) ^ k) ^ (-α) * (min (l * (2 : ℝ) ^ k) 1) ^ 2 ≤ (1 : ℝ) := by
    intro k hk
    have hb0 : 0 < l * (2 : ℝ) ^ k :=
      mul_pos hl0 (pow_pos (by norm_num) k)
    by_cases hb1 : l * (2 : ℝ) ^ k ≤ 1
    · rw [min_eq_left hb1]
      have heq : (l * (2 : ℝ) ^ k) ^ (-α) * (l * (2 : ℝ) ^ k) ^ 2 =
          (l * (2 : ℝ) ^ k) ^ (2 - α) := by
        rw [← Real.rpow_natCast (l * (2 : ℝ) ^ k) 2]
        rw [← Real.rpow_add hb0]
        congr 1
        ring
      rw [heq]
      exact Real.rpow_le_one hb0.le hb1 (by linarith)
    · have hb1' : 1 ≤ l * (2 : ℝ) ^ k := le_of_not_ge hb1
      rw [min_eq_right hb1', one_pow, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hb1' (by linarith)
  calc (∑ k ∈ Finset.range (K + 1),
        (l * (2 : ℝ) ^ k) ^ (-α) * (min (l * (2 : ℝ) ^ k) 1) ^ 2)
      ≤ ∑ _k ∈ Finset.range (K + 1), (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (K : ℝ) + 1 := by simp

end RieszChaos
