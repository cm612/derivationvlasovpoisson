module

public import RieszChaos.ProofsB.S3.MixGoodVisitAux
public import RieszChaos.ProofsB.S3.MixGoodOcc
public import RieszChaos.ProofsB.S2.S2Uniform
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Conditional mean (3) before `eq:caps`

`E_k (∫_0^h |Q_l| du)^2 ≲_* h`, conditionally on the fixed mark at time `0`.
The proof uses a dyadic decomposition of `max(l, |Y|)^(-α)` and the equal-radius
two-time visit bounds (`ProofsB.visit_bound_short_real`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 700000 in
/-- Fixed-`N` estimate with the dyadic factor left explicit, for a general
sampling law `f` transported from time zero along the profile flow. -/
lemma mix_time_sq_fixed
    {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T g Φ) (hT : 0 < T)
    {f : ℝ → Phase → ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 2 ≤ N) {Cq Cvis u0 : ℝ} (hCq0 : 0 ≤ Cq)
    (hCq : ∀ Y W : Pos,
      ‖predictionQ α χ row N (signB row N) Y W‖ ≤
        Cq * (max (signB row N) ‖Y‖) ^ (-α))
    (hCq' : ∀ Y W : Pos,
      ‖predictionQ α χ row N (signBPrime row N) Y W‖ ≤
        Cq * (max (signBPrime row N) ‖Y‖) ^ (-α))
    (hCvis0 : 0 ≤ Cvis) (hu0pos : 0 < u0) (hu0le1 : u0 ≤ 1)
    (hvis : ∀ rt ∈ profileTimeInterval T, ∀ rt' ∈ profileTimeInterval T,
        |rt' - rt| ≤ u0 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure f 0).real {z : Phase |
              ‖position (Φ rt 0 z) - position (Φ rt 0 z')‖ ≤ a ∧
              ‖position (Φ rt' 0 z) - position (Φ rt' 0 z')‖ ≤ a} ≤
            Cvis * ProofsB.visitBound a |rt' - rt|)
    {lval : ℝ} (hlval : IsS2Radius row N lval)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hs' : s + signH row N ∈ profileTimeInterval T)
    (hu0 : signH row N ≤ u0) (w' : Phase) :
    (∫ w : Phase, (∫ u in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
          (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖
          ∂(volume : Measure ℝ)) ^ 2 ∂(vlasovMeasure f 0))
      ≤ (2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis *
          (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2) *
          signH row N := by
  classical
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hdrow0, hdrow5⟩ := s2_row_d_nonneg_and_lt_half hrow
  have hα1 : 1 < α := hα.one_lt
  have hα2 : α ≤ 2 := by linarith
  have hαpos : 0 < α := hα.pos
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hl1 : lval ≤ 1 := le_trans hlh.le hh1
  have hCq_use : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ Cq * (max lval ‖Y‖) ^ (-α) := by
    rcases hlval with hl | hl
    · rw [hl]; exact hCq
    · rw [hl]; exact hCq'
  -- dyadic radius and weights
  let K : ℕ := Nat.ceil (Real.log (1 / lval) / Real.log 2)
  have hdyad0 := s2_dyadic_max_bound hα1 hα2 hlpos hl1
  change 1 ≤ lval * (2 : ℝ) ^ K ∧
      (∀ r : ℝ, 0 ≤ r →
        max lval r ^ (-α) ≤
          1 + 4 * ∑ k ∈ Finset.range (K + 1),
            (lval * (2 : ℝ) ^ k) ^ (-α) *
              (if r ≤ min (lval * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0)) at hdyad0
  obtain ⟨hK_l, hdyad⟩ := hdyad0
  have hWsum0 := s2_dyadic_weight_sum_le hα1 hα2 hlpos hl1
  change (∑ k ∈ Finset.range (K + 1),
      (lval * (2 : ℝ) ^ k) ^ (-α) *
        (min (lval * (2 : ℝ) ^ k) 1) ^ 2) ≤ (K : ℝ) + 1 at hWsum0
  let rk : ℕ → ℝ := fun k => min (lval * (2 : ℝ) ^ k) 1
  let ak : ℕ → ℝ := fun k => (lval * (2 : ℝ) ^ k) ^ (-α)
  have hrk_pos : ∀ k, 0 < rk k := fun k =>
    lt_min (mul_pos hlpos (pow_pos (by norm_num) k)) zero_lt_one
  have hrk_le1 : ∀ k, rk k ≤ 1 := fun k => min_le_right _ _
  have hak_nonneg : ∀ k, 0 ≤ ak k := fun k =>
    Real.rpow_nonneg (mul_nonneg hlpos.le (by positivity)) _
  let Jk : ℕ → Phase → ℝ := fun k w =>
    ∫ u in (0 : ℝ)..(signH row N),
      (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w ∂volume
  have hJk_nonneg : ∀ k w, 0 ≤ Jk k w := by
    intro k w
    exact intervalIntegral.integral_nonneg hhpos.le
      (fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) w)
  have hJk_meas : ∀ k, AEStronglyMeasurable (Jk k) (vlasovMeasure f 0) := by
    intro k
    have h := StronglyMeasurable.aestronglyMeasurable (μ := vlasovMeasure f 0)
      (mix_vis_occupation_stronglyMeasurable hframe hT (s := s) (r := rk k)
        (h := signH row N) hhpos.le w')
    simpa [Jk] using h
  have hJk_int : ∀ k w, IntervalIntegrable (fun u : ℝ =>
      (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w) volume 0 (signH row N) :=
    fun k w => mix_vis_indicator_intervalIntegrable hframe hT hhpos.le w' w
  have hJk_occ : ∀ k ∈ Finset.range (K + 1),
      (∫ w : Phase, (Jk k w) ^ 2 ∂(vlasovMeasure f 0))
        ≤ 3 * Cvis * signH row N * (rk k) ^ 4 := by
    intro k _
    have h := mix_occupation_sq_bound (μ := vlasovMeasure f 0) hframe hT hCvis0 hvis
      hs hs' hhpos hu0 (hrk_pos k) (hrk_le1 k) w'
    simpa [Jk] using h
  -- pointwise bound on the force integral
  let X : Phase → ℝ := fun w =>
    ∫ u in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
        (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖ ∂volume
  have hX_nonneg : ∀ w, 0 ≤ X w := by
    intro w
    exact intervalIntegral.integral_nonneg hhpos.le
      (fun u _ => norm_nonneg _)
  let Ssum : Phase → ℝ := fun w => ∑ k ∈ Finset.range (K + 1), ak k * Jk k w
  let Wsum : ℝ := ∑ k ∈ Finset.range (K + 1), ak k * (rk k) ^ 2
  have hWsum_le : Wsum ≤ (K : ℝ) + 1 := by
    have hWsum_eq : Wsum = ∑ k ∈ Finset.range (K + 1),
        (lval * (2 : ℝ) ^ k) ^ (-α) *
          (min (lval * (2 : ℝ) ^ k) 1) ^ 2 := by
      dsimp only [Wsum, ak, rk]
    rw [hWsum_eq]
    exact hWsum0
  have hWsum_nonneg : 0 ≤ Wsum := by
    dsimp only [Wsum]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hak_nonneg k) (sq_nonneg _)
  have hX_le : ∀ w : Phase,
      X w ≤ Cq * (signH row N + 4 * Ssum w) := by
    intro w
    let maj : ℝ → ℝ := fun u =>
      Cq * (1 + 4 * ∑ k ∈ Finset.range (K + 1),
        ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
    have hmaj_int : IntervalIntegrable maj volume 0 (signH row N) := by
      have hsum_int : IntervalIntegrable (fun u : ℝ =>
          ∑ k ∈ Finset.range (K + 1),
            ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          volume 0 (signH row N) := by
        have hsumii := IntervalIntegrable.sum (s := Finset.range (K + 1))
          (f := fun k u => ak k *
            (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          (μ := volume) (a := 0) (b := signH row N) (fun k _ =>
            (hJk_int k w).const_mul (ak k))
        convert hsumii using 1
        funext u
        rw [Finset.sum_apply]
      have h1 : IntervalIntegrable (fun u : ℝ =>
          1 + 4 * ∑ k ∈ Finset.range (K + 1),
            ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          volume 0 (signH row N) :=
        intervalIntegrable_const.add (hsum_int.const_mul (4 : ℝ))
      exact h1.const_mul Cq
    have hbound_ae : ∀ᵐ u : ℝ ∂volume, u ∈ Set.Ioc 0 (signH row N) →
        ‖(‖predictionQ α χ row N lval
          (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
          (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖ : ℝ)‖ ≤ maj u := by
      refine Eventually.of_forall fun u hu => ?_
      have hSu : s + u ∈ profileTimeInterval T := by
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hu.1, hu.2]
      have hclamp : s2clamp T (s + u) = s + u := s2clamp_of_mem hSu
      have hQ := hCq_use
        (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
        (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))
      have hnormY : 0 ≤ ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖ :=
        norm_nonneg _
      have hdy := hdyad _ hnormY
      have hsum_congr : (∑ k ∈ Finset.range (K + 1),
          ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w) =
          ∑ k ∈ Finset.range (K + 1),
            (lval * (2 : ℝ) ^ k) ^ (-α) *
              (if ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖ ≤
                min (lval * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [ak, rk]
        congr 1
        by_cases hc : ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖ ≤
            min (lval * (2 : ℝ) ^ k) 1
        · have hmem : w ∈ s2VisSet T Φ s (min (lval * (2 : ℝ) ^ k) 1) w' u := by
            simp only [s2VisSet, hclamp, mem_ofPred_eq]
            exact hc
          rw [if_pos hc, Set.indicator_of_mem hmem]
        · have hmem : w ∉ s2VisSet T Φ s (min (lval * (2 : ℝ) ^ k) 1) w' u := by
            simp only [s2VisSet, hclamp, mem_ofPred_eq]
            exact hc
          rw [if_neg hc, Set.indicator_of_notMem hmem]
      dsimp only [maj]
      calc ‖(‖predictionQ α χ row N lval
            (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
            (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖ : ℝ)‖
          = ‖predictionQ α χ row N lval
              (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
              (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        _ ≤ Cq * (max lval
              ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖) ^ (-α) := hQ
        _ ≤ Cq * (1 + 4 * ∑ k ∈ Finset.range (K + 1),
              (lval * (2 : ℝ) ^ k) ^ (-α) *
                (if ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖ ≤
                  min (lval * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left hdy hCq0
        _ = Cq * (1 + 4 * ∑ k ∈ Finset.range (K + 1),
              ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w) := by
            rw [hsum_congr]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hhpos.le hbound_ae hmaj_int
    have hXeq : ‖X w‖ = X w := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX_nonneg w)]
    rw [hXeq] at hnorm
    have hmaj_eval : (∫ u in (0 : ℝ)..(signH row N), maj u ∂volume)
        = Cq * (signH row N + 4 * Ssum w) := by
      dsimp only [maj]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsum_int : IntervalIntegrable (fun u : ℝ =>
          ∑ k ∈ Finset.range (K + 1),
            ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          volume 0 (signH row N) := by
        have hsumii := IntervalIntegrable.sum (s := Finset.range (K + 1))
          (f := fun k u => ak k *
            (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          (μ := volume) (a := 0) (b := signH row N) (fun k _ =>
            (hJk_int k w).const_mul (ak k))
        convert hsumii using 1
        funext u
        rw [Finset.sum_apply]
      rw [intervalIntegral.integral_add intervalIntegrable_const (hsum_int.const_mul (4 : ℝ))]
      rw [intervalIntegral.integral_const_mul]
      have hone : (∫ _ in (0 : ℝ)..(signH row N), (1 : ℝ) ∂volume) = signH row N := by
        rw [intervalIntegral.integral_const]
        simp
      rw [hone]
      have hsum_eval : (∫ u in (0 : ℝ)..(signH row N),
            ∑ k ∈ Finset.range (K + 1),
              ak k * (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w ∂volume)
          = ∑ k ∈ Finset.range (K + 1), ak k * Jk k w := by
        rw [intervalIntegral.integral_finsetSum (s := Finset.range (K + 1))
          (f := fun k u => ak k *
            (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
          (μ := volume) (a := 0) (b := signH row N) (fun k _ =>
            (hJk_int k w).const_mul (ak k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]
      rw [hsum_eval]
    rw [hmaj_eval] at hnorm
    exact hnorm
  -- weighted Cauchy-Schwarz for Ssum
  let Rsum : Phase → ℝ := fun w => ∑ k ∈ Finset.range (K + 1),
    ak k / (rk k) ^ 2 * (Jk k w) ^ 2
  have hCS : ∀ w, (Ssum w) ^ 2 ≤ Wsum * Rsum w := by
    intro w
    exact s2_weighted_sum_sq_le (Finset.range (K + 1)) ak rk (Jk · w)
      (fun k _ => hak_nonneg k) (fun k _ => hrk_pos k)
  -- measurability of X
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (signH row N))
  let Qpair : Pos × Pos → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hQpair_cont : Continuous Qpair := continuous_predictionQ hχ row N lval
  have hPhaseCont : Continuous (fun q : ℝ × Phase =>
      Φ (s2clamp T (s + q.1)) 0 q.2) := s2Phase_clamp_continuous hframe hT s
  have hPhaseWcont : Continuous (fun q : ℝ × Phase =>
      Φ (s2clamp T (s + q.1)) 0 w') := by
    have hmap : Continuous (fun q : ℝ × Phase => (q.1, w')) := by fun_prop
    exact hPhaseCont.comp hmap
  let Yclamp : ℝ × Phase → Pos := fun q =>
    position (Φ (s2clamp T (s + q.1)) 0 q.2) -
      position (Φ (s2clamp T (s + q.1)) 0 w')
  let Wclamp : ℝ × Phase → Pos := fun q =>
    velocity (Φ (s2clamp T (s + q.1)) 0 q.2) -
      velocity (Φ (s2clamp T (s + q.1)) 0 w')
  have hYclamp_cont : Continuous Yclamp := by
    refine Continuous.sub ?_ ?_
    · exact continuous_fst.comp hPhaseCont
    · exact continuous_fst.comp hPhaseWcont
  have hWclamp_cont : Continuous Wclamp := by
    refine Continuous.sub ?_ ?_
    · exact continuous_snd.comp hPhaseCont
    · exact continuous_snd.comp hPhaseWcont
  have hQclamp_cont : Continuous (fun q : ℝ × Phase => Qpair (Yclamp q, Wclamp q)) :=
    hQpair_cont.comp (hYclamp_cont.prodMk hWclamp_cont)
  have hQclamp_meas : Measurable (fun q : ℝ × Phase => Qpair (Yclamp q, Wclamp q)) :=
    hQclamp_cont.measurable
  have hQclamp_int_meas : Measurable (fun q : ℝ × Phase =>
      ‖Qpair (Yclamp q, Wclamp q)‖) := hQclamp_meas.norm
  have hXmeas_strong : StronglyMeasurable (fun w : Phase =>
      ∫ u : ℝ, ‖Qpair (Yclamp (u, w), Wclamp (u, w))‖ ∂ρ) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' (μ := ρ)
      hQclamp_int_meas.stronglyMeasurable
  have hXmeas_eq : X = fun w : Phase =>
      ∫ u : ℝ, ‖Qpair (Yclamp (u, w), Wclamp (u, w))‖ ∂ρ := by
    funext w
    dsimp only [X]
    rw [intervalIntegral.integral_of_le (μ := volume) hhpos.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hSu : s + u ∈ profileTimeInterval T := by
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hu.1, hu.2]
    have hclamp : s2clamp T (s + u) = s + u := s2clamp_of_mem hSu
    simp only [Qpair, Yclamp, Wclamp, hclamp]
  have hXmeas : AEStronglyMeasurable X (vlasovMeasure f 0) := by
    rw [hXmeas_eq]
    exact hXmeas_strong.aestronglyMeasurable
  have hXsq_meas : AEStronglyMeasurable (fun w : Phase => X w ^ 2)
      (vlasovMeasure f 0) := hXmeas.pow 2
  -- upper bound on X
  have hX_bound : ∀ w : Phase, X w ≤ Cq * signH row N * lval ^ (-α) := by
    intro w
    have hmaj_int : IntervalIntegrable (fun _ : ℝ => Cq * lval ^ (-α))
        volume 0 (signH row N) := intervalIntegrable_const
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun u : ℝ => ‖predictionQ α χ row N lval
        (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
        (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖)
      (g := fun _ : ℝ => Cq * lval ^ (-α)) hhpos.le
      (Eventually.of_forall fun u _ => ?_) hmaj_int
    · have hXeq : ‖X w‖ = X w := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX_nonneg w)]
      rw [hXeq] at hnorm
      rw [intervalIntegral.integral_const] at hnorm
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hnorm
    · have hQ := hCq_use
        (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
        (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))
      have hpow : (max lval
          ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖) ^ (-α) ≤
          lval ^ (-α) := by
        have hmaxpos : 0 < max lval
            ‖position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w')‖ :=
          lt_of_lt_of_le hlpos (le_max_left _ _)
        exact Real.rpow_le_rpow_of_nonpos hlpos (le_max_left _ _) (by linarith : -α ≤ 0)
      have hQle : ‖predictionQ α χ row N lval
          (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
          (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖ ≤
          Cq * lval ^ (-α) :=
        hQ.trans (mul_le_mul_of_nonneg_left hpow hCq0)
      simpa using hQle
  have hXsq_int : Integrable (fun w : Phase => X w ^ 2) (vlasovMeasure f 0) := by
    have hCnonneg : 0 ≤ Cq * signH row N * lval ^ (-α) := by
      have hlpow : 0 ≤ lval ^ (-α) := Real.rpow_nonneg hlpos.le _
      positivity
    refine Integrable.of_bound hXsq_meas ((Cq * signH row N * lval ^ (-α)) ^ 2) ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hX_nonneg w
    have h2 := hX_bound w
    nlinarith [pow_le_pow_left₀ h1 h2 2, hCnonneg]
  -- descending/integrability of the RHS
  have hJk_le_h : ∀ k w, Jk k w ≤ signH row N := by
    intro k w
    have hmono := intervalIntegral.integral_mono_on hhpos.le (hJk_int k w)
      intervalIntegrable_const (f := fun u : ℝ =>
        (s2VisSet T Φ s (rk k) w' u).indicator (fun _ => (1 : ℝ)) w)
      (g := fun _ : ℝ => (1 : ℝ)) (by
        intro u _; by_cases hw : w ∈ s2VisSet T Φ s (rk k) w' u <;>
          simp [Set.indicator, hw])
    rw [intervalIntegral.integral_const] at hmono
    simpa [Jk, smul_eq_mul] using hmono
  have hJk_sq_int : ∀ k ∈ Finset.range (K + 1),
      Integrable (fun w : Phase => (Jk k w) ^ 2) (vlasovMeasure f 0) := by
    intro k _
    refine Integrable.of_bound ((hJk_meas k).pow 2) (signH row N ^ 2) ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hJk_nonneg k w) (hJk_le_h k w) 2
  have hRsum_meas : AEStronglyMeasurable Rsum (vlasovMeasure f 0) := by
    have hsum := Finset.aestronglyMeasurable_sum (μ := vlasovMeasure f 0)
      (f := fun k w => ak k / (rk k) ^ 2 * (Jk k w) ^ 2)
      (Finset.range (K + 1)) (fun k _ =>
        (hJk_meas k).pow 2 |>.const_mul (ak k / (rk k) ^ 2))
    dsimp only [Rsum]
    convert hsum using 1
    funext w
    rw [Finset.sum_apply]
  let h : ℝ := signH row N
  let Rfun : Phase → ℝ := fun w => 2 * Cq ^ 2 * h + 32 * Cq ^ 2 * Wsum * Rsum w
  have hRfun_meas : AEStronglyMeasurable Rfun (vlasovMeasure f 0) := by
    dsimp only [Rfun]
    exact (hRsum_meas.const_mul _).const_add _
  have hRsum_nonneg : ∀ w, 0 ≤ Rsum w := by
    intro w
    dsimp only [Rsum]
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg (hak_nonneg k) (sq_nonneg _)) (sq_nonneg _)
  have hJk_nonneg_all : ∀ k w, 0 ≤ Jk k w := hJk_nonneg
  have hWsum_sq_le : Wsum ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by
    have hKnn : 0 ≤ (K : ℝ) + 1 := by positivity
    exact pow_le_pow_left₀ hWsum_nonneg hWsum_le 2
  have hRsum_int : Integrable Rsum (vlasovMeasure f 0) := by
    -- bounded by `h^2 * sum ak/rk^2`
    let Bsum : ℝ := ∑ k ∈ Finset.range (K + 1), ak k / (rk k) ^ 2
    have hBsum0 : 0 ≤ Bsum := by
      dsimp only [Bsum]
      exact Finset.sum_nonneg fun k _ =>
        div_nonneg (hak_nonneg k) (sq_nonneg _)
    have hRbound : ∀ w : Phase, ‖Rsum w‖ ≤ h ^ 2 * Bsum := by
      intro w
      rw [Real.norm_eq_abs, abs_of_nonneg (hRsum_nonneg w)]
      dsimp only [Rsum, Bsum]
      calc ∑ k ∈ Finset.range (K + 1),
            ak k / (rk k) ^ 2 * (Jk k w) ^ 2
          ≤ ∑ k ∈ Finset.range (K + 1),
              ak k / (rk k) ^ 2 * h ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : 0 ≤ ak k / (rk k) ^ 2 :=
              div_nonneg (hak_nonneg k) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hJk_nonneg k w) (hJk_le_h k w) 2) h1
        _ = h ^ 2 * ∑ k ∈ Finset.range (K + 1), ak k / (rk k) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    refine Integrable.of_bound hRsum_meas (h ^ 2 * Bsum) (Eventually.of_forall hRbound)
  have hRfun_int : Integrable Rfun (vlasovMeasure f 0) := by
    dsimp only [Rfun]
    exact (integrable_const _).add (hRsum_int.const_mul _)
  -- pointwise square bound
  have hsq_point : ∀ w : Phase,
      X w ^ 2 ≤ 2 * Cq ^ 2 * h + 32 * Cq ^ 2 * Wsum * Rsum w := by
    intro w
    have h1 := hX_le w
    have hSnn : 0 ≤ Ssum w := by
      dsimp only [Ssum]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hak_nonneg k) (hJk_nonneg k w)
    have hsq1 := pow_le_pow_left₀ (hX_nonneg w) h1 2
    have hquad : (h + 4 * Ssum w) ^ 2 ≤ 2 * h ^ 2 + 2 * (4 * Ssum w) ^ 2 := by
      nlinarith [sq_nonneg (h - 4 * Ssum w)]
    have hhh : h ^ 2 ≤ h := by
      dsimp only [h]
      nlinarith [hhpos, hh1]
    have hCSw := hCS w
    calc X w ^ 2 ≤ (Cq * (h + 4 * Ssum w)) ^ 2 := by simpa [h] using hsq1
      _ = Cq ^ 2 * (h + 4 * Ssum w) ^ 2 := by ring
      _ ≤ Cq ^ 2 * (2 * h ^ 2 + 2 * (4 * Ssum w) ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg Cq)
      _ = Cq ^ 2 * (2 * h ^ 2 + 32 * (Ssum w) ^ 2) := by ring
      _ ≤ Cq ^ 2 * (2 * h + 32 * Wsum * Rsum w) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Cq)
          nlinarith [hhh, hCSw, hWsum_nonneg, hSnn]
      _ = 2 * Cq ^ 2 * h + 32 * Cq ^ 2 * Wsum * Rsum w := by ring
  have hmono_int : (∫ w : Phase, X w ^ 2 ∂(vlasovMeasure f 0))
      ≤ ∫ w : Phase, Rfun w ∂(vlasovMeasure f 0) := by
    exact integral_mono_ae hXsq_int hRfun_int (Eventually.of_forall hsq_point)
  -- evaluate the RHS integral
  have hconst_int : (∫ _w : Phase, (2 * Cq ^ 2 * h : ℝ) ∂(vlasovMeasure f 0))
      = 2 * Cq ^ 2 * h := by
    rw [integral_const]
    simp
  have hsum_int_eq : (∫ w : Phase, Rsum w ∂(vlasovMeasure f 0))
      ≤ 3 * Cvis * h * Wsum := by
    dsimp only [Rsum]
    rw [integral_finsetSum (Finset.range (K + 1))
      (fun k hk => (hJk_sq_int k hk).const_mul (ak k / (rk k) ^ 2))]
    have hcongr : (∑ k ∈ Finset.range (K + 1),
        ∫ w : Phase, ak k / (rk k) ^ 2 * (Jk k w) ^ 2 ∂(vlasovMeasure f 0))
        = ∑ k ∈ Finset.range (K + 1),
          ak k / (rk k) ^ 2 * (∫ w : Phase, (Jk k w) ^ 2 ∂(vlasovMeasure f 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
    rw [hcongr]
    calc (∑ k ∈ Finset.range (K + 1),
          ak k / (rk k) ^ 2 * (∫ w : Phase, (Jk k w) ^ 2 ∂(vlasovMeasure f 0)))
        ≤ ∑ k ∈ Finset.range (K + 1),
            ak k / (rk k) ^ 2 * (3 * Cvis * h * (rk k) ^ 4) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := hJk_occ k hk
          exact mul_le_mul_of_nonneg_left (by simpa [h] using h1)
            (div_nonneg (hak_nonneg k) (sq_nonneg _))
      _ = 3 * Cvis * h * Wsum := by
          have hterm : ∀ k ∈ Finset.range (K + 1),
              ak k / (rk k) ^ 2 * (3 * Cvis * h * (rk k) ^ 4) =
                3 * Cvis * h * (ak k * (rk k) ^ 2) := by
            intro k _
            have hrne : rk k ≠ 0 := (hrk_pos k).ne'
            field_simp [hrne]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hRfun_eval : (∫ w : Phase, Rfun w ∂(vlasovMeasure f 0))
      ≤ 2 * Cq ^ 2 * h + 96 * Cq ^ 2 * Cvis * h * Wsum ^ 2 := by
    dsimp only [Rfun]
    rw [integral_add (integrable_const _) (hRsum_int.const_mul _),
      hconst_int, integral_const_mul]
    have hcoef : 0 ≤ 32 * Cq ^ 2 * Wsum := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum_int_eq hcoef
    nlinarith [h1]
  calc (∫ w : Phase, (∫ u in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
          (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖
          ∂(volume : Measure ℝ)) ^ 2 ∂(vlasovMeasure f 0))
      = ∫ w : Phase, X w ^ 2 ∂(vlasovMeasure f 0) := rfl
    _ ≤ ∫ w : Phase, Rfun w ∂(vlasovMeasure f 0) := hmono_int
    _ ≤ 2 * Cq ^ 2 * h + 96 * Cq ^ 2 * Cvis * h * Wsum ^ 2 := hRfun_eval
    _ = (2 * Cq ^ 2 + 96 * Cq ^ 2 * Cvis * Wsum ^ 2) * h := by ring
    _ ≤ (2 * Cq ^ 2 + 96 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2) * h := by
        have h1 : 96 * Cq ^ 2 * Cvis * Wsum ^ 2 ≤
            96 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2 := by
          have hc : 0 ≤ 96 * Cq ^ 2 * Cvis := by positivity
          exact mul_le_mul_of_nonneg_left hWsum_sq_le hc
        have h2 : 2 * Cq ^ 2 + 96 * Cq ^ 2 * Cvis * Wsum ^ 2 ≤
            2 * Cq ^ 2 + 96 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2 := by linarith
        exact mul_le_mul_of_nonneg_right h2 hhpos.le
    _ ≤ (2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2) * h := by
        have hKnn : 0 ≤ ((K : ℝ) + 1) ^ 2 := sq_nonneg _
        have hle : 96 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2 ≤
            384 * Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2 := by
          have hbase : 0 ≤ Cq ^ 2 * Cvis * ((K : ℝ) + 1) ^ 2 := by positivity
          nlinarith [hbase]
        exact mul_le_mul_of_nonneg_right (by linarith) hhpos.le
    _ = (2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis *
          (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2) *
          signH row N := by
        dsimp only [h, K]



end RieszChaos.ProofsB
