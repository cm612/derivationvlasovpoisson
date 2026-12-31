module

public import RieszChaos.ProofsB.S3.MixGoodTime

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-- Conditional mean (3) before `eq:caps` for a general sampling law `f`
transported from time zero along a flat-profile flow. -/
theorem mix_Q_time_sq_general
    {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T g Φ) (hT : 0 < T)
    {law : ℕ → ℝ → Phase → ℝ}
    (hprob0 : ∀ N : ℕ, 1 ≤ N → IsProbabilityMeasure (vlasovMeasure (law N) 0))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α)
    (hvis : ∃ Cvis : ℝ, 0 ≤ Cvis ∧ ∃ u0 : ℝ, 0 < u0 ∧ u0 ≤ 1 ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ rt ∈ profileTimeInterval T, ∀ rt' ∈ profileTimeInterval T,
        |rt' - rt| ≤ u0 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure (law N) 0).real {z : Phase |
              ‖position (Φ rt 0 z) - position (Φ rt 0 z')‖ ≤ a ∧
              ‖position (Φ rt' 0 z) - position (Φ rt' 0 z')‖ ≤ a} ≤
            Cvis * ProofsB.visitBound a |rt' - rt|) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ w' : Phase,
        ∫ w : Phase,
            (∫ u in (0 : ℝ)..(signH row N),
                ‖predictionQ α χ row N lval
                  (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
                  (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖
              ∂(volume : Measure ℝ)) ^ 2
          ∂(vlasovMeasure (law N) 0)
          ≤ C * (N : ℝ) ^ η * signH row N := by
  intro η hη
  obtain ⟨Cq, hCq0, hCq⟩ := s2_predictionQ_max_bound hα hχ hrow
  obtain ⟨Cvis, hCvis0, u0, hu0pos, hu0le1, hvis⟩ := hvis
  let η2 : ℝ := η / 2
  have hη2 : 0 < η2 := by positivity
  let Clog0 : ℝ := 1 / Real.log 2 + 2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hClog0_nonneg : 0 ≤ Clog0 := by
    dsimp only [Clog0]
    positivity
  let Clog : ℝ := Clog0 * (1 + 1 / η2)
  have hClog_nonneg : 0 ≤ Clog := by positivity
  let C : ℝ := 2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis * Clog ^ 2
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, signH row N ≤ u0 := by
    have ht := s2_signH_tendsto_zero hrow
    have hev : ∀ᶠ N : ℕ in atTop, signH row N < u0 :=
      ht.eventually (Iio_mem_nhds hu0pos)
    filter_upwards [hev] with N hN
    exact hN.le
  filter_upwards [eventually_ge_atTop 2, hsmall] with N hN hsign
  intro lval hlval s hs hs' w'
  have hN1 : 1 ≤ N := by omega
  haveI hprobN : IsProbabilityMeasure (vlasovMeasure (law N) 0) := hprob0 N hN1
  have hfixed := mix_time_sq_fixed hframe hT hχ hrow hα hd2 hN hCq0
    (hCq := fun Y W => hCq (lval := signB row N) hN (Or.inl rfl) Y W)
    (hCq' := fun Y W => hCq (lval := signBPrime row N) hN (Or.inr rfl) Y W)
    hCvis0 hu0pos hu0le1 (hvis N hN1) hlval hs hs' hsign w'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hl1 : lval ≤ 1 := le_trans hlh.le (s2_signH_le_one hrow hN1)
  have hlog_inv_le : Real.log (1 / lval) ≤ Real.log (N : ℝ) :=
    s2_log_inv_radius_le hrow hN1 hlval
  have hloginv_nn : 0 ≤ Real.log (1 / lval) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hlpos]
    linarith
  have hx0 : 0 ≤ Real.log (1 / lval) / Real.log 2 := div_nonneg hloginv_nn hlog2pos.le
  have hKlt : ((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) <
      Real.log (1 / lval) / Real.log 2 + 1 := Nat.ceil_lt_add_one hx0
  have hK1 : ((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1 ≤
      Clog0 * (1 + Real.log (1 / lval)) := by
    dsimp only [Clog0]
    have hinvlog : 0 < 1 / Real.log 2 := by positivity
    have hdiv_eq : Real.log (1 / lval) / Real.log 2 =
        (1 / Real.log 2) * Real.log (1 / lval) := by ring
    have hnonneg_mul : 0 ≤ (1 / Real.log 2 + 2) * Real.log (1 / lval) := by positivity
    have hstep : Real.log (1 / lval) / Real.log 2 + 2 ≤
        (1 / Real.log 2 + 2) * (1 + Real.log (1 / lval)) := by
      rw [hdiv_eq, mul_add, mul_one]
      linarith [hnonneg_mul, hloginv_nn]
    linarith [hKlt, hstep]
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ η2 / η2 :=
    Real.log_natCast_le_rpow_div N hη2
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ η2 :=
    Real.one_le_rpow (by exact_mod_cast hN1) hη2.le
  have h1log : 1 + Real.log (1 / lval) ≤ (1 + 1 / η2) * (N : ℝ) ^ η2 := by
    have hlogNle2 : Real.log (1 / lval) ≤ (N : ℝ) ^ η2 / η2 := hlog_inv_le.trans hlogN_le
    have hlog_mul : Real.log (1 / lval) ≤ (N : ℝ) ^ η2 * (1 / η2) := by
      calc Real.log (1 / lval) ≤ (N : ℝ) ^ η2 / η2 := hlogNle2
        _ = (N : ℝ) ^ η2 * (1 / η2) := by rw [div_eq_mul_inv, one_div]
    have hexp : (1 + 1 / η2) * (N : ℝ) ^ η2 =
        (N : ℝ) ^ η2 + (1 / η2) * (N : ℝ) ^ η2 := by ring
    rw [hexp]
    nlinarith [hlog_mul, hNpow_ge1, hη2]
  have hK_bound : ((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1 ≤
      Clog * (N : ℝ) ^ η2 := by
    calc ((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1
        ≤ Clog0 * (1 + Real.log (1 / lval)) := hK1
      _ ≤ Clog0 * ((1 + 1 / η2) * (N : ℝ) ^ η2) :=
          mul_le_mul_of_nonneg_left h1log hClog0_nonneg
      _ = Clog * (N : ℝ) ^ η2 := by
          dsimp only [Clog]
          ring
  have hKsq_bound : (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2
      ≤ Clog ^ 2 * (N : ℝ) ^ η := by
    have hnonnegK : (0 : ℝ) ≤
        ((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1 := by positivity
    have h1 := pow_le_pow_left₀ hnonnegK hK_bound 2
    calc (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2
        ≤ (Clog * (N : ℝ) ^ η2) ^ 2 := h1
      _ = Clog ^ 2 * ((N : ℝ) ^ η2) ^ 2 := by ring
      _ = Clog ^ 2 * (N : ℝ) ^ η := by
          congr 1
          rw [sq, ← Real.rpow_add hNpos]
          congr 1
          dsimp only [η2]
          ring
  have hcoef_le : 2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis *
        (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2
      ≤ C * (N : ℝ) ^ η := by
    have hA_nonneg : 0 ≤ 384 * Cq ^ 2 * Cvis := by positivity
    have hmul := mul_le_mul_of_nonneg_left hKsq_bound hA_nonneg
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ η :=
      Real.one_le_rpow (by exact_mod_cast hN1) hη.le
    dsimp only [C]
    have hClog2_nonneg : 0 ≤ Clog ^ 2 := sq_nonneg _
    have hCq2_nonneg : 0 ≤ 2 * Cq ^ 2 := by positivity
    nlinarith [hmul, hNpow1, hCq2_nonneg, hA_nonneg, hClog2_nonneg]
  calc (∫ w : Phase, (∫ u in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
          (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖
          ∂(volume : Measure ℝ)) ^ 2 ∂(vlasovMeasure (law N) 0))
      ≤ (2 * Cq ^ 2 + 384 * Cq ^ 2 * Cvis *
          (((Nat.ceil (Real.log (1 / lval) / Real.log 2) : ℕ) : ℝ) + 1) ^ 2) *
          signH row N := hfixed
    _ ≤ (C * (N : ℝ) ^ η) * signH row N :=
        mul_le_mul_of_nonneg_right hcoef_le (s2_signH_pos row hN1).le
    _ = C * (N : ℝ) ^ η * signH row N := by ring

end RieszChaos.ProofsB
