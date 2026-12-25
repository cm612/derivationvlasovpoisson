module

public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.KernelHSNormFubini

/-!
# Short-interval Hilbert–Schmidt bound for the regularised generator

This module closes the short-time part of the regularised `eq:U` estimate:
for `a ≤ b` in `[0,T0]` with `L (b-a)^2 ≤ 1`, the operator interval integral
`∫_a^b T^d_N(r) dr` is Hilbert–Schmidt with norm `O(√ℓ_N)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

/-! ## Converting the short-interval logarithmic bound -/

lemma log_cutoff_ratio_le {σ : ℝ} (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    {T0 : ℝ} (hT0 : 0 < T0) {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T0) :
    Real.log ((softCutoffScale σ N + h) / softCutoffScale σ N) ≤
      (1 + T0) * (1 + softLogScale σ N) := by
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 hN
  have hdh_pos : 0 < d + h := by linarith
  have hratio_pos : 0 < (d + h) / d := div_pos hdh_pos hd0
  have hnum_le : d + h ≤ 1 + T0 := by linarith
  have hdiv_le : (d + h) / d ≤ (1 + T0) / d :=
    div_le_div_of_nonneg_right hnum_le hd0.le
  have hlog_le := Real.log_le_log hratio_pos hdiv_le
  have h1T0pos : 0 < 1 + T0 := by linarith
  have hlog_split : Real.log ((1 + T0) / d) =
      Real.log (1 + T0) + softLogScale σ N := by
    have h1dpos : 0 < 1 / d := one_div_pos.mpr hd0
    rw [show (1 + T0) / d = (1 + T0) * (1 / d) by ring]
    rw [Real.log_mul h1T0pos.ne' h1dpos.ne']
    rfl
  have hlog_leT0 : Real.log (1 + T0) ≤ T0 := by
    have hTge : -1 < T0 := by linarith
    simpa [add_comm] using Real.log_one_add_le_self (x := T0) hTge
  have hℓ0 : 0 ≤ softLogScale σ N := (softLogScale_pos hσ0 hN).le
  have hfinal : T0 + softLogScale σ N ≤ (1 + T0) * (1 + softLogScale σ N) := by
    nlinarith [hT0.le, hℓ0]
  calc Real.log ((softCutoffScale σ N + h) / softCutoffScale σ N)
      = Real.log ((d + h) / d) := by rw [hddef]
    _ ≤ Real.log ((1 + T0) / d) := hlog_le
    _ = Real.log (1 + T0) + softLogScale σ N := hlog_split
    _ ≤ T0 + softLogScale σ N := by linarith [hlog_leT0]
    _ ≤ (1 + T0) * (1 + softLogScale σ N) := hfinal

set_option maxHeartbeats 790000 in
lemma regPulled_timeIntegrated_hs_bound_short_log
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {K0 : ℝ} (hK00 : 0 ≤ K0)
    (hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        K0 / (softCutoffScale σ N + |r - r'|))
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    (hEbound : ∀ r ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ (softCutoffScale σ N) f r x‖ ≤ CE)
    (Td : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTdRep : ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td r))
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b)
    (hshort : L * (b - a) ^ 2 ≤ 1) :
    ∃ h : IsHilbertSchmidt (∫ r in a..b, Td r),
      hsNorm (∫ r in a..b, Td r) h ≤
        (Real.sqrt (2 * K0 * T0 * (1 + T0)) + B * CE * T0) *
          Real.sqrt (1 + softLogScale σ N) := by
  obtain ⟨hHS, hbound⟩ :=
    regPulled_timeIntegrated_hs_bound_short (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
      hbase hframe hT0 hχ hσ0 hN L hL0 hTaylor hK00 hCross hB0 hCE0 hBscore hEbound
      Td hTdRep ha0 hbT hab hshort
  refine ⟨hHS, ?_⟩
  set d := softCutoffScale σ N with hddef
  set q := b - a with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; exact sub_nonneg.mpr hab
  have hqT : q ≤ T0 := by rw [hqdef]; linarith
  have hlog0 : 0 ≤ Real.log ((d + q) / d) := by
    apply Real.log_nonneg
    rw [one_le_div]
    · linarith
    · exact softCutoffScale_pos (by omega)
  have hlog_bound := log_cutoff_ratio_le (T0 := T0) hσ0 hN hT0 hq0 hqT
  have hℓpos : 0 < softLogScale σ N := softLogScale_pos hσ0 hN
  have h1ℓpos : 0 ≤ 1 + softLogScale σ N := by linarith
  have hq_mul : q * Real.log ((d + q) / d) ≤
      T0 * ((1 + T0) * (1 + softLogScale σ N)) :=
    mul_le_mul hqT hlog_bound hlog0 (le_trans hq0 hqT)
  have hA0 : 0 ≤ 2 * K0 * T0 * (1 + T0) := by positivity
  have hsqrt_arg : K0 * (2 * q * Real.log ((d + q) / d)) ≤
      (2 * K0 * T0 * (1 + T0)) * (1 + softLogScale σ N) := by
    have h2K00 : 0 ≤ 2 * K0 := by positivity
    have h := mul_le_mul_of_nonneg_left hq_mul h2K00
    nlinarith [h]
  have hA_sqrt : Real.sqrt (K0 * (2 * q * Real.log ((d + q) / d))) ≤
      Real.sqrt (2 * K0 * T0 * (1 + T0)) * Real.sqrt (1 + softLogScale σ N) := by
    calc Real.sqrt (K0 * (2 * q * Real.log ((d + q) / d)))
        ≤ Real.sqrt ((2 * K0 * T0 * (1 + T0)) * (1 + softLogScale σ N)) :=
          Real.sqrt_le_sqrt hsqrt_arg
      _ = Real.sqrt (2 * K0 * T0 * (1 + T0)) * Real.sqrt (1 + softLogScale σ N) :=
          Real.sqrt_mul hA0 _
  have hsqrt1 : 1 ≤ Real.sqrt (1 + softLogScale σ N) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    norm_num
    linarith
  have hBC0 : 0 ≤ B * CE := mul_nonneg hB0 hCE0
  have hBCT0 : 0 ≤ B * CE * T0 := mul_nonneg hBC0 hT0.le
  have hB_term : B * CE * q ≤ B * CE * T0 * Real.sqrt (1 + softLogScale σ N) := by
    have hqle : B * CE * q ≤ B * CE * T0 := mul_le_mul_of_nonneg_left hqT hBC0
    have hle := mul_le_mul_of_nonneg_left hsqrt1 hBCT0
    simpa [mul_assoc] using hqle.trans (by simpa [mul_assoc] using hle)
  have hbound' : Real.sqrt (K0 * (2 * q * Real.log ((d + q) / d))) + B * CE * q ≤
      (Real.sqrt (2 * K0 * T0 * (1 + T0)) + B * CE * T0) *
        Real.sqrt (1 + softLogScale σ N) := by
    calc Real.sqrt (K0 * (2 * q * Real.log ((d + q) / d))) + B * CE * q
        ≤ (Real.sqrt (2 * K0 * T0 * (1 + T0)) * Real.sqrt (1 + softLogScale σ N) +
            B * CE * T0 * Real.sqrt (1 + softLogScale σ N)) := add_le_add hA_sqrt hB_term
      _ = (Real.sqrt (2 * K0 * T0 * (1 + T0)) + B * CE * T0) *
            Real.sqrt (1 + softLogScale σ N) := by ring
  exact hbound.trans hbound'

/-! ## Partitioning an arbitrary interval into short pieces -/

set_option maxHeartbeats 600000 in
lemma hsNorm_intervalIntegral_le_of_short
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T0 δ B : ℝ} {Td : ℝ → (E →L[ℝ] E)}
    (hTd_cont : ContinuousOn Td (softTimeInterval T0))
    (hδ : 0 < δ)
    (hshort : ∀ a b : ℝ, 0 ≤ a → b ≤ T0 → a ≤ b → b - a ≤ δ →
      ∃ h : IsHilbertSchmidt (∫ r in a..b, Td r),
        hsNorm (∫ r in a..b, Td r) h ≤ B)
    (n : ℕ) :
    ∀ u v : ℝ, 0 ≤ u → v ≤ T0 → u ≤ v → v - u ≤ (n : ℝ) * δ →
      ∃ h : IsHilbertSchmidt (∫ r in u..v, Td r),
        hsNorm (∫ r in u..v, Td r) h ≤ (n : ℝ) * B := by
  induction n with
  | zero =>
      intro u v hu hv huv hlen
      have hlen0 : v - u ≤ 0 := by simpa using hlen
      have hvu : v = u := by linarith
      subst v
      rw [intervalIntegral.integral_same]
      refine ⟨isHilbertSchmidt_zero, ?_⟩
      rw [hsNorm_zero]
      simp
  | succ n ih =>
      intro u v hu hv huv hlen
      set w : ℝ := min v (u + δ) with hwdef
      have huw : u ≤ w := by
        rw [hwdef]
        exact le_min huv (by linarith)
      have hwv : w ≤ v := by
        rw [hwdef]
        exact min_le_left _ _
      have hwT0 : w ≤ T0 := le_trans hwv hv
      have hw_minus : w - u ≤ δ := by
        have hw_le : w ≤ u + δ := by
          rw [hwdef]
          exact min_le_right _ _
        linarith
      have hcast : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by
        push_cast
        ring
      have hlen' : v - u ≤ (n : ℝ) * δ + δ := by
        rwa [hcast] at hlen
      have hvw_n : v - w ≤ (n : ℝ) * δ := by
        rcases le_total v (u + δ) with hcase | hcase
        · have hwv_eq : w = v := min_eq_left hcase
          rw [hwv_eq]
          have hn0 : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
          simpa using hn0
        · have hw_eq : w = u + δ := min_eq_right hcase
          rw [hw_eq]
          linarith
      obtain ⟨h1, hb1⟩ := hshort u w hu hwT0 huw hw_minus
      obtain ⟨h2, hb2⟩ := ih w v (le_trans hu huw) hv hwv hvw_n
      have hsub_uw : Set.uIcc u w ⊆ softTimeInterval T0 := by
        rw [Set.uIcc_of_le huw]
        intro r hr
        exact ⟨le_trans hu hr.1, le_trans hr.2 hwT0⟩
      have hsub_wv : Set.uIcc w v ⊆ softTimeInterval T0 := by
        rw [Set.uIcc_of_le hwv]
        intro r hr
        exact ⟨le_trans hu (le_trans huw hr.1), le_trans hr.2 hv⟩
      have hint1 : IntervalIntegrable Td volume u w :=
        (hTd_cont.mono hsub_uw).intervalIntegrable
      have hint2 : IntervalIntegrable Td volume w v :=
        (hTd_cont.mono hsub_wv).intervalIntegrable
      have hsplit : (∫ r in u..v, Td r) =
          (∫ r in u..w, Td r) + (∫ r in w..v, Td r) :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hsum_HS : IsHilbertSchmidt
          ((∫ r in u..w, Td r) + (∫ r in w..v, Td r)) :=
        hl_isHilbertSchmidt_add h1 h2
      have htotal_HS : IsHilbertSchmidt (∫ r in u..v, Td r) := by
        rw [hsplit]
        exact hsum_HS
      refine ⟨htotal_HS, ?_⟩
      have hsum_bound := hsNorm_add_le h1 h2 hsum_HS
      have hstep : hsNorm ((∫ r in u..w, Td r) + (∫ r in w..v, Td r)) hsum_HS ≤
          (n : ℝ) * B + B := by
        calc hsNorm ((∫ r in u..w, Td r) + (∫ r in w..v, Td r)) hsum_HS
            ≤ hsNorm (∫ r in u..w, Td r) h1 + hsNorm (∫ r in w..v, Td r) h2 :=
              hsum_bound
          _ ≤ B + (n : ℝ) * B := add_le_add hb1 hb2
          _ = (n : ℝ) * B + B := by ring
      calc hsNorm (∫ r in u..v, Td r) htotal_HS
          = hsNorm ((∫ r in u..w, Td r) + (∫ r in w..v, Td r)) hsum_HS :=
            hsNorm_congr_op hsplit htotal_HS hsum_HS
        _ ≤ (n : ℝ) * B + B := hstep
        _ = ((n + 1 : ℕ) : ℝ) * B := by
            push_cast
            ring

end RieszChaos.ProofsB