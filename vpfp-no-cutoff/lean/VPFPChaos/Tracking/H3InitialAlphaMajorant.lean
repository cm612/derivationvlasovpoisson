module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import VPFPChaos.Tracking.H3.H3InitialZero
public import VPFPChaos.Tracking.H3.H3InitialZeroAux

/-!
# Block H3: an integrable product majorant for the initial `Y_k` integral

This file isolates the product majorant used in `H3InitialZeroMain`, first as a
pointwise bound for the retained-set density and then as a finite `lintegral`
estimate.  The main `α = ± a²` initial bound consumes these two facts together
with the measure comparison of `H3InitialAlpha`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The one-particle factor of the initial `Y_k` majorant. -/
noncomputable def trkH3_init0_h1 (fIn : Phase → ℝ) (m lam0 : ℝ) (q : ℕ) (x : Phase) : ℝ :=
  Real.exp ((q : ℝ) * lam0 * ‖x.2‖ ^ 2) * (fIn x) ^ q *
    (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)

/-- The product majorant `F` of the initial `Y_k` integrand. -/
noncomputable def trkH3_init0_F (fIn : Phase → ℝ) (m lam0 : ℝ) (q : ℕ) (M0 : ℝ)
    (k : ℕ) (z : Fin k → Phase) : ℝ :=
  Real.exp ((q : ℝ) * M0 * (k : ℝ)) * ∏ i : Fin k, trkH3_init0_h1 fIn m lam0 q (z i)

/-- On the retained set the weighted density majorant is dominated by `F`. -/
lemma trkH3_init0_majorant_le_F
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 2 ≤ N) {M0 : ℝ} (hM0 : 0 < M0)
    {fIn : Phase → ℝ} (hfIn_nn : ∀ x, 0 ≤ fIn x)
    {m : ℝ} {q : ℕ}
    {lam0 : ℝ} (hlam_nn : 0 ≤ lam0) (hlam_lt : lam0 < 1 / 2)
    {k : ℕ} {z : Fin k → Phase}
    (hz : trkH3_init0_retainedOK N M0 (fun i => (z i).1)) :
    (Real.exp (lam0 * Interface.trkH3_Hk φ N k z) *
        (∏ i : Fin k, fIn (z i))) ^ q *
      Interface.trkH3_Wcal m q k z ≤
      trkH3_init0_F fIn m lam0 q M0 k z := by
  have hHk := trkH3_init0_Hk_le φ hφ hN hM0 (k := k) hz
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hexp_le : lam0 * Interface.trkH3_Hk φ N k z ≤
      lam0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hHk hlam_nn
    have hpot : lam0 * (2 * (k : ℝ) * M0) ≤ M0 * (k : ℝ) := by
      have h2 : lam0 * 2 ≤ 1 := by linarith
      have hkM : 0 ≤ (k : ℝ) * M0 := mul_nonneg hk_nn hM0.le
      calc lam0 * (2 * (k : ℝ) * M0)
          = (lam0 * 2) * ((k : ℝ) * M0) := by ring
        _ ≤ 1 * ((k : ℝ) * M0) := mul_le_mul_of_nonneg_right h2 hkM
        _ = M0 * (k : ℝ) := by ring
    calc lam0 * Interface.trkH3_Hk φ N k z
        ≤ lam0 * ((∑ i : Fin k, ‖(z i).2‖ ^ 2) + 2 * (k : ℝ) * M0) := hmul
      _ = lam0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + lam0 * (2 * (k : ℝ) * M0) := by ring
      _ ≤ lam0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ) := by linarith
  have hexp_q_le : Real.exp (lam0 * Interface.trkH3_Hk φ N k z) ^ q ≤
      Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        ∏ i : Fin k, Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) := by
    have hExp := Real.exp_natCast_mul q (lam0 * Interface.trkH3_Hk φ N k z)
    have hExp' : Real.exp ((q : ℝ) * (lam0 * Interface.trkH3_Hk φ N k z)) =
        Real.exp (lam0 * Interface.trkH3_Hk φ N k z) ^ q := hExp
    rw [← hExp']
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have harg : (q : ℝ) * (lam0 * Interface.trkH3_Hk φ N k z) ≤
        (q : ℝ) * M0 * (k : ℝ) +
          ∑ i : Fin k, (q : ℝ) * lam0 * ‖(z i).2‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hexp_le hq_nn
      have hsum : (q : ℝ) * (lam0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) =
          ∑ i : Fin k, (q : ℝ) * lam0 * ‖(z i).2‖ ^ 2 := by
        rw [show (q : ℝ) * (lam0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) =
            ((q : ℝ) * lam0) * ∑ i : Fin k, ‖(z i).2‖ ^ 2 by ring]
        rw [Finset.mul_sum]
      calc (q : ℝ) * (lam0 * Interface.trkH3_Hk φ N k z)
          ≤ (q : ℝ) * (lam0 * (∑ i : Fin k, ‖(z i).2‖ ^ 2) + M0 * (k : ℝ)) := h1
        _ = (q : ℝ) * (lam0 * ∑ i : Fin k, ‖(z i).2‖ ^ 2) +
              (q : ℝ) * M0 * (k : ℝ) := by ring
        _ = (q : ℝ) * M0 * (k : ℝ) +
              ∑ i : Fin k, (q : ℝ) * lam0 * ‖(z i).2‖ ^ 2 := by
            rw [hsum]; ring
    calc Real.exp ((q : ℝ) * (lam0 * Interface.trkH3_Hk φ N k z))
        ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ) +
            ∑ i : Fin k, (q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            Real.exp (∑ i : Fin k, (q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) :=
          Real.exp_add _ _
      _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k, Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) := by
          rw [Real.exp_sum]
  have hprod_q_eq : (∏ i : Fin k, fIn (z i)) ^ q =
      ∏ i : Fin k, (fIn (z i)) ^ q := by
    simpa using (Finset.prod_pow (Finset.univ : Finset (Fin k)) q
      (fun i : Fin k => fIn (z i))).symm
  have hAq_le : (Real.exp (lam0 * Interface.trkH3_Hk φ N k z) *
        (∏ i : Fin k, fIn (z i))) ^ q ≤
      Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        ∏ i : Fin k,
          (Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q) := by
    rw [mul_pow, hprod_q_eq]
    have hright_nn : 0 ≤ ∏ i : Fin k,
        Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) :=
      Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have hprod_nn : 0 ≤ ∏ i : Fin k, (fIn (z i)) ^ q :=
      Finset.prod_nonneg fun i _ => pow_nonneg (hfIn_nn (z i)) q
    have hstep := mul_le_mul hexp_q_le (le_refl (∏ i : Fin k, (fIn (z i)) ^ q))
      hprod_nn (mul_nonneg (Real.exp_pos _).le hright_nn)
    calc Real.exp (lam0 * Interface.trkH3_Hk φ N k z) ^ q *
          ∏ i : Fin k, (fIn (z i)) ^ q
        ≤ (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k, Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2)) *
            ∏ i : Fin k, (fIn (z i)) ^ q := hstep
      _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ((∏ i : Fin k, Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2)) *
              ∏ i : Fin k, (fIn (z i)) ^ q) := by ring
      _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            ∏ i : Fin k,
              (Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q) := by
          rw [Finset.prod_mul_distrib]
  have hWcal_nn : 0 ≤ Interface.trkH3_Wcal m q k z := by
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  calc (Real.exp (lam0 * Interface.trkH3_Hk φ N k z) *
          (∏ i : Fin k, fIn (z i))) ^ q * Interface.trkH3_Wcal m q k z
      ≤ (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
          ∏ i : Fin k,
            (Real.exp ((q : ℝ) * lam0 * ‖(z i).2‖ ^ 2) * (fIn (z i)) ^ q)) *
          Interface.trkH3_Wcal m q k z :=
        mul_le_mul_of_nonneg_right hAq_le hWcal_nn
    _ = Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
          ∏ i : Fin k, trkH3_init0_h1 fIn m lam0 q (z i) := by
        rw [mul_assoc]
        congr 1
        unfold Interface.trkH3_Wcal
        rw [← Finset.prod_mul_distrib]
        rfl
    _ = trkH3_init0_F fIn m lam0 q M0 k z := rfl

/-- The product majorant has finite `lintegral`, bounded by the explicit
`q`-th power of the initial data constant. -/
lemma trkH3_init0_F_lintegral_le
    {C0 m κ : ℝ} (hC0 : 0 ≤ C0) (hm : 3 < m) (hκ : 0 < κ)
    {q : ℕ} (hq4 : 4 ≤ q) {lam0 : ℝ} (hlam0pos : 0 < lam0)
    (hlam0 : lam0 < min (κ / 2) (1 / 2))
    {fIn : Phase → ℝ} (hfIn_meas : Measurable fIn) (hfIn_nn : ∀ z, 0 ≤ fIn z)
    (hbound : ∀ z : Phase, fIn z ≤
      C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (M0 : ℝ) (k : ℕ) :
    (∫⁻ z : Fin k → Phase, ENNReal.ofReal (trkH3_init0_F fIn m lam0 q M0 k z)
        ∂(volume : Measure (Fin k → Phase))) ≤
      ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k) := by
  let h1 : Phase → ℝ := fun x => trkH3_init0_h1 fIn m lam0 q x
  have hh1_nn : ∀ x : Phase, 0 ≤ h1 x := by
    intro x
    have hA : 0 ≤ Real.exp ((q : ℝ) * lam0 * ‖x.2‖ ^ 2) := (Real.exp_pos _).le
    have hB : 0 ≤ (fIn x) ^ q := pow_nonneg (hfIn_nn x) q
    have hC : 0 ≤ (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg hA hB) hC
  have hh1_meas : Measurable h1 := by
    have hE : Measurable (fun x : Phase => Real.exp ((q : ℝ) * lam0 * ‖x.2‖ ^ 2)) :=
      Real.measurable_exp.comp (by fun_prop)
    have hFq : Measurable (fun x : Phase => (fIn x) ^ q) := hfIn_meas.pow_const q
    have hexp_nonneg : 0 ≤ m * ((q : ℝ) - 1) / 2 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have hmpos : 0 < m := by linarith
      nlinarith
    have hW : Measurable (fun x : Phase =>
        (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) :=
      (Real.continuous_rpow_const (q := m * ((q : ℝ) - 1) / 2) hexp_nonneg).measurable.comp
        (by fun_prop)
    exact (hE.mul hFq).mul hW
  have hF_ofReal : ∀ z : Fin k → Phase,
      ENNReal.ofReal (trkH3_init0_F fIn m lam0 q M0 k z) =
        ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
          ∏ i : Fin k, ENNReal.ofReal (h1 (z i)) := by
    intro z
    unfold trkH3_init0_F
    have hc : 0 ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ)) := (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hc]
    congr 1
    simpa [h1] using (ENNReal.ofReal_prod_of_nonneg
      (s := Finset.univ) (f := fun i : Fin k => trkH3_init0_h1 fIn m lam0 q (z i))
      (fun i _ => hh1_nn (z i)))
  have hprod_meas : Measurable (fun z : Fin k → Phase =>
      ∏ i : Fin k, ENNReal.ofReal (h1 (z i))) :=
    Finset.measurable_prod _ fun i _ =>
      (ENNReal.measurable_ofReal.comp hh1_meas).comp (measurable_pi_apply i)
  have hIntF_eq : (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (trkH3_init0_F fIn m lam0 q M0 k z)
          ∂(volume : Measure (Fin k → Phase))) =
      ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
        ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume := by
    simp_rw [hF_ofReal]
    rw [lintegral_const_mul _ hprod_meas]
    congr 1
    exact trkH3_init0_lintegral_pi_prod k (fun _ x => ENNReal.ofReal (h1 x))
      (fun _ => ENNReal.measurable_ofReal.comp hh1_meas)
  set B1 : ℝ := C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ with hB1def
  have hB1nn : 0 ≤ B1 := by
    have hX := trkH3_init0_Xint_nonneg m
    have hV := trkH3_init0_Vint_nonneg κ
    exact mul_nonneg (mul_nonneg (pow_nonneg hC0 q) hX) hV
  have hone : ∀ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume ≤
      ENNReal.ofReal B1 := by
    intro _
    have h := trkH3_init0_one_particle_lintegral_le (C0 := C0) (m := m) (κ := κ)
      (lam0 := lam0) hC0 hm hκ (q := q) hq4 hlam0pos hlam0
      (fIn := fIn) hfIn_nn hbound
    simpa [h1, B1, trkH3_init0_h1, mul_assoc] using h
  have hprod_le : ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume ≤
      (ENNReal.ofReal B1) ^ k := by
    calc ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume
        ≤ ∏ _i : Fin k, ENNReal.ofReal B1 :=
          Finset.prod_le_prod (fun i _ => hone i)
      _ = (ENNReal.ofReal B1) ^ k := by
          simpa using Finset.prod_const (s := (Finset.univ : Finset (Fin k)))
            (b := ENNReal.ofReal B1)
  have hIntF_le : (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (trkH3_init0_F fIn m lam0 q M0 k z)
          ∂(volume : Measure (Fin k → Phase))) ≤
      ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ)) * B1 ^ k) := by
    rw [hIntF_eq]
    calc ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
          ∏ i : Fin k, ∫⁻ x : Phase, ENNReal.ofReal (h1 x) ∂volume
        ≤ ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
            (ENNReal.ofReal B1) ^ k :=
          mul_le_mul_of_nonneg_left hprod_le
            (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))))
      _ = ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ))) *
            ENNReal.ofReal (B1 ^ k) := by rw [ENNReal.ofReal_pow hB1nn]
      _ = ENNReal.ofReal (Real.exp ((q : ℝ) * M0 * (k : ℝ)) * B1 ^ k) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact hIntF_le


/-- The explicit initial constant used in `H3InitialZeroMain`. -/
noncomputable def trkH3_init0_Cinit (C0 m κ M0 : ℝ) : ℝ :=
  Real.exp M0 * max 1 C0 * max 1 (trkH3_init0_Xint m * trkH3_init0_Vint κ)

/-- The explicit majorant bound is at most the `q`-th power of `Cinit ^ k`. -/
lemma trkH3_init0_Bbig_le_Cinit (C0 m κ M0 : ℝ) (hC0 : 0 ≤ C0)
    {q : ℕ} (hq1 : 1 ≤ q) (k : ℕ) :
    Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k ≤
      (trkH3_init0_Cinit C0 m κ M0 ^ k) ^ q := by
  set XV : ℝ := trkH3_init0_Xint m * trkH3_init0_Vint κ with hXVdef
  have hXnn : 0 ≤ trkH3_init0_Xint m := trkH3_init0_Xint_nonneg m
  have hVnn : 0 ≤ trkH3_init0_Vint κ := trkH3_init0_Vint_nonneg κ
  have hXVnn : 0 ≤ XV := mul_nonneg hXnn hVnn
  set Mv : ℝ := max 1 XV with hMvdef
  have hMv_ge1 : 1 ≤ Mv := le_max_left _ _
  have hMvXV : XV ≤ Mv := le_max_right _ _
  have hC0le : C0 ≤ max 1 C0 := le_max_right _ _
  have hpow_swap : ∀ (x : ℝ) (a b : ℕ), (x ^ a) ^ b = (x ^ b) ^ a := by
    intro x a b
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hExpEq : Real.exp ((q : ℝ) * M0 * (k : ℝ)) = (Real.exp M0 ^ q) ^ k := by
    have harg : (q : ℝ) * M0 * (k : ℝ) = ((q * k : ℕ) : ℝ) * M0 := by
      push_cast
      ring
    rw [harg, Real.exp_natCast_mul, pow_mul]
  have hbase_eq : Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k =
      ((Real.exp M0 ^ q * C0 ^ q) * XV) ^ k := by
    rw [hExpEq]
    rw [show C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ = C0 ^ q * XV by
      rw [hXVdef]; ring]
    rw [← mul_pow]
    congr 1
    ring
  have hCinit_eq : (trkH3_init0_Cinit C0 m κ M0 ^ k) ^ q =
      ((Real.exp M0 ^ q * (max 1 C0) ^ q) * Mv ^ q) ^ k := by
    rw [trkH3_init0_Cinit]
    rw [show Real.exp M0 * max 1 C0 * max 1 XV =
        Real.exp M0 * ((max 1 C0) * Mv) by rw [hMvdef]; ring]
    rw [mul_pow, mul_pow]
    rw [mul_pow, mul_pow]
    rw [hpow_swap (Real.exp M0) k q, hpow_swap (max 1 C0) k q, hpow_swap Mv k q]
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hbase_le : (Real.exp M0 ^ q * C0 ^ q) * XV ≤
      (Real.exp M0 ^ q * (max 1 C0) ^ q) * Mv ^ q := by
    have hC0q : C0 ^ q ≤ (max 1 C0) ^ q := pow_le_pow_left₀ hC0 hC0le q
    have hMvq : XV ≤ Mv ^ q := by
      refine hMvXV.trans ?_
      calc Mv = Mv ^ 1 := by rw [pow_one]
        _ ≤ Mv ^ q := pow_le_pow_right₀ hMv_ge1 hq1
    have heMnn : 0 ≤ Real.exp M0 ^ q := pow_nonneg (Real.exp_pos M0).le q
    have hMCnn : 0 ≤ (max 1 C0) ^ q :=
      pow_nonneg (lt_of_lt_of_le one_pos (le_max_left _ _)).le q
    have h1 : Real.exp M0 ^ q * C0 ^ q ≤ Real.exp M0 ^ q * (max 1 C0) ^ q :=
      mul_le_mul_of_nonneg_left hC0q heMnn
    have h2 : (Real.exp M0 ^ q * C0 ^ q) * XV ≤
        (Real.exp M0 ^ q * (max 1 C0) ^ q) * XV :=
      mul_le_mul_of_nonneg_right h1 hXVnn
    exact h2.trans (mul_le_mul_of_nonneg_left hMvq (mul_nonneg heMnn hMCnn))
  calc Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k
      = ((Real.exp M0 ^ q * C0 ^ q) * XV) ^ k := hbase_eq
    _ ≤ ((Real.exp M0 ^ q * (max 1 C0) ^ q) * Mv ^ q) ^ k :=
        pow_le_pow_left₀ (by
          have hXV' : 0 ≤ XV := hXVnn
          positivity) hbase_le k
    _ = (trkH3_init0_Cinit C0 m κ M0 ^ k) ^ q := hCinit_eq.symm

end VPFPChaos.Tracking.H3
