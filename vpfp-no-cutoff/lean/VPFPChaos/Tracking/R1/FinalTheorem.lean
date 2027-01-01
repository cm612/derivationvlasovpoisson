module

public import VPFPChaos.Tracking.R1.FinalTermBounds2

/-!
# Block R1: the exact frozen interface theorem

This file assembles the pointwise decomposition and the averaged norm bounds
into the exact frozen proposition `trkR1Sample` (`eq:sample`), with the final
constant chosen before the number of particles and the configurations.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- A natural multiple of a weighted term is absorbed by a larger real
coefficient. -/
lemma trkR1_nat_mul_ofReal_mul_le (n : ℕ) {k C : ℝ} (hk : 0 ≤ k)
    (h : (n : ℝ) * k ≤ C) (X : ℝ≥0∞) :
    (n : ℝ≥0∞) * (ENNReal.ofReal k * X) ≤ ENNReal.ofReal C * X := by
  have hn : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by norm_num
  have hmul : (n : ℝ≥0∞) * ENNReal.ofReal k =
      ENNReal.ofReal ((n : ℝ) * k) := by
    rw [hn, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n)]
  calc (n : ℝ≥0∞) * (ENNReal.ofReal k * X)
      = ((n : ℝ≥0∞) * ENNReal.ofReal k) * X := by rw [mul_assoc]
    _ = ENNReal.ofReal ((n : ℝ) * k) * X := by rw [hmul]
    _ ≤ ENNReal.ofReal C * X := mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl

/-- The averaged `ℓ^p` bound for a sum of five nonnegative sequences. -/
lemma trkR1_avgNorm_five_le {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (a b c d e : Fin N → ℝ≥0∞) :
    avgNorm p (fun i => ((((a i + b i) + c i) + d i) + e i)) ≤
      16 * (avgNorm p a + avgNorm p b + avgNorm p c + avgNorm p d + avgNorm p e) := by
  have h1 := trkR1_avgNorm_add_le (N := N) (p := p) hp a b
  have h2 := trkR1_avgNorm_add_le (N := N) (p := p) hp (fun i => a i + b i) c
  have h3 := trkR1_avgNorm_add_le (N := N) (p := p) hp
    (fun i => (a i + b i) + c i) d
  have h4 := trkR1_avgNorm_add_le (N := N) (p := p) hp
    (fun i => ((a i + b i) + c i) + d i) e
  let A := avgNorm p a
  let B := avgNorm p b
  let C := avgNorm p c
  let D := avgNorm p d
  let E := avgNorm p e
  have hAB : avgNorm p (fun i => a i + b i) ≤ 2 * (A + B) := h1
  have hABC : avgNorm p (fun i => (a i + b i) + c i) ≤
      2 * (avgNorm p (fun i => a i + b i) + C) := h2
  have hABCD : avgNorm p (fun i => ((a i + b i) + c i) + d i) ≤
      2 * (avgNorm p (fun i => (a i + b i) + c i) + D) := h3
  have hABCDE : avgNorm p (fun i => (((a i + b i) + c i) + d i) + e i) ≤
      2 * (avgNorm p (fun i => ((a i + b i) + c i) + d i) + E) := h4
  have hstep1 : avgNorm p (fun i => (((a i + b i) + c i) + d i) + e i) ≤
      2 * (2 * (2 * (2 * (A + B) + C) + D) + E) := by
    calc avgNorm p (fun i => (((a i + b i) + c i) + d i) + e i)
        ≤ 2 * (avgNorm p (fun i => ((a i + b i) + c i) + d i) + E) := hABCDE
      _ ≤ 2 * (2 * (avgNorm p (fun i => (a i + b i) + c i) + D) + E) := by
          gcongr
      _ ≤ 2 * (2 * (2 * (avgNorm p (fun i => a i + b i) + C) + D) + E) := by
          gcongr
      _ ≤ 2 * (2 * (2 * (2 * (A + B) + C) + D) + E) := by
          gcongr
  have hstep2 : 2 * (2 * (2 * (2 * (A + B) + C) + D) + E) ≤
      16 * (A + B + C + D + E) := by
    have hexp : 2 * (2 * (2 * (2 * (A + B) + C) + D) + E) =
        16 * A + 16 * B + 8 * C + 4 * D + 2 * E := by ring
    rw [hexp]
    have hc : 8 * C ≤ 16 * C := by
      simpa using mul_le_mul' (by norm_num : (8 : ℝ≥0∞) ≤ 16) le_rfl
    have hd : 4 * D ≤ 16 * D := by
      simpa using mul_le_mul' (by norm_num : (4 : ℝ≥0∞) ≤ 16) le_rfl
    have he : 2 * E ≤ 16 * E := by
      simpa using mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 16) le_rfl
    have hsum : 16 * A + 16 * B + 8 * C + 4 * D + 2 * E ≤
        16 * A + 16 * B + 16 * C + 16 * D + 16 * E := by
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl) hc) hd) he
    calc 16 * A + 16 * B + 8 * C + 4 * D + 2 * E
        ≤ 16 * A + 16 * B + 16 * C + 16 * D + 16 * E := hsum
      _ = 16 * (A + B + C + D + E) := by ring
  exact le_trans hstep1 hstep2

/-- **Exact block R1 interface**: the deterministic averaging estimate
`eq:sample`. -/
theorem trkR1Sample_exact : trkR1Sample := by
  intro φ hφ M hM p D hp1 hp2 hD0
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  let Cpt : ℝ := trkR1_pointC hφ
  let Cm : ℝ := trkR1_measureC hφ
  let CA3 : ℝ := trkR1_A3C p hp1 hp2
  let CH : ℝ := trkR1_HC hφ
  have hCpt_pos : 0 < Cpt := trkR1_pointC_pos hφ
  have hCm_pos : 0 < Cm := trkR1_measureC_pos hφ
  have hCA3_pos : 0 < CA3 := trkR1_A3C_pos p hp1 hp2
  have hCH_pos : 0 < CH := trkR1_HC_pos hφ
  let Kdiff : ℝ := (Cpt * M) ^ (1 / p) *
    (CA3 * (Cm * M) ^ (1 - 1 / p)) * 3
  let KH : ℝ := (Cpt * M) ^ (1 / 2 : ℝ) * (CH * M) ^ (1 / 2 : ℝ)
  let KI : ℝ := (Cpt * M) ^ (1 / 2 : ℝ)
  let KE : ℝ := 4 * D + 2
  let KF : ℝ := 16 * M + 2
  have hKdiff_nonneg : 0 ≤ Kdiff := by
    dsimp [Kdiff]
    have h1 : 0 ≤ (Cpt * M) ^ (1 / p) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ CA3 * (Cm * M) ^ (1 - 1 / p) :=
      mul_nonneg hCA3_pos.le (Real.rpow_nonneg (by positivity) _)
    positivity
  have hKH_nonneg : 0 ≤ KH := by
    dsimp [KH]
    positivity
  have hKI_nonneg : 0 ≤ KI := by
    dsimp [KI]
    positivity
  have hKE_pos : 0 < KE := by dsimp [KE]; linarith
  have hKF_pos : 0 < KF := by dsimp [KF]; linarith
  let Cbase : ℝ := 2 * KF + 32 * Kdiff + 32 * KH + 32 * KI + 32 * D + 32 * KE
  have h2KF_nonneg : 0 ≤ 2 * KF := by linarith
  have h32Kdiff_nonneg : 0 ≤ 32 * Kdiff := by linarith
  have h32KH_nonneg : 0 ≤ 32 * KH := by linarith
  have h32KI_nonneg : 0 ≤ 32 * KI := by linarith
  have h32D_nonneg : 0 ≤ 32 * D := by linarith
  have h32KE_nonneg : 0 ≤ 32 * KE := by linarith
  have hCbase_nonneg : 0 ≤ Cbase := by
    dsimp [Cbase]
    linarith
  let C : ℝ := max 1 (5 * Cbase)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N hN X Y E ρ hρ hElip hEdef
  by_cases hcoll : ∃ i j : Fin N, i ≠ j ∧ X i = X j
  · have hBtop := trkR1_B_eq_top_of_collision hφ hM hp0 hN X Y ρ hcoll
    rw [hBtop]
    have hCof : ENNReal.ofReal C ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have hsumtop : (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) : ℝ≥0∞) +
        (⊤ : ℝ≥0∞) = ⊤ := by simp
    rw [hsumtop, ENNReal.mul_top hCof]
    exact le_top
  · have hnoColl : ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
      intro i j hij heq
      exact hcoll ⟨i, j, hij, heq⟩
    have hEcont : Continuous E := trkR1_continuous_of_lipschitz hD0 hElip
    have hEmeas : AEStronglyMeasurable E (volume : Measure Pos) :=
      hEcont.aestronglyMeasurable
    let A : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal ‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        (trkR1_etaField φ M X x - trkR1_etaField φ M Y x)‖
    let B : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal ‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        trkR1_H φ M Y x‖
    let Cc : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal ‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        trkR1I φ N Y ρ x‖
    let Dd : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal ‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) ρ x - E x)‖
    let Ee : Fin N → ℝ≥0∞ := fun i => ENNReal.ofReal ‖∫ x : Pos,
      trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i) •
        (E x - E (Y i))‖
    let Tdiff : ℝ≥0∞ := avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖)
    let Tl : ℝ≥0∞ := ENNReal.ofReal (trkR1Ell N *
      (1 + trkR1U M (trkR1Ell N) N X +
        trkR1U M (trkR1Ell N) N Y) ^ (1 / p : ℝ))
    let TI : ℝ≥0∞ := trkR1L2Norm (trkR1I φ N Y ρ)
    let TLam : ℝ≥0∞ := avgNorm p (fun i : Fin N => trkR1Lambda (trkR1Ell N) N X i)
    have hA := trkR1_avgNorm_diff_term_le (M := M) hφ hM hp1 hp2 hN X Y ρ hρ
    have hB := trkR1_avgNorm_H_term_le (M := M) hφ hM hp1 hp2 hN X Y
    have hC := trkR1_avgNorm_I_term_le (M := M) hφ hM hp1 hp2 hN X Y ρ hρ
    have hD := trkR1_avgNorm_KD_term_le (M := M) hφ hM hD0 hp1 hN X Y E ρ hρ hEmeas hEdef
    have hE := trkR1_avgNorm_E_term_le (M := M) hφ hM hD0 hp1 hp2 hN X Y E hElip
    have hFG := trkR1_avgNorm_forceG_term_le (M := M) hφ hM hp1 hp2 hN X Y hnoColl
    have hA' : avgNorm p A ≤ ENNReal.ofReal Kdiff * (Tdiff + Tl) := by
      simpa [A, Tdiff, Tl, Kdiff, Cpt, Cm, CA3] using hA
    have hB' : avgNorm p B ≤ ENNReal.ofReal KH * Tl := by
      simpa [B, Tl, KH, Cpt, CH] using hB
    have hC' : avgNorm p Cc ≤ ENNReal.ofReal KI * TI := by
      simpa [Cc, TI, KI, Cpt] using hC
    have hD' : avgNorm p Dd ≤ ENNReal.ofReal D * Tl := by
      simpa [Dd, Tl] using hD
    have hE' : avgNorm p Ee ≤ ENNReal.ofReal KE * (Tdiff + Tl) := by
      simpa [Ee, Tdiff, Tl, KE] using hE
    have hFG' : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖) ≤
        ENNReal.ofReal KF * (TLam + Tl) := by
      simpa [TLam, Tl, KF] using hFG
    have hpt_all : ∀ i : Fin N, ENNReal.ofReal
        ‖trkR1_G φ M X i - E (Y i)‖ ≤ (((A i + B i) + Cc i) + Dd i) + Ee i := by
      intro i
      simpa [A, B, Cc, Dd, Ee] using
        trkR1_G_sub_E_norm_le_sum (M := M) hφ hM hD0 hN X Y E ρ hρ hElip hEdef i
    have hGE : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖trkR1_G φ M X i - E (Y i)‖) ≤
        16 * (ENNReal.ofReal Kdiff * (Tdiff + Tl) +
          ENNReal.ofReal KH * Tl + ENNReal.ofReal KI * TI +
          ENNReal.ofReal D * Tl + ENNReal.ofReal KE * (Tdiff + Tl)) := by
      calc avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖trkR1_G φ M X i - E (Y i)‖)
          ≤ avgNorm p (fun i : Fin N => (((A i + B i) + Cc i) + Dd i) + Ee i) :=
            trkR1_avgNorm_mono hp0 hpt_all
        _ ≤ 16 * (avgNorm p A + avgNorm p B + avgNorm p Cc +
              avgNorm p Dd + avgNorm p Ee) :=
            trkR1_avgNorm_five_le hp1.le A B Cc Dd Ee
        _ ≤ 16 * (ENNReal.ofReal Kdiff * (Tdiff + Tl) +
              ENNReal.ofReal KH * Tl + ENNReal.ofReal KI * TI +
              ENNReal.ofReal D * Tl + ENNReal.ofReal KE * (Tdiff + Tl)) := by
            refine mul_le_mul' le_rfl ?_
            exact add_le_add (add_le_add (add_le_add (add_le_add hA' hB') hC') hD') hE'
    have hpt_norm : ∀ i : Fin N, ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖ ≤
        ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ +
          ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖ := by
      intro i
      have heq : forceC N (fun j => (X j, (0 : Pos))) i - E (Y i) =
          (forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i) +
            (trkR1_G φ M X i - E (Y i)) := by abel
      have htri : ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖ ≤
          ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ +
            ‖trkR1_G φ M X i - E (Y i)‖ := by
        rw [heq]
        exact norm_add_le _ _
      calc ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖
          ≤ ENNReal.ofReal (‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ +
              ‖trkR1_G φ M X i - E (Y i)‖) := ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ +
              ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖ :=
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    have htot0 : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖) ≤
        2 * (avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖) +
          avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖trkR1_G φ M X i - E (Y i)‖)) := by
      calc avgNorm p (fun i : Fin N => ENNReal.ofReal
            ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖)
          ≤ avgNorm p (fun i : Fin N =>
              ENNReal.ofReal ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖ +
                ENNReal.ofReal ‖trkR1_G φ M X i - E (Y i)‖) :=
            trkR1_avgNorm_mono hp0 hpt_norm
        _ ≤ 2 * (avgNorm p (fun i : Fin N => ENNReal.ofReal
              ‖forceC N (fun j => (X j, (0 : Pos))) i - trkR1_G φ M X i‖) +
            avgNorm p (fun i : Fin N => ENNReal.ofReal
              ‖trkR1_G φ M X i - E (Y i)‖)) :=
            trkR1_avgNorm_add_le (N := N) (p := p) hp1.le _ _
    have htot1 : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖) ≤
        2 * (ENNReal.ofReal KF * (TLam + Tl) +
          16 * (ENNReal.ofReal Kdiff * (Tdiff + Tl) +
            ENNReal.ofReal KH * Tl + ENNReal.ofReal KI * TI +
            ENNReal.ofReal D * Tl + ENNReal.ofReal KE * (Tdiff + Tl))) :=
      le_trans htot0 (mul_le_mul' le_rfl (add_le_add hFG' hGE))
    have htot2 : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖) ≤
        2 * (ENNReal.ofReal KF * TLam) + 2 * (ENNReal.ofReal KF * Tl) +
          32 * (ENNReal.ofReal Kdiff * Tdiff) + 32 * (ENNReal.ofReal Kdiff * Tl) +
          32 * (ENNReal.ofReal KH * Tl) + 32 * (ENNReal.ofReal KI * TI) +
          32 * (ENNReal.ofReal D * Tl) + 32 * (ENNReal.ofReal KE * Tdiff) +
          32 * (ENNReal.ofReal KE * Tl) := by
      refine le_trans htot1 (le_of_eq ?_)
      ring
    have hc2KF : 2 * KF ≤ Cbase := by dsimp [Cbase]; linarith
    have hc32d : 32 * Kdiff ≤ Cbase := by dsimp [Cbase]; linarith
    have hc32h : 32 * KH ≤ Cbase := by dsimp [Cbase]; linarith
    have hc32i : 32 * KI ≤ Cbase := by dsimp [Cbase]; linarith
    have hc32D : 32 * D ≤ Cbase := by dsimp [Cbase]; linarith
    have hc32e : 32 * KE ≤ Cbase := by dsimp [Cbase]; linarith
    have hb1 : 2 * (ENNReal.ofReal KF * TLam) ≤ ENNReal.ofReal Cbase * TLam :=
      trkR1_nat_mul_ofReal_mul_le 2 hKF_pos.le hc2KF TLam
    have hb2 : 2 * (ENNReal.ofReal KF * Tl) ≤ ENNReal.ofReal Cbase * Tl :=
      trkR1_nat_mul_ofReal_mul_le 2 hKF_pos.le hc2KF Tl
    have hb3 : 32 * (ENNReal.ofReal Kdiff * Tdiff) ≤ ENNReal.ofReal Cbase * Tdiff :=
      trkR1_nat_mul_ofReal_mul_le 32 hKdiff_nonneg hc32d Tdiff
    have hb4 : 32 * (ENNReal.ofReal Kdiff * Tl) ≤ ENNReal.ofReal Cbase * Tl :=
      trkR1_nat_mul_ofReal_mul_le 32 hKdiff_nonneg hc32d Tl
    have hb5 : 32 * (ENNReal.ofReal KH * Tl) ≤ ENNReal.ofReal Cbase * Tl :=
      trkR1_nat_mul_ofReal_mul_le 32 hKH_nonneg hc32h Tl
    have hb6 : 32 * (ENNReal.ofReal KI * TI) ≤ ENNReal.ofReal Cbase * TI :=
      trkR1_nat_mul_ofReal_mul_le 32 hKI_nonneg hc32i TI
    have hb7 : 32 * (ENNReal.ofReal D * Tl) ≤ ENNReal.ofReal Cbase * Tl :=
      trkR1_nat_mul_ofReal_mul_le 32 hD0 hc32D Tl
    have hb8 : 32 * (ENNReal.ofReal KE * Tdiff) ≤ ENNReal.ofReal Cbase * Tdiff :=
      trkR1_nat_mul_ofReal_mul_le 32 hKE_pos.le hc32e Tdiff
    have hb9 : 32 * (ENNReal.ofReal KE * Tl) ≤ ENNReal.ofReal Cbase * Tl :=
      trkR1_nat_mul_ofReal_mul_le 32 hKE_pos.le hc32e Tl
    have hs12 := add_le_add hb1 hb2
    have hs123 := add_le_add hs12 hb3
    have hs1234 := add_le_add hs123 hb4
    have hs12345 := add_le_add hs1234 hb5
    have hs123456 := add_le_add hs12345 hb6
    have hs1234567 := add_le_add hs123456 hb7
    have hs12345678 := add_le_add hs1234567 hb8
    have hs123456789 := add_le_add hs12345678 hb9
    have hsum_bounds : avgNorm p (fun i : Fin N => ENNReal.ofReal
        ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖) ≤
        ENNReal.ofReal Cbase *
          (TLam + Tl + Tdiff + Tl + Tl + TI + Tl + Tdiff + Tl) := by
      refine le_trans htot2 ?_
      calc 2 * (ENNReal.ofReal KF * TLam) + 2 * (ENNReal.ofReal KF * Tl) +
            32 * (ENNReal.ofReal Kdiff * Tdiff) + 32 * (ENNReal.ofReal Kdiff * Tl) +
            32 * (ENNReal.ofReal KH * Tl) + 32 * (ENNReal.ofReal KI * TI) +
            32 * (ENNReal.ofReal D * Tl) + 32 * (ENNReal.ofReal KE * Tdiff) +
            32 * (ENNReal.ofReal KE * Tl)
          ≤ (ENNReal.ofReal Cbase * TLam + ENNReal.ofReal Cbase * Tl) +
            ENNReal.ofReal Cbase * Tdiff + ENNReal.ofReal Cbase * Tl +
            ENNReal.ofReal Cbase * Tl + ENNReal.ofReal Cbase * TI +
            ENNReal.ofReal Cbase * Tl + ENNReal.ofReal Cbase * Tdiff +
            ENNReal.ofReal Cbase * Tl := hs123456789
        _ = ENNReal.ofReal Cbase *
            (TLam + Tl + Tdiff + Tl + Tl + TI + Tl + Tdiff + Tl) := by ring
    have hTdiff_le : 2 * Tdiff ≤ 5 * Tdiff := by
      simpa using mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 5) le_rfl
    have hTI_le : TI ≤ 5 * TI := by
      simpa using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 5) le_rfl
    have hTLam_le : TLam ≤ 5 * TLam := by
      simpa using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 5) le_rfl
    have hcomp_le : 2 * Tdiff + 5 * Tl + TI + TLam ≤
        5 * (Tdiff + TI + Tl + TLam) := by
      calc 2 * Tdiff + 5 * Tl + TI + TLam
          ≤ 5 * Tdiff + 5 * Tl + 5 * TI + 5 * TLam := by
            simpa [add_assoc, add_comm, add_left_comm] using
              (add_le_add (add_le_add (add_le_add hTdiff_le
                (le_refl (5 * Tl))) hTI_le) hTLam_le)
        _ = 5 * (Tdiff + TI + Tl + TLam) := by ring
    have hreorder : ENNReal.ofReal Cbase *
          (TLam + Tl + Tdiff + Tl + Tl + TI + Tl + Tdiff + Tl) =
        ENNReal.ofReal Cbase * (2 * Tdiff + 5 * Tl + TI + TLam) := by
      ring
    have hfinal_le : ENNReal.ofReal Cbase * (2 * Tdiff + 5 * Tl + TI + TLam) ≤
        ENNReal.ofReal C * (Tdiff + TI + Tl + TLam) := by
      calc ENNReal.ofReal Cbase * (2 * Tdiff + 5 * Tl + TI + TLam)
          ≤ ENNReal.ofReal Cbase * (5 * (Tdiff + TI + Tl + TLam)) :=
            mul_le_mul' le_rfl hcomp_le
        _ = (5 * ENNReal.ofReal Cbase) * (Tdiff + TI + Tl + TLam) := by ring
        _ = ENNReal.ofReal (5 * Cbase) * (Tdiff + TI + Tl + TLam) := by
            rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
        _ ≤ ENNReal.ofReal C * (Tdiff + TI + Tl + TLam) := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            dsimp [C]
            exact le_max_right _ _
    calc avgNorm p (fun i : Fin N => ENNReal.ofReal
          ‖forceC N (fun j => (X j, (0 : Pos))) i - E (Y i)‖)
        ≤ ENNReal.ofReal Cbase *
            (TLam + Tl + Tdiff + Tl + Tl + TI + Tl + Tdiff + Tl) := hsum_bounds
      _ = ENNReal.ofReal Cbase * (2 * Tdiff + 5 * Tl + TI + TLam) := hreorder
      _ ≤ ENNReal.ofReal C * (Tdiff + TI + Tl + TLam) := hfinal_le
      _ = ENNReal.ofReal C *
            (avgNorm p (fun i : Fin N => ENNReal.ofReal ‖X i - Y i‖) +
              trkR1B φ M p N X Y ρ) := by
          dsimp [Tdiff, TI, Tl, TLam, trkR1B]
          ring

/-- The exported bundle of block R1. -/
theorem trkR1All_exact : VPFPChaos.Tracking.Interface.trkR1All := trkR1Sample_exact

end VPFPChaos.Tracking.R1

end
