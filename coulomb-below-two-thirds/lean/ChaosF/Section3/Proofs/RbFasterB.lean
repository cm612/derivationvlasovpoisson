module

public import ChaosF.Section3.Proofs.RbFasterA
public import ChaosF.Section3.Proofs.RbNum
public import ChaosF.Section3.Proofs.RegOccupation2

/-! # Part F, Section 3: numerical estimates of the two lists of `rch_faster` (prefix `rch_`, `rfb_`)

The size of one list (`rfb_card`), and the bound of the product of the two list sizes with the
sum of `meanSharp` (`rfb_final`), by the exponents of `RbNum`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries

variable {N : ℕ}

lemma rfb_pow (N : ℕ) (hN : 2 ≤ N) (e : ℝ) (n : ℕ) : sc e N ^ n = sc (n * e) N := by
  unfold sc
  have h0 : (0 : ℝ) ≤ N := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_comm]

lemma rfb_inv3 (N : ℕ) (hN : 2 ≤ N) (e : ℝ) : 1 / sc e N ^ 3 = sc (-(3 * e)) N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [rfb_pow N hN e 3]
  unfold sc
  rw [show -(3 * e) = -(((3 : ℕ) : ℝ) * e) by push_cast; ring, Real.rpow_neg h0.le, one_div]

lemma rfb_card (card M Uc Z : ℝ) (hM : Uc / 2 ≤ M) (hUc : 0 < Uc) (hcard : 0 ≤ card)
    (_hZ : 0 ≤ Z) (h : card * M ≤ Z) : card ≤ 2 * Z / Uc := by
  rw [le_div_iff₀ hUc]
  nlinarith

lemma rfb_QXE (N : ℕ) (hN : 2 ≤ N) (β e₁ e₂ : ℝ) :
    sc (2 * es β) N * sc e₁ N / sc e₂ N = sc (2 * es β + e₁ - e₂) N := by
  rw [rch_sc_mul N hN, rch_sc_div N hN]

/-- The numerical estimate of the sum of `meanSharp` over the two lists, in the form used by
`ListOK`: the product of the two list sizes times `N` and `meanSharp` is at most `p P^{-2κ}`. -/
lemma rfb_final (N : ℕ) (hN : 2 ≤ N) (β g K' Cw CR : ℝ) (ml : ℕ) (hβ : BetaRange β)
    (hg : cStar ≤ g ∧ g ≤ EStar) (hK' : 0 < K') (_hCw : 0 ≤ Cw) (_hCR : 0 ≤ CR)
    (hbig : 8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2) ≤ sc (rch_delta - 2 * (1 / 10000) * eP) N) :
    (N : ℝ) * (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3) *
        (sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N) *
        ((K' * sc (rf_Bexp true g) N) ^ 2 * (K' * sc (rf_Bexp false g) N) ^ 2)) *
      ((Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc (2 * es β + S3.T1 g * eP - eD cStar) N) *
        (Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc (2 * es β + S3.T2 g * eP - eD g) N))
      ≤ likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN
  have hn6 := rch_n6 β g hβ hg
  have hp : likelihoodScale N = sc ep N := rfl
  set E : ℝ := 1 + -(3 * (eH + (cStar - g) * eP)) + (eH - S3.T1 g * eP) + (eH - S3.T2 g * eP)
    + 2 * rf_Bexp true g + 2 * rf_Bexp false g + (2 * es β + S3.T1 g * eP - eD cStar)
    + (2 * es β + S3.T2 g * eP - eD g) with hE
  have hEe : E = (1 + ep + 4 * es β - eD cStar - eD g + (S3.T1 g + S3.T2 g) * eP
      + 3 * (eH - S3.T1 g * eP) + 3 * (eH - S3.T2 g * eP) + 4 * eW - 2 * rch_J2e g
      - 3 * (eH + (cStar - g) * eP)) - ep := by
    rw [hE]
    simp [rf_Bexp, rf_theta, rf_Wexp, rf_Jexp, Tr] <;> ring
  -- the powers of the scales combine into one scale
  have hsc : sc 1 N * (sc (-(3 * (eH + (cStar - g) * eP))) N * sc (eH - S3.T1 g * eP) N *
      sc (eH - S3.T2 g * eP) N * sc (2 * rf_Bexp true g) N * sc (2 * rf_Bexp false g) N *
      sc (2 * es β + S3.T1 g * eP - eD cStar) N * sc (2 * es β + S3.T2 g * eP - eD g) N) = sc E N := by
    simp only [rch_sc_mul N hN]
    congr 1
    simp only [hE]
    ring
  have hN1 : sc 1 N = (N : ℝ) := by unfold sc; simp
  have hsq1 : (K' * sc (rf_Bexp true g) N) ^ 2 = K' ^ 2 * sc (2 * rf_Bexp true g) N := by
    rw [mul_pow, rfb_pow N hN]; norm_num
  have hsq2 : (K' * sc (rf_Bexp false g) N) ^ 2 = K' ^ 2 * sc (2 * rf_Bexp false g) N := by
    rw [mul_pow, rfb_pow N hN]; norm_num
  have hprod : (N : ℝ) * (8 * (1 / sc (eH + (cStar - g) * eP) N ^ 3) *
        (sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N) *
        ((K' * sc (rf_Bexp true g) N) ^ 2 * (K' * sc (rf_Bexp false g) N) ^ 2)) *
      ((Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc (2 * es β + S3.T1 g * eP - eD cStar) N) *
        (Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc (2 * es β + S3.T2 g * eP - eD g) N))
      = (8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2)) *
        (likelihoodScale N * (likelihoodScale N * (sc 1 N * (sc (-(3 * (eH + (cStar - g) * eP))) N *
          sc (eH - S3.T1 g * eP) N * sc (eH - S3.T2 g * eP) N * sc (2 * rf_Bexp true g) N *
          sc (2 * rf_Bexp false g) N * sc (2 * es β + S3.T1 g * eP - eD cStar) N *
          sc (2 * es β + S3.T2 g * eP - eD g) N)))) := by
    rw [hsq1, hsq2, rfb_inv3 N hN, hN1.symm]
    ring
  have hpE : likelihoodScale N * sc E N = sc (1 + ep + 4 * es β - eD cStar - eD g + (S3.T1 g + S3.T2 g) * eP
      + 3 * (eH - S3.T1 g * eP) + 3 * (eH - S3.T2 g * eP) + 4 * eW - 2 * rch_J2e g
      - 3 * (eH + (cStar - g) * eP)) N := by
    rw [hp, hEe, rch_sc_mul N hN]
    congr 1
    ring
  have hn6' : sc (1 + ep + 4 * es β - eD cStar - eD g + (S3.T1 g + S3.T2 g) * eP
      + 3 * (eH - S3.T1 g * eP) + 3 * (eH - S3.T2 g * eP) + 4 * eW - 2 * rch_J2e g
      - 3 * (eH + (cStar - g) * eP)) N ≤ sc (-rch_delta) N :=
    rch_sc_mono N (by omega) hn6
  have hγ : sc (rch_delta - 2 * (1 / 10000) * eP) N * sc (-rch_delta) N = sc (-(2 * (1 / 10000)) * eP) N := by
    rw [rch_sc_mul N hN]
    congr 1
    ring
  have hKL : 0 ≤ 8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2) := by positivity
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hs0 : 0 ≤ sc (-rch_delta) N := (rch_sc_pos N hN _).le
  rw [hprod, hsc]
  calc (8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2)) *
        (likelihoodScale N * (likelihoodScale N * sc E N))
      = likelihoodScale N * ((8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2)) *
          sc (1 + ep + 4 * es β - eD cStar - eD g + (S3.T1 g + S3.T2 g) * eP
          + 3 * (eH - S3.T1 g * eP) + 3 * (eH - S3.T2 g * eP) + 4 * eW - 2 * rch_J2e g
          - 3 * (eH + (cStar - g) * eP)) N) := by rw [← hpE]; ring
    _ ≤ likelihoodScale N * ((8 * K' ^ 4 * Cw ^ 2 * CR ^ 2 * logScale N ^ (2 * ml + 2)) * sc (-rch_delta) N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn6' hKL) hp0
    _ ≤ likelihoodScale N * (sc (rch_delta - 2 * (1 / 10000) * eP) N * sc (-rch_delta) N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbig hs0) hp0
    _ = likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N := by rw [hγ]

/-- The size of one list, from `card · min(1,U) ≤ Y`: at most `p P^{-2κ}` when the exponent
`a + v` is at most `-δ`, where `U_c = P^{-v}`. -/
lemma rfb_size_final (N : ℕ) (hN : 2 ≤ N) (Cw CR : ℝ) (ml : ℕ) (hCw : 0 ≤ Cw) (hCR : 0 ≤ CR)
    (a v : ℝ) (ha : a + v * eP ≤ -rch_delta) (Ucv : ℝ) (hUc : Ucv = sc (-v * eP) N)
    (hbig : 2 * Cw * CR * logScale N ^ (ml + 1) ≤ sc (rch_delta - 2 * (1 / 10000) * eP) N)
    (card M : ℝ) (hcard : card * M ≤ Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc a N)
    (hMU : Ucv / 2 ≤ M) (hM0 : 0 < M) (hcard0 : 0 ≤ card) :
    card ≤ likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hUcpos : 0 < Ucv := by rw [hUc]; exact rch_sc_pos N hN _
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hL0 : 0 ≤ logScale N ^ (ml + 1) := by
    have := ro_logScale_ge hN; positivity
  have hsa : sc a N ≤ sc (-rch_delta - v * eP) N := rch_sc_mono N (by omega) (by linarith)
  have hsplit : sc (-rch_delta - v * eP) N = sc (-rch_delta) N * Ucv := by
    rw [hUc, rch_sc_mul N hN]
    congr 1
    ring
  have hγ : sc (rch_delta - 2 * (1 / 10000) * eP) N * sc (-rch_delta) N = sc (-(2 * (1 / 10000)) * eP) N := by
    rw [rch_sc_mul N hN]
    congr 1
    ring
  have hs0 : 0 ≤ sc (-rch_delta) N := (rch_sc_pos N hN _).le
  have hZ0 : 0 ≤ Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc a N := by
    have := rch_sc_pos N hN a
    unfold likelihoodScale
    positivity
  refine (rfb_card card M Ucv _ hMU hUcpos hcard0 hZ0 hcard).trans ?_
  rw [div_le_iff₀ hUcpos]
  have hZ : Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc a N ≤
      (Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N)) * (sc (-rch_delta) N * Ucv) :=
    mul_le_mul_of_nonneg_left (hsa.trans hsplit.le) (by positivity)
  calc 2 * (Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N) * sc a N)
      ≤ 2 * ((Cw * logScale N ^ (ml + 1) * (CR * likelihoodScale N)) * (sc (-rch_delta) N * Ucv)) :=
        by linarith
    _ = (likelihoodScale N * Ucv) * ((2 * Cw * CR * logScale N ^ (ml + 1)) * sc (-rch_delta) N) := by ring
    _ ≤ (likelihoodScale N * Ucv) * (sc (rch_delta - 2 * (1 / 10000) * eP) N * sc (-rch_delta) N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbig hs0) (by positivity)
    _ = (likelihoodScale N * Ucv) * sc (-(2 * (1 / 10000)) * eP) N := by rw [hγ]
    _ = likelihoodScale N * sc (-(2 * (1 / 10000)) * eP) N * Ucv := by ring

lemma rfb_Amax_grp (D : Block N) (H : Entries N) (t : ℝ) {y j : Fin N} (h : D.grp y = D.grp j) :
    H.Amax D t y = H.Amax D t j := by
  unfold Entries.Amax
  rw [h]

/-- One list: `card · min(1,U) ≤ C₁ C L^{ml+1} (CR p) · a` from the bound of `rch_list`. -/
lemma rfb_one_list (card M Cl C1 L k CR p Ey Q X A a : ℝ) (ml : ℕ) (hM : 0 < M)
    (hA : A = Ey / (C1 * L)) (hEy : 0 < Ey) (hC1 : 0 < C1) (hL : 0 < L) (hCl : 0 ≤ Cl)
    (hk : k ≤ CR * p) (ha : Q * X / Ey = a) (ha0 : 0 ≤ a)
    (hcard : card ≤ Cl * L ^ ml * (k * Q * X / (A * M))) :
    card * M ≤ Cl * C1 * L ^ (ml + 1) * (CR * p) * a := by
  have h1 := rf_size_alg card Cl L k Q X A M C1 Ey ml hM hA hEy hC1 hL hcard
  rw [ha] at h1
  have hpos : 0 ≤ Cl * C1 * L ^ (ml + 1) := mul_nonneg (mul_nonneg hCl hC1.le) (pow_nonneg hL.le _)
  calc card * M ≤ Cl * C1 * L ^ (ml + 1) * k * a := h1
    _ ≤ Cl * C1 * L ^ (ml + 1) * (CR * p) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hpos) ha0

/-- Absorption of a logarithmic power: `K₀ L ≤ N^γ` from the two bounds of the powers. -/
lemma rfb_big (N : ℕ) (hN : 2 ≤ N) (γ K₀ Cη Lx : ℝ) (hK0 : 0 ≤ K₀)
    (hLx : Lx ≤ Cη * sc (γ / 2) N) (hKC : K₀ * Cη ≤ sc (γ / 2) N) : K₀ * Lx ≤ sc γ N := by
  have hs : 0 ≤ sc (γ / 2) N := (rch_sc_pos N hN _).le
  have h1 : K₀ * Lx ≤ K₀ * (Cη * sc (γ / 2) N) := mul_le_mul_of_nonneg_left hLx hK0
  have h2 : K₀ * (Cη * sc (γ / 2) N) ≤ sc (γ / 2) N * sc (γ / 2) N := by
    calc K₀ * (Cη * sc (γ / 2) N) = (K₀ * Cη) * sc (γ / 2) N := by ring
      _ ≤ sc (γ / 2) N * sc (γ / 2) N := mul_le_mul_of_nonneg_right hKC hs
  have h3 : sc (γ / 2) N * sc (γ / 2) N = sc γ N := by
    rw [rch_sc_mul N hN]
    congr 1
    ring
  linarith

end ChaosF.Proofs
