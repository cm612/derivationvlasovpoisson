module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: scales for occupation on short intervals (L10086–10155) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xT xD xo xr lp_absorb)

private lemma lngB_occ_absorb (A : ℝ) (m : ℕ) {e e' : ℝ} (he : e < e') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      A * logScale N ^ m * sc e N ≤ (1 / 2) * sc e' N := by
  obtain ⟨N₀, hN₀⟩ := pth_log_small A (e' - e) m (sub_pos.mpr he)
  refine ⟨N₀, fun N hN' hN => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hn (e' - e))).mp (hN₀ N hN')
  calc
    _ ≤ ((1 / 2) * sc (e' - e) N) * sc e N :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hn.le _)
    _ = _ := by unfold sc; rw [mul_assoc, ← Real.rpow_add hn, sub_add_cancel]

theorem lngB_occ_scale (P : Pm) (hp : 0 < P.C) (hcr : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β, BetaRange β →
      let ε := coreRadius β N
      let R := sc (xT + xD) N
      let δ := sc (-(3 / 5)) N
      let M := 10000 * P.Lc N * N
      (16 * M + N) * ε ^ 2 ≤ 1 ∧
      (16 * charge N / ε ^ 2) * (P.CR * likelihoodScale N + (M * R ^ 3 + 1)) * δ ≤ sc xo N / 8 ∧
      100 * logScale N ^ 2 * δ ≤ R ∧ 16 * sc xr N ≤ sc xo N := by
  let A := P.CR + (10000 * P.C + 1)
  obtain ⟨Nf, hf⟩ := lngB_occ_absorb (160000 * P.C + 1) P.mc (e := -2 / 5) (e' := 0) (by norm_num)
  obtain ⟨Nv, hv⟩ := lngB_occ_absorb (64 * A) P.mc (e := -21685 * eta) (e' := xo) (by norm_num [xo, eta])
  obtain ⟨Nd, hd⟩ := lngB_occ_absorb 100 2 (e := -(3 / 5)) (e' := xT + xD) (by norm_num [xT, xD, eta])
  obtain ⟨Nr, hr⟩ := lp_absorb 16 (xo - xr) (by norm_num [xo, xr, eta])
  refine ⟨Nf + Nv + Nd + Nr, ?_⟩
  intro N hlarge hN β hβ ε R δ M
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hle {e e' : ℝ} (h : e ≤ e') : sc e N ≤ sc e' N := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hadd (e e' : ℝ) : sc e N * sc e' N = sc (e + e') N := (Real.rpow_add hn e e').symm
  have hpos (e : ℝ) : 0 < sc e N := Real.rpow_pos_of_pos hn _
  let L := logScale N ^ P.mc
  have hL : 1 ≤ L := one_le_pow₀ (st_logScale_one hN)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hM : 0 ≤ M := by dsimp [M, Pm.Lc]; positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hδ : 0 < δ := hpos _
  have hεsq : ε ^ 2 = sc (-β * 2) N := (Real.rpow_mul_natCast hn.le _ _).symm
  have hNpow : (N : ℝ) = sc 1 N := (Real.rpow_one _).symm
  have hqpow : charge N = sc (-1) N := (Real.rpow_neg_one _).symm
  have hLp : likelihoodScale N = sc (100315 * eta) N := rfl
  have hnL : (N : ℝ) ≤ L * N := le_mul_of_one_le_left hn.le hL
  have hfar : (16 * M + N) * ε ^ 2 ≤ 1 := by
    calc
      _ ≤ (16 * M + L * N) * ε ^ 2 := mul_le_mul_of_nonneg_right (add_le_add le_rfl hnL) (sq_nonneg _)
      _ = ((160000 * P.C + 1) * L) * ((N : ℝ) * ε ^ 2) := by dsimp [M, Pm.Lc, L]; ring
      _ ≤ ((160000 * P.C + 1) * L) * sc (-2 / 5) N := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hNpow, hεsq, hadd]
        exact hle (by linarith [hβ.1])
      _ ≤ 1 / 2 * sc 0 N := hf N (by omega) hN
      _ ≤ 1 := by unfold sc; norm_num
  have hD : 100 * logScale N ^ 2 * δ ≤ R :=
    (hd N (by omega) hN).trans (by exact mul_le_of_le_one_left (hpos _).le (by norm_num))
  have hR : 16 * sc xr N ≤ sc xo N := by
    calc
      _ ≤ sc (xo - xr) N * sc xr N := mul_le_mul_of_nonneg_right (hr N (by omega)) (hpos _).le
      _ = _ := by rw [hadd, sub_add_cancel]
  refine ⟨hfar, ?_, hD, hR⟩
  have hpow : (16 * charge N / ε ^ 2) * δ ≤ 16 * sc (-(122000 * eta)) N := by
    rw [hqpow, hεsq]
    change (16 * sc (-1) N / sc (-β * 2) N) * sc (-(3 / 5)) N ≤ _
    unfold sc
    rw [mul_div_assoc, ← Real.rpow_sub hn, mul_assoc, ← Real.rpow_add hn]
    exact mul_le_mul_of_nonneg_left (hle (by norm_num [eta]; linarith [hβ.2])) (by norm_num)
  have hB : P.CR * likelihoodScale N + (M * R ^ 3 + 1) ≤ (A * L) * likelihoodScale N := by
    have hp₀ : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
    have hp₁ : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
    have hR3 : R ^ 3 = sc ((xT + xD) * 3) N := (Real.rpow_mul_natCast hn.le _ _).symm
    have hMR : M * R ^ 3 ≤ (10000 * P.C * L) * likelihoodScale N := by
      calc
        _ = (10000 * P.C * L) * ((N : ℝ) * R ^ 3) := by dsimp [M, Pm.Lc, L]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hNpow, hR3, hadd, hLp]
          exact hle (by norm_num [xT, xD, eta])
    have hCR : P.CR * likelihoodScale N ≤ (P.CR * L) * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hcr) hL) hp₀
    have hLP : 1 ≤ L * likelihoodScale N := one_le_mul_of_one_le_of_one_le hL hp₁
    have hsum := add_le_add hCR (add_le_add hMR hLP)
    exact hsum.trans_eq (by dsimp [A]; ring)
  have hB0 : 0 ≤ P.CR * likelihoodScale N + (M * R ^ 3 + 1) := by
    have hCR := zero_le_one.trans hcr
    have hp₀ : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
    have hR₀ : 0 ≤ R := (hpos _).le
    positivity
  have hAL : 0 ≤ A * L := by dsimp [A]; have := zero_le_one.trans hcr; positivity
  calc
    _ = ((16 * charge N / ε ^ 2) * δ) * (P.CR * likelihoodScale N + (M * R ^ 3 + 1)) := by ring
    _ ≤ (16 * sc (-(122000 * eta)) N) * ((A * L) * likelihoodScale N) :=
      mul_le_mul hpow hB hB0 (by have := hpos (-(122000 * eta)); positivity)
    _ = 16 * (A * L) * sc (-21685 * eta) N := by
      rw [hLp, show 16 * sc (-(122000 * eta)) N * (A * L * sc (100315 * eta) N) =
        16 * (A * L) * (sc (-(122000 * eta)) N * sc (100315 * eta) N) by ring,
        hadd, show -(122000 * eta) + 100315 * eta = -21685 * eta by ring]
    _ = ((64 * A) * L * sc (-21685 * eta) N) / 4 := by ring
    _ ≤ ((1 / 2) * sc xo N) / 4 := div_le_div_of_nonneg_right (hv N (by omega) hN) (by norm_num)
    _ = _ := by ring

#print axioms lngB_occ_scale

end ChaosF.Proofs
