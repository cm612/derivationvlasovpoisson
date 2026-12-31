module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform04
public import RieszChaos.ProofsB.SignCore.SgeForceOp
public import RieszChaos.ProofsB.SignCore.SgeForceRadius

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_WBu_predictionRadius_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) (-1) C
        (fun q : Phase => predictionRadius row N lval q.2) := by
  choose CR hCR0 hCR using fun m =>
    sge_predictionRadius_iteratedFDeriv_le row hd m
  refine ⟨CR, hCR0, ?_⟩
  intro N hN lval hl hlh p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WBu.of_snd_smooth (F := ℝ) (g := fun W : Pos => predictionRadius row N lval W)
    (C := CR) hp hh hB0 hB1
    (contDiff_predictionRadius row N lval hθpos) ?_ hCR0
  intro k
  have hbound := hCR k hN hl hlh p.2
  have hstep : predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2) ^ (-(k : ℝ)) ≤
      (signH row N) ^ k * (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by
    have h := predictionRadius_mul_rho_rpow_le row hd hN hl hlh p.2 k
    have hexp : (1 : ℝ) - (k : ℝ) = -(-1 : ℝ) - (k : ℝ) := by ring
    rwa [hexp] at h
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionRadius row N lval W) p.2‖
      ≤ CR k * predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ)) := hbound
    _ = CR k * (predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ))) := by ring
    _ ≤ CR k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (hCR0 k)
    _ = CR k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by ring

lemma sge_WBu_predictionQAlpha_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 C
        (fun q : Phase => predictionQAlpha row N lval q.2) := by
  choose Cα hCα0 hCα using fun m =>
    sge_predictionQAlpha_iteratedFDeriv_le row hrow hd m
  refine ⟨Cα, hCα0, ?_⟩
  intro N hN lval hl hlh p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (predictionQAlpha row N lval) := by
    have hfun : predictionQAlpha row N lval =
        fun W : Pos => ‖W‖ ^ 2 * predictionQGamma row N lval W := rfl
    rw [hfun]
    exact (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).mul
      (contDiff_predictionQGamma row hrow hd hN hl hlh)
  refine WBu.of_snd_smooth (F := ℝ) (g := predictionQAlpha row N lval)
    (C := Cα) hp hh hB0 hB1 hcd ?_ hCα0
  intro k
  have hbound := hCα k hN hl hlh p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 0
  have hfactor'' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2)) ≤
      (predictionRho row N lval p.2) ^ (-(k : ℝ)) := by
    simpa using hfactor
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 k
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionQAlpha row N lval W) p.2‖
      ≤ Cα k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2))) := hbound
    _ ≤ Cα k * (predictionRho row N lval p.2) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor'' (hCα0 k)
    _ ≤ Cα k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hrho (hCα0 k)
    _ = Cα k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(0 : ℝ) - (k : ℝ)) := by
        rw [show -(0 : ℝ) - (k : ℝ) = -(k : ℝ) by ring]
        ring

lemma sge_WBu_predictionQL_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 C
        (fun q : Phase => predictionQL row N lval q.2) := by
  choose C hC0 hC using fun m =>
    sge_predictionQL_iteratedFDeriv_clm_le row hrow hd m
  refine ⟨C, hC0, ?_⟩
  intro N hN lval hl hlh p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WBu.of_snd_smooth (F := Pos →L[ℝ] Pos) (g := predictionQL row N lval)
    (C := C) hp hh hB0 hB1 (contDiff_predictionQL row hrow hd hN hl hlh) ?_ hC0
  intro k
  have hbound := hC k hN hl hlh p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 0
  have hfactor'' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2)) ≤
      (predictionRho row N lval p.2) ^ (-(k : ℝ)) := by
    simpa using hfactor
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 k
  calc ‖iteratedFDeriv ℝ k (predictionQL row N lval) p.2‖
      ≤ C k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2))) := hbound
    _ ≤ C k * (predictionRho row N lval p.2) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor'' (hC0 k)
    _ ≤ C k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hrho (hC0 k)
    _ = C k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(0 : ℝ) - (k : ℝ)) := by
        rw [show -(0 : ℝ) - (k : ℝ) = -(k : ℝ) by ring]
        ring

#print axioms sge_WBu_predictionRadius_snd
#print axioms sge_WBu_predictionQAlpha_snd
#print axioms sge_WBu_predictionQL_snd

end RieszChaos.ProofsB
