module

public import RieszChaos.ProofsB.CutBIII.Mix
public import RieszChaos.ProofsB.Zero.ZlgScore
public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.ProofsB.S3.GoodRowUniform
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

/-!
# `CutSymbolGrowth` for arbitrary `D : CutTrial`

* In both branches of `CutTrial.regime` with `F = g`, the symbol is either
  the bounded-Lipschitz velocity score (`exp = 0`) or a fixed
  `UniformPolynomialSymbolBounds` symbol.
* In the mixture branch `a N = velocityScore (F N)`; the `Zero` bounds
  `zlg_deriv` give `‖D F‖ ≤ C N^{4λ} F` and `‖D² F‖ ≤ C N^{4λ} F`, hence a
  global polynomial bound of the velocity score and its phase derivative.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11
open RieszChaos.Proofs

/-! ## Bounded phase norms of the velocity score and its derivative -/

lemma norm_rkTheta_le_eq (g : Pos →L[ℝ] ℝ) : ‖rkTheta g‖ = ‖g‖ := by
  rw [rkTheta_apply]
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map g

lemma norm_rkVelRestr_apply_le (g : Phase →L[ℝ] ℝ) : ‖rkVelRestr g‖ ≤ ‖g‖ := by
  rw [rkVelRestr_apply]
  calc ‖g.comp rkVel‖ ≤ ‖g‖ * ‖rkVel‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖g‖ * 1 :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)
          (norm_nonneg g)
    _ = ‖g‖ := mul_one _

lemma norm_rkVelRestr_le_one : ‖rkVelRestr‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g => ?_
  calc ‖rkVelRestr g‖ ≤ ‖g‖ := norm_rkVelRestr_apply_le g
    _ = 1 * ‖g‖ := by ring

lemma norm_rkScoreDeriv_le {f : ℝ → Phase → ℝ} {t : ℝ}
    (hC2 : ContDiff ℝ 2 (f t)) (hpos : ∀ z, 0 < f t z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (hD1 : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C1 * f t z)
    (hD2 : ∀ z, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * f t z)
    (z : Phase) :
    ‖rkScoreDeriv f t z‖ ≤ C2 + C1 ^ 2 := by
  let Fz : ℝ := f t z
  have hFz : 0 < Fz := hpos z
  let D2 : Phase →L[ℝ] (Phase →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ (f t)) z
  have hD2norm : ‖D2‖ ≤ C2 * Fz := by
    have heq : ‖D2‖ = ‖iteratedFDeriv ℝ 2 (f t) z‖ := by
      dsimp [D2]
      rw [← norm_iteratedFDeriv_one (f := fderiv ℝ (f t)) (x := z)]
      exact norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f t) (x := z) (n := 1)
    rw [heq]
    exact hD2 z
  let A : Phase →L[ℝ] (Pos →L[ℝ] ℝ) :=
    Fz⁻¹ • (rkVelRestr.comp D2)
  let B : Phase →L[ℝ] (Pos →L[ℝ] ℝ) :=
    ((-(Fz ^ 2)⁻¹) • fderiv ℝ (f t) z).smulRight (rkVelRestr (fderiv ℝ (f t) z))
  have hA : ‖A‖ ≤ C2 := by
    have hcomp : ‖rkVelRestr.comp D2‖ ≤ ‖D2‖ := by
      calc ‖rkVelRestr.comp D2‖ ≤ ‖rkVelRestr‖ * ‖D2‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖D2‖ :=
            mul_le_mul_of_nonneg_right norm_rkVelRestr_le_one (norm_nonneg D2)
        _ = ‖D2‖ := one_mul _
    have hAexp : ‖A‖ ≤ Fz⁻¹ * ‖rkVelRestr.comp D2‖ := by
      dsimp [A]
      refine (ContinuousLinearMap.opNorm_smul_le (𝕜 := ℝ) (Fz⁻¹) (rkVelRestr.comp D2)).trans_eq ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hFz)]
    calc ‖A‖ ≤ Fz⁻¹ * ‖rkVelRestr.comp D2‖ := hAexp
      _ ≤ Fz⁻¹ * ‖D2‖ :=
          mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr hFz.le)
      _ ≤ Fz⁻¹ * (C2 * Fz) :=
          mul_le_mul_of_nonneg_left hD2norm (inv_nonneg.mpr hFz.le)
      _ = C2 := by field_simp [hFz.ne']
  have hB : ‖B‖ ≤ C1 ^ 2 := by
    dsimp [B]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hsc : ‖(-(Fz ^ 2)⁻¹) • fderiv ℝ (f t) z‖ ≤
        (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ := by
      refine (ContinuousLinearMap.opNorm_smul_le (𝕜 := ℝ) (-(Fz ^ 2)⁻¹)
        (fderiv ℝ (f t) z)).trans_eq ?_
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg Fz))]
    have hdf0 : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
    have hinv0 : 0 ≤ (Fz ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg Fz)
    have h1 : (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * ‖rkVelRestr (fderiv ℝ (f t) z)‖ ≤
        (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * ‖fderiv ℝ (f t) z‖ := by
      exact mul_le_mul_of_nonneg_left
        (norm_rkVelRestr_apply_le (fderiv ℝ (f t) z))
        (mul_nonneg hinv0 hdf0)
    have h2 : (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * ‖fderiv ℝ (f t) z‖ ≤
        (Fz ^ 2)⁻¹ * (C1 * Fz) * (C1 * Fz) := by
      have hd := hD1 z
      have hc0 : 0 ≤ C1 * Fz := mul_nonneg hC10 hFz.le
      calc (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * ‖fderiv ℝ (f t) z‖
          ≤ (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * (C1 * Fz) :=
            mul_le_mul_of_nonneg_left hd (mul_nonneg hinv0 hdf0)
        _ ≤ (Fz ^ 2)⁻¹ * (C1 * Fz) * (C1 * Fz) := by
            have := mul_le_mul_of_nonneg_left hd hinv0
            nlinarith [hc0, hinv0, hdf0]
    calc ‖(-(Fz ^ 2)⁻¹) • fderiv ℝ (f t) z‖ *
          ‖rkVelRestr (fderiv ℝ (f t) z)‖
        ≤ ((Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖) *
            ‖rkVelRestr (fderiv ℝ (f t) z)‖ :=
          mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
      _ ≤ (Fz ^ 2)⁻¹ * ‖fderiv ℝ (f t) z‖ * ‖fderiv ℝ (f t) z‖ := h1
      _ ≤ (Fz ^ 2)⁻¹ * (C1 * Fz) * (C1 * Fz) := h2
      _ = C1 ^ 2 := by field_simp [hFz.ne']
  have hmain : ∀ v : Phase, ‖rkScoreDeriv f t z v‖ ≤ (C2 + C1 ^ 2) * ‖v‖ := by
    intro v
    have hfun : rkScoreDeriv f t z = rkTheta.comp (A + B) := rfl
    rw [hfun]
    have hv : (rkTheta.comp (A + B)) v = rkTheta ((A + B) v) := rfl
    rw [hv]
    calc ‖rkTheta ((A + B) v)‖ = ‖(A + B) v‖ := norm_rkTheta_le_eq ((A + B) v)
      _ ≤ ‖A + B‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖A‖ + ‖B‖) * ‖v‖ := by
          have hAB : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
          exact mul_le_mul_of_nonneg_right hAB (norm_nonneg v)
      _ ≤ (C2 + C1 ^ 2) * ‖v‖ := by
          have hsum : ‖A‖ + ‖B‖ ≤ C2 + C1 ^ 2 := by linarith [hA, hB]
          exact mul_le_mul_of_nonneg_right hsum (norm_nonneg v)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hmain

/-! ## Mixture symbol growth -/

lemma cutMixEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < cutMixEta N := by
  unfold cutMixEta
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos hNpos _)

lemma cutMixEta_rpow_neg_quarter {N : ℕ} (hN : 2 ≤ N) :
    (cutMixEta N) ^ (-(1 / 4 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
  rw [cutMixEta_eq_rpow hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← Real.rpow_mul hNpos.le]
  congr 1
  norm_num

noncomputable def mix_symbol_growth (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N : ℕ, D.a N = velocityScore (D.F N)) :
    CutSymbolGrowth D.T D.a := by
  classical
  let hf : FlatProfile D.α D.T D.g := flatProfile_of_cutMixture D.hT hm
  let hE : ZlgEnvelope D.g (mixG hm) := zlgEnvelope_of_cutMixture hm
  let h1ex := zlg_deriv (hα := D.hα) (h := hf) (hE := hE)
    (n := 1) (by norm_num) (lam := 1 / 8) (by norm_num) (by norm_num)
  let C1 : ℝ := Classical.choose h1ex
  have hC1spec := Classical.choose_spec h1ex
  have hC10 : 0 ≤ C1 := hC1spec.1
  have hC1 := hC1spec.2
  let h2ex := zlg_deriv (hα := D.hα) (h := hf) (hE := hE)
    (n := 2) (by norm_num) (lam := 1 / 8) (by norm_num) (by norm_num)
  let C2 : ℝ := Classical.choose h2ex
  have hC2spec := Classical.choose_spec h2ex
  have hC20 : 0 ≤ C2 := hC2spec.1
  have hC2 := hC2spec.2
  let Cbig : ℝ := C1 + C1 ^ 2 + C2 + 1
  have hCbig0 : 0 ≤ Cbig := by
    dsimp [Cbig]
    have hsq : 0 ≤ C1 ^ 2 := sq_nonneg C1
    linarith
  -- positivity and C² regularity of the mixture density
  have hFpos : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      0 < D.F N t z := by
    intro N hN t ht z
    rw [cutMixture_F_eq_zlgF D hm N ht]
    unfold zlgF
    have hηpos : 0 < cutMixEta N := cutMixEta_pos hN
    have hηhalf : cutMixEta N ≤ 1 / 2 := cutMixEta_le_half N
    have hg0 : 0 ≤ D.g t z := hm.nonnegative t ht z
    have hGpos : 0 < zlgG D.hα hf (mixG hm) t z := zlgG_pos D.hα hf hE t z
    have h1 : 0 ≤ (1 - cutMixEta N) * D.g t z :=
      mul_nonneg (by linarith) hg0
    have h2 : 0 < cutMixEta N * zlgG D.hα hf (mixG hm) t z := mul_pos hηpos hGpos
    linarith
  have hFC2 : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 2 (D.F N t) := by
    intro N hN t ht
    rw [cutMixture_F_eq_zlgF D hm N ht]
    unfold zlgF
    have hg : ContDiff ℝ (⊤ : ℕ∞) (D.g t) := hf.schwartz.contDiff t ht
    have hG : ContDiff ℝ (⊤ : ℕ∞) (zlgG D.hα hf (mixG hm) t) :=
      zlgG_contDiff D.hα hf hE ht
    exact ((contDiff_const.mul hg).add (contDiff_const.mul hG)).of_le (by norm_num)
  -- first and second derivative bounds in terms of the density
  have hD1F : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      ‖fderiv ℝ (D.F N t) z‖ ≤ C1 * (N : ℝ) ^ (1 / 2 : ℝ) * D.F N t z := by
    intro N hN t ht z
    have hN1 : 1 ≤ N := by omega
    have hηmem : cutMixEta N ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨cutMixEta_pos hN1, cutMixEta_le_half N⟩
    have h := (hC1 (cutMixEta N) hηmem t ht z).2
    have hnorm : ‖fderiv ℝ (D.F N t) z‖ =
        ‖iteratedFDeriv ℝ 1 (zlgF D.hα hf (mixG hm) (cutMixEta N) t) z‖ := by
      rw [cutMixture_F_eq_zlgF D hm N ht, norm_iteratedFDeriv_one]
    rw [hnorm]
    calc ‖iteratedFDeriv ℝ 1 (zlgF D.hα hf (mixG hm) (cutMixEta N) t) z‖
        ≤ C1 * (cutMixEta N) ^ (-(2 * (1 / 8) : ℝ)) *
            zlgF D.hα hf (mixG hm) (cutMixEta N) t z := h
      _ = C1 * (N : ℝ) ^ (1 / 2 : ℝ) * D.F N t z := by
          have hpow : (cutMixEta N) ^ (-(2 * (1 / 8) : ℝ)) =
              (N : ℝ) ^ (1 / 2 : ℝ) := by
            convert cutMixEta_rpow_neg_quarter hN using 2
            norm_num
          rw [hpow, ← cutMixture_F_eq_zlgF D hm N ht]
  have hD2F : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤
        C2 * (N : ℝ) ^ (1 / 2 : ℝ) * D.F N t z := by
    intro N hN t ht z
    have hN1 : 1 ≤ N := by omega
    have hηmem : cutMixEta N ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨cutMixEta_pos hN1, cutMixEta_le_half N⟩
    have h := (hC2 (cutMixEta N) hηmem t ht z).2
    have hnorm : ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ =
        ‖iteratedFDeriv ℝ 2 (zlgF D.hα hf (mixG hm) (cutMixEta N) t) z‖ := by
      rw [cutMixture_F_eq_zlgF D hm N ht]
    rw [hnorm]
    calc ‖iteratedFDeriv ℝ 2 (zlgF D.hα hf (mixG hm) (cutMixEta N) t) z‖
        ≤ C2 * (cutMixEta N) ^ (-(2 * (1 / 8) : ℝ)) *
            zlgF D.hα hf (mixG hm) (cutMixEta N) t z := h
      _ = C2 * (N : ℝ) ^ (1 / 2 : ℝ) * D.F N t z := by
          have hpow : (cutMixEta N) ^ (-(2 * (1 / 8) : ℝ)) =
              (N : ℝ) ^ (1 / 2 : ℝ) := by
            convert cutMixEta_rpow_neg_quarter hN using 2
            norm_num
          rw [hpow, ← cutMixture_F_eq_zlgF D hm N ht]
  refine
    { exp := 0
      differentiable := by
        intro N hN t ht z
        rw [ha N]
        exact (rk_velocityScore_hasFDerivAt (f := D.F N) (t := t) (hFC2 N hN t ht)
          (hFpos N hN t ht) z).differentiableAt
      bound := ?_ }
  refine ⟨Cbig, 1, hCbig0, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro t ht z
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpow0 : japaneseBracket z ^ 0 = 1 := pow_zero _
  have hD1 := hD1F N hN t ht z
  have hD2 := hD2F N hN t ht z
  have hFpos_N := hFpos N hN1 t ht z
  have hC2_N := hFC2 N hN1 t ht
  -- value bound
  have hval : ‖velocityScore (D.F N) t z‖ ≤ C1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hC1' : ContDiff ℝ 1 (D.F N t) := hC2_N.of_le (by norm_num)
    rw [rk_velocityScore_eq (f := D.F N) (t := t) hC1' (hFpos N hN1 t ht) z]
    have hstep : ‖rkTheta ((D.F N t z)⁻¹ •
          rkVelRestr (fderiv ℝ (D.F N t) z))‖ =
        ‖(D.F N t z)⁻¹ • rkVelRestr (fderiv ℝ (D.F N t) z)‖ :=
      norm_rkTheta_le_eq _
    rw [hstep, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hFpos_N)]
    calc (D.F N t z)⁻¹ * ‖rkVelRestr (fderiv ℝ (D.F N t) z)‖
        ≤ (D.F N t z)⁻¹ * ‖fderiv ℝ (D.F N t) z‖ := by
          gcongr
          exact norm_rkVelRestr_apply_le _
      _ ≤ (D.F N t z)⁻¹ *
            (C1 * (N : ℝ) ^ (1 / 2 : ℝ) * D.F N t z) := by
          gcongr
      _ = C1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          field_simp [hFpos_N.ne']
  have hJs : japaneseBracket z ^ 0 = 1 := pow_zero _
  constructor
  · rw [ha N]
    have hle : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hNge1
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa [Real.rpow_one] using this
    have hC1le : C1 ≤ Cbig := by dsimp [Cbig]; nlinarith [hC20, sq_nonneg C1]
    calc ‖velocityScore (D.F N) t z‖ ≤ C1 * (N : ℝ) ^ (1 / 2 : ℝ) := hval
      _ ≤ Cbig * (N : ℝ) :=
          mul_le_mul hC1le hle (Real.rpow_nonneg hNpos.le _) hCbig0
      _ = Cbig * (N : ℝ) ^ (1 : ℝ) * japaneseBracket z ^ 0 := by
          rw [Real.rpow_one, hJs, mul_one]
  · rw [ha N]
    have hfd : fderiv ℝ (fun w => velocityScore (D.F N) t w) z =
        rkScoreDeriv (D.F N) t z := by
      exact (rk_velocityScore_hasFDerivAt (f := D.F N) (t := t) hC2_N
        (hFpos N hN1 t ht) z).fderiv
    rw [hfd]
    have hC1n0 : 0 ≤ C1 * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_nonneg hC10 (Real.rpow_nonneg hNpos.le _)
    have hC2n0 : 0 ≤ C2 * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_nonneg hC20 (Real.rpow_nonneg hNpos.le _)
    have hsc := norm_rkScoreDeriv_le (f := D.F N) (t := t) hC2_N
      (hFpos N hN1 t ht) hC1n0 hC2n0
      (fun w => by simpa [mul_assoc] using hD1F N hN t ht w)
      (fun w => by simpa [mul_assoc] using hD2F N hN t ht w) z
    have hsqr : (C1 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = C1 ^ 2 * (N : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hNpos.le]
      norm_num
    calc ‖rkScoreDeriv (D.F N) t z‖
        ≤ C2 * (N : ℝ) ^ (1 / 2 : ℝ) + (C1 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := hsc
      _ = C2 * (N : ℝ) ^ (1 / 2 : ℝ) + C1 ^ 2 * (N : ℝ) := by rw [hsqr]
      _ ≤ C2 * (N : ℝ) + C1 ^ 2 * (N : ℝ) := by
          have hle : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le hNge1
              (by norm_num : (1 / 2 : ℝ) ≤ 1)
            simpa [Real.rpow_one] using this
          have h1 : C2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ C2 * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hle hC20
          have h2 : C1 ^ 2 * (N : ℝ) ≤ C1 ^ 2 * (N : ℝ) := le_rfl
          linarith
      _ = (C2 + C1 ^ 2) * (N : ℝ) := by ring
      _ ≤ Cbig * (N : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hNpos.le
          dsimp [Cbig]
          have hsq : 0 ≤ C1 ^ 2 := sq_nonneg C1
          linarith
      _ = Cbig * (N : ℝ) ^ (1 : ℝ) * japaneseBracket z ^ 0 := by
          rw [Real.rpow_one, hJs, mul_one]

/-! ## Symbol growth in the exact-law branch -/

noncomputable def cutSymbolGrowth_of_score
    {α T : ℝ} {g : ℝ → Phase → ℝ} (hbase : BaseProfile α T g) :
    CutSymbolGrowth T (fun _ t => velocityScore g t) where
  exp := 0
  differentiable := by
    intro N hN t ht
    have hC2 : ContDiff ℝ 2 (g t) := (hbase.schwartz.contDiff t ht).of_le (by norm_num)
    have hpos : ∀ z : Phase, 0 < g t z := fun z => hbase.positive t ht z
    exact fun z => (RieszChaos.Proofs.rk_velocityScore_hasFDerivAt hC2 hpos z).differentiableAt
  bound := by
    obtain ⟨Cψ, hCψ0, hψb⟩ := hbase.score_boundedLipschitz.bounded
    obtain ⟨L, hL0, hψL⟩ := hbase.score_boundedLipschitz.lipschitz
    refine ⟨max Cψ (2 * L), 0, le_trans hCψ0 (le_max_left _ _), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro t ht z
    have hjb0 : japaneseBracket z ^ 0 = 1 := pow_zero _
    constructor
    · have h := hψb t ht z
      rw [hjb0, mul_one, Real.rpow_zero, mul_one]
      exact h.trans (le_max_left _ _)
    · have hder := RieszChaos.Proofs.rk_velocityScore_fderiv_bound (L := L)
        (g := fun z' : Phase => velocityScore g t z') (fun z z' => hψL t ht z z') hL0 z
      rw [hjb0, mul_one, Real.rpow_zero, mul_one]
      exact hder.trans (le_max_right _ _)

noncomputable def cutSymbolGrowth_of_polynomialSymbol
    {T : ℝ} {A : ℝ → Phase → Pos} (hA : UniformPolynomialSymbolBounds T A) :
    CutSymbolGrowth T (fun _ => A) :=
  let h0 := hA.bound 0
  let h1 := hA.bound 1
  let k0 : ℕ := Classical.choose h0
  let k1 : ℕ := Classical.choose h1
  let e : ℕ := max k0 k1
  { exp := e
    differentiable := by
      intro N hN t ht
      exact (hA.smooth t ht).differentiable (by simp)
    bound := by
      obtain ⟨C0, hC00, hb0⟩ := Classical.choose_spec h0
      obtain ⟨C1, hC10, hb1⟩ := Classical.choose_spec h1
      refine ⟨C0 + C1, 0, add_nonneg hC00 hC10, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      intro t ht z
      constructor
      · have h := hb0 t ht z
        rw [norm_iteratedFDeriv_zero] at h
        have hjb1 : 1 ≤ japaneseBracket z := RieszChaos.Proofs.pr_jb_one_le z
        have hjn : 0 ≤ japaneseBracket z ^ e := pow_nonneg (by linarith) e
        have hpow : japaneseBracket z ^ k0 ≤ japaneseBracket z ^ e :=
          pow_le_pow_right₀ hjb1 (le_max_left _ _)
        calc ‖A t z‖ ≤ C0 * japaneseBracket z ^ k0 := h
          _ ≤ C0 * japaneseBracket z ^ e := mul_le_mul_of_nonneg_left hpow hC00
          _ ≤ (C0 + C1) * japaneseBracket z ^ e := by
              refine mul_le_mul_of_nonneg_right ?_ hjn
              linarith
          _ = (C0 + C1) * (N : ℝ) ^ (0 : ℝ) * japaneseBracket z ^ e := by
              have hN0 : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
              rw [hN0, mul_one]
      · have h := hb1 t ht z
        rw [norm_iteratedFDeriv_one] at h
        have hjb1 : 1 ≤ japaneseBracket z := RieszChaos.Proofs.pr_jb_one_le z
        have hjn : 0 ≤ japaneseBracket z ^ e := pow_nonneg (by linarith) e
        have hpow : japaneseBracket z ^ k1 ≤ japaneseBracket z ^ e :=
          pow_le_pow_right₀ hjb1 (le_max_right _ _)
        calc ‖fderiv ℝ (A t) z‖ ≤ C1 * japaneseBracket z ^ k1 := h
          _ ≤ C1 * japaneseBracket z ^ e := mul_le_mul_of_nonneg_left hpow hC10
          _ ≤ (C0 + C1) * japaneseBracket z ^ e := by
              refine mul_le_mul_of_nonneg_right ?_ hjn
              linarith
          _ = (C0 + C1) * (N : ℝ) ^ (0 : ℝ) * japaneseBracket z ^ e := by
              have hN0 : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
              rw [hN0, mul_one] }

/-- Growth of a family of symbols with the bounds of a mixture score. -/
noncomputable def cutSymbolGrowth_of_small {T : ℝ} {a : ℕ → ℝ → Phase → Pos}
    (ha : CutSmallSymbol T a) : CutSymbolGrowth T a where
  exp := 0
  differentiable := by
    obtain ⟨_, _, H⟩ := ha.jets 1 one_pos
    exact fun N hN t ht => (H N hN t ht).1.differentiable (by simp)
  bound := by
    obtain ⟨C, hC, H⟩ := ha.jets 1 one_pos
    refine ⟨C, 1, hC, (eventually_ge_atTop 1).mono fun N hN t ht z => ?_⟩
    rw [pow_zero, mul_one]
    constructor
    · simpa only [norm_iteratedFDeriv_zero] using (H N hN t ht).2 0 (by omega) z
    · simpa only [norm_iteratedFDeriv_one] using (H N hN t ht).2 1 le_rfl z

/-- `CutSymbolGrowth` for an arbitrary `CutTrial` (both regimes). -/
lemma cutSymbolGrowth_nonempty (D : CutTrial) : Nonempty (CutSymbolGrowth D.T D.a) := by
  rcases D.regime with ⟨hFg, hbase, hreg1⟩ | ⟨hm, ha | ⟨_, ha⟩⟩
  · rcases hreg1 with ⟨hstrong, hscore⟩ | ⟨hα2, hpLog, A, hA, hsym⟩
    · have hfun : D.a = fun _ t => velocityScore D.g t := by
        funext N t
        exact congrFun (hscore N) t
      rw [hfun]
      exact ⟨cutSymbolGrowth_of_score hbase⟩
    · have hfun : D.a = fun _ => A := by
        funext N
        exact hsym N
      rw [hfun]
      exact ⟨cutSymbolGrowth_of_polynomialSymbol hA⟩
  · exact ⟨mix_symbol_growth D hm ha⟩
  · exact ⟨cutSymbolGrowth_of_small ha⟩

noncomputable def cutSymbolGrowth_of_cutTrial (D : CutTrial) :
    CutSymbolGrowth D.T D.a :=
  Classical.choice (cutSymbolGrowth_nonempty D)

end RieszChaos.ProofsB.CutBIII
