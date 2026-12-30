module
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.ProofsB.S4.S4S1First
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase07

/-!
# Recovered auxiliary estimates for the scaled force derivative layer

Compiled auxiliary development recovered from the exhausted S5 higher-order
force member (`smy3c5f10/m1`: `TestScalar3.lean` and `TestForce.lean`):
derivative bounds for `predictionRadius`, `predictionQGamma`,
`predictionQAlpha`, `predictionQL`, the weighted `WB` calculus, the explicit
formula `predictionQ_eq_explicit`, and the kernel/cross-product identities.
It is copied with provenance and mechanical deprecation renames only.
-/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma predictionRho_rpow_neg_le_hB (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (W : Pos) (n : ℕ) :
    (predictionRho row N lval W) ^ (-(n : ℝ)) ≤
      (signH row N) ^ n * (predictionRadius row N lval W) ^ (-(n : ℝ)) := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρinv : (predictionRho row N lval W)⁻¹ ≤ signH row N / predictionRadius row N lval W := by
    have h := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh W
    have hBinv : 0 ≤ (predictionRadius row N lval W)⁻¹ := inv_nonneg.mpr hBpos.le
    calc (predictionRho row N lval W)⁻¹
        = (predictionRadius row N lval W / predictionRho row N lval W) *
            (predictionRadius row N lval W)⁻¹ := by
          field_simp [hBpos.ne', hρpos.ne']
      _ ≤ signH row N * (predictionRadius row N lval W)⁻¹ :=
          mul_le_mul_of_nonneg_right h hBinv
      _ = signH row N / predictionRadius row N lval W := by rw [div_eq_mul_inv]
  have hρpow : (predictionRho row N lval W) ^ (-(n : ℝ)) =
      ((predictionRho row N lval W)⁻¹) ^ n := by
    rw [Real.rpow_neg hρpos.le, Real.rpow_natCast, _root_.inv_pow]
  have hle1 : ((predictionRho row N lval W)⁻¹) ^ n ≤
      (signH row N / predictionRadius row N lval W) ^ n :=
    pow_le_pow_left₀ (inv_nonneg.mpr hρpos.le) hρinv n
  have hdivpow : (signH row N / predictionRadius row N lval W) ^ n =
      (signH row N) ^ n * ((predictionRadius row N lval W) ^ n)⁻¹ := by
    rw [div_pow, div_eq_mul_inv]
  have hBpow : ((predictionRadius row N lval W) ^ n)⁻¹ =
      (predictionRadius row N lval W) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hBpos.le, Real.rpow_natCast]
  calc (predictionRho row N lval W) ^ (-(n : ℝ))
      = ((predictionRho row N lval W)⁻¹) ^ n := hρpow
    _ ≤ (signH row N / predictionRadius row N lval W) ^ n := hle1
    _ = (signH row N) ^ n * ((predictionRadius row N lval W) ^ n)⁻¹ := hdivpow
    _ = (signH row N) ^ n * (predictionRadius row N lval W) ^ (-(n : ℝ)) := by rw [hBpow]

lemma norm_sq_factor_le_rho (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (W : Pos) (m κ : ℕ) :
    (1 + ‖W‖ ^ 2)⁻¹ *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2 + (κ : ℝ))) ≤
      (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) := by
  set s : ℝ := ‖W‖ ^ 2 with hsdef
  set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
  set a : ℝ := 1 + s with hadef
  set b : ℝ := θ2 + s with hbdef
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have ha1 : (1 : ℝ) ≤ a := by simp only [a]; linarith [sq_nonneg ‖W‖]
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by
    have hθ2pos : 0 < θ2 := by rw [hθ2def]; exact pow_pos hθpos 2
    have hs0 : 0 ≤ s := sq_nonneg ‖W‖
    simp only [b]; linarith
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρsq : predictionRho row N lval W ^ 2 = b / a := by
    simp only [predictionRho_sq, hθ2def, hsdef, a, b, θ2]
  set q : ℝ := (m : ℝ) / 2 + (κ : ℝ) with hqdef
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hρexp : (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) =
      (b / a) ^ (-q) := by
    have h2q : (m : ℝ) + 2 * (κ : ℝ) = 2 * q := by rw [hqdef]; ring
    rw [h2q]
    have hmul := Real.rpow_mul hρpos.le (2 : ℝ) (-q)
    rw [show 2 * (-q) = -(2 * q) by ring] at hmul
    rw [hmul]
    rw [show predictionRho row N lval W ^ (2 : ℝ) = b / a by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hρsq]]
  have hdiv : (b / a) ^ (-q) = a ^ q * b ^ (-q) := by
    rw [Real.div_rpow hbpos.le hapos.le, Real.rpow_neg hapos.le, div_eq_mul_inv]
    have hpos : 0 < a ^ q := Real.rpow_pos_of_pos hapos q
    field_simp [hpos.ne']
  have hsplit : a⁻¹ * b ^ (-q) = a ^ (-(1 + q)) * (a ^ q * b ^ (-q)) := by
    have h := Real.rpow_add hapos (-(1 + q)) q
    have hexp : -(1 + q) + q = -1 := by ring
    rw [hexp, Real.rpow_neg_one] at h
    rw [h]
    ring
  have hle_one : a ^ (-(1 + q)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)
  have htarget_nonneg : 0 ≤ (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) :=
    Real.rpow_nonneg hρpos.le _
  calc (1 + ‖W‖ ^ 2)⁻¹ *
        (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2 + (κ : ℝ)))
      = a⁻¹ * b ^ (-q) := by simp only [a, b, s, θ2, q, hqdef, one_div, ← hsdef, ← hθ2def]
    _ = a ^ (-(1 + q)) * (a ^ q * b ^ (-q)) := hsplit
    _ = a ^ (-(1 + q)) * (b / a) ^ (-q) := by rw [hdiv]
    _ = a ^ (-(1 + q)) * (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) := by
          rw [← hρexp]
    _ ≤ 1 * (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) :=
          mul_le_mul_of_nonneg_right hle_one htarget_nonneg
    _ = (predictionRho row N lval W) ^ (-((m : ℝ) + 2 * (κ : ℝ))) := one_mul _

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma contDiff_predictionQGamma (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => ‖W‖ ^ 2) :=
    contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => 1 + ‖W‖ ^ 2) :=
    contDiff_const.add hnorm
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) :=
    contDiff_const.add hnorm
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2)) :=
    h1.mul h2
  have hne : ∀ W : Pos, (1 + ‖W‖ ^ 2) * (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ≠ 0 := by
    intro W
    have hθ2pos : 0 < predictionTheta row N lval ^ 2 := pow_pos hθpos 2
    positivity
  have h := hprod.inv hne
  have hfun : ((fun W : Pos => (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2))⁻¹) = predictionQGamma row N lval := by
    funext W
    rfl
  rwa [hfun] at h

lemma WB.predictionQGamma_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0) :
    WB p (predictionRadius row N lval p.2) (signH row N) 2
      (fun q : Phase => predictionQGamma row N lval q.2) := by
  choose Cγ hCγ0 hCγ using predictionQGamma_iteratedFDeriv_le row hrow hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  refine WB.of_snd_smooth (g := fun W : Pos => predictionQGamma row N lval W)
    (C := Cγ) hp hh hB0 hB1 (contDiff_predictionQGamma row hrow hd hN hl hlh) ?_ hCγ0
  intro k
  have hbound := hCγ k p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 1
  have hfactor' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2 + 1)) ≤
      (predictionRho row N lval p.2) ^ (-((k : ℝ) + 2)) := by
    simpa using hfactor
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 (k + 2)
  have hcast : (((k + 2 : ℕ) : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
  have hrho' : (predictionRho row N lval p.2) ^ (-((k : ℝ) + 2)) ≤
      (signH row N) ^ (k + 2) * (predictionRadius row N lval p.2) ^ (-((k : ℝ) + 2)) := by
    simpa [hcast] using hrho
  have hh2 : (signH row N) ^ (k + 2) ≤ (signH row N) ^ k := by
    rw [pow_add]
    have hsq : (signH row N) ^ 2 ≤ 1 := by
      have h1 : (signH row N) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hh.le hh1 2
      simpa using h1
    calc (signH row N) ^ k * (signH row N) ^ 2 ≤ (signH row N) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg hh.le k)
      _ = (signH row N) ^ k := mul_one _
  have hBr : (predictionRadius row N lval p.2) ^ (-((k : ℝ) + 2)) =
      (predictionRadius row N lval p.2) ^ (-(2 : ℝ) - (k : ℝ)) := by
    congr 1; ring
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionQGamma row N lval W) p.2‖
      ≤ Cγ k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2 + 1))) := hbound
    _ ≤ Cγ k * (predictionRho row N lval p.2) ^ (-((k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hfactor' (hCγ0 k)
    _ ≤ Cγ k * ((signH row N) ^ (k + 2) *
          (predictionRadius row N lval p.2) ^ (-((k : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hrho' (hCγ0 k)
    _ ≤ Cγ k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(2 : ℝ) - (k : ℝ))) := by
        rw [hBr]
        refine mul_le_mul_of_nonneg_left ?_ (hCγ0 k)
        exact mul_le_mul_of_nonneg_right hh2
          (Real.rpow_nonneg hB0.le _)
    _ = Cγ k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(2 : ℝ) - (k : ℝ)) := by ring

lemma WB.predictionQAlpha_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) {p : Phase} (hp : p.1 ≠ 0) :
    WB p (predictionRadius row N lval p.2) (signH row N) 0
      (fun q : Phase => predictionQAlpha row N lval q.2) := by
  choose Cα hCα0 hCα using predictionQAlpha_iteratedFDeriv_le row hrow hd hN hl hlh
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
  refine WB.of_snd_smooth (g := fun W : Pos => predictionQAlpha row N lval W)
    (C := Cα) hp hh hB0 hB1 hcd ?_ hCα0
  intro k
  have hbound := hCα k p.2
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

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma norm_inner_mul_bilinear_le (K : Pos) :
    ‖(ContinuousLinearMap.smulRight (innerSL ℝ K)
      (ContinuousLinearMap.id ℝ Pos) :
        Pos →L[ℝ] Pos →L[ℝ] Pos)‖ ≤ ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) ?_
  intro u
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg K) (norm_nonneg u)) ?_
  intro v
  change ‖(innerSL ℝ K u) • v‖ ≤ ‖K‖ * ‖u‖ * ‖v‖
  rw [norm_smul, Real.norm_eq_abs]
  have hinner : |innerSL ℝ K u| ≤ ‖K‖ * ‖u‖ := by
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm K u
  calc |innerSL ℝ K u| * ‖v‖ ≤ (‖K‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hinner (norm_nonneg v)
    _ = ‖K‖ * ‖u‖ * ‖v‖ := by ring

lemma norm_iteratedFDeriv_inner_mul_le (K : Pos) (r : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ r (fun W : Pos => (innerSL ℝ W) K • W) W‖ ≤
      (if r = 0 then ‖W‖ ^ 2 else if r = 1 then 2 * ‖W‖ else if r = 2 then 2 else 0) *
        ‖K‖ := by
  let B : Pos →L[ℝ] Pos →L[ℝ] Pos :=
    ContinuousLinearMap.smulRight (innerSL ℝ K) (ContinuousLinearMap.id ℝ Pos)
  have hB : ‖B‖ ≤ ‖K‖ := norm_inner_mul_bilinear_le K
  have hfun : (fun W : Pos => (innerSL ℝ W) K • W) = fun W : Pos => B W W := by
    funext W
    change (innerSL ℝ W) K • W = (innerSL ℝ K W) • W
    congr 1
    simp [innerSL_apply_apply, real_inner_comm]
  rw [hfun]
  have hbil := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear
    (𝕜 := ℝ) B (f := (id : Pos → Pos)) (g := (id : Pos → Pos))
    contDiff_id contDiff_id W (N := (r : WithTop ℕ∞)) (n := r) le_rfl
  have hbil' : ‖iteratedFDeriv ℝ r (fun W : Pos => B W W) W‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (r + 1), ((Nat.choose r i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (r - i) (id : Pos → Pos) W‖ := by
    simpa using hbil
  have hnorm_id0 : ‖iteratedFDeriv ℝ 0 (id : Pos → Pos) W‖ = ‖W‖ := by
    simp [norm_iteratedFDeriv_zero]
  have hnorm_id1 : ‖iteratedFDeriv ℝ 1 (id : Pos → Pos) W‖ = 1 := by
    rw [norm_iteratedFDeriv_one, fderiv_id]
    simp
  have hnorm_idge2 : ∀ j : ℕ, 2 ≤ j →
      ‖iteratedFDeriv ℝ j (id : Pos → Pos) W‖ = 0 :=
    fun j hj => norm_iteratedFDeriv_id_eq_zero_of_two_le hj W
  rcases r with _ | _ | _ | r
  · have hsum : (∑ i ∈ Finset.range (0 + 1), ((Nat.choose 0 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (0 - i) (id : Pos → Pos) W‖) = ‖W‖ ^ 2 := by
      simp [Finset.sum_range_succ, hnorm_id0, sq]
    rw [ite_eq_left rfl]
    refine hbil'.trans ?_
    calc ‖B‖ * (∑ i ∈ Finset.range (0 + 1), ((Nat.choose 0 i : ℕ) : ℝ) *
          ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
          ‖iteratedFDeriv ℝ (0 - i) (id : Pos → Pos) W‖)
        = ‖B‖ * ‖W‖ ^ 2 := by rw [hsum]
      _ ≤ ‖K‖ * ‖W‖ ^ 2 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = ‖W‖ ^ 2 * ‖K‖ := by ring
  · have hsum : (∑ i ∈ Finset.range (1 + 1), ((Nat.choose 1 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (1 - i) (id : Pos → Pos) W‖) = 2 * ‖W‖ := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1]
      ring
    rw [ite_eq_right (by norm_num), ite_eq_left rfl]
    refine hbil'.trans ?_
    calc ‖B‖ * (∑ i ∈ Finset.range (1 + 1), ((Nat.choose 1 i : ℕ) : ℝ) *
          ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
          ‖iteratedFDeriv ℝ (1 - i) (id : Pos → Pos) W‖)
        = ‖B‖ * (2 * ‖W‖) := by rw [hsum]
      _ ≤ ‖K‖ * (2 * ‖W‖) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = 2 * ‖W‖ * ‖K‖ := by ring
  · have hsum : (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (2 - i) (id : Pos → Pos) W‖) = 2 := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1, hnorm_idge2 2 (by norm_num)]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    refine hbil'.trans ?_
    calc ‖B‖ * (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) *
          ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
          ‖iteratedFDeriv ℝ (2 - i) (id : Pos → Pos) W‖)
        = ‖B‖ * 2 := by rw [hsum]
      _ ≤ ‖K‖ * 2 := mul_le_mul_of_nonneg_right hB (by norm_num)
      _ = 2 * ‖K‖ := by ring
  · have hsum : (∑ i ∈ Finset.range (r + 3 + 1), ((Nat.choose (r+3) i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ ((r+3) - i) (id : Pos → Pos) W‖) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      by_cases hi2 : 2 ≤ i
      · rw [hnorm_idge2 i hi2]; ring
      · have : 2 ≤ (r + 3) - i := by omega
        rw [hnorm_idge2 ((r+3) - i) this]; ring
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    refine hbil'.trans ?_
    rw [hsum, mul_zero]
    norm_num

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


noncomputable def predictionQL (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    Pos →L[ℝ] Pos :=
  (innerSL ℝ W).smulRight (predictionQGamma row N lval W • W)

lemma predictionQL_apply (row : ScalesRow) (N : ℕ) (lval : ℝ) (W K : Pos) :
    predictionQL row N lval W K =
      predictionQGamma row N lval W • ((innerSL ℝ W) K • W) := by
  unfold predictionQL
  rw [ContinuousLinearMap.smulRight_apply]
  rw [smul_comm]

lemma contDiff_innerSL_apply (K : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => (innerSL ℝ W) K) := by
  have hfun : (fun W : Pos => (innerSL ℝ W) K) = (innerSL ℝ K : Pos →L[ℝ] ℝ) := by
    funext W
    simp [innerSL_apply_apply, real_inner_comm]
  rw [hfun]
  exact (innerSL ℝ K).contDiff


end RieszChaos
