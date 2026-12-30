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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase10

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

lemma predictionF_mul_norm_pow_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (a : ℕ) (ha : a ≤ 2) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Pos,
      ‖W‖ ^ a * ‖iteratedFDeriv ℝ m
          (fun W : Pos => predictionRadius row N lval W * predictionQGamma row N lval W) W‖ ≤
        C * (signH row N) ^ (m + 2 - a) *
          (predictionRadius row N lval W) ^
            (-((m : ℝ) + 1 - (a : ℝ))) := by
  choose CB hCB0 hCB using predictionRadius_iteratedFDeriv_le row hd hN hl hlh
  choose CΓ hCΓ0 hCΓ using predictionQGamma_iteratedFDeriv_le row hrow hd hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hhdpos : 0 < signH row N := signH_pos'' row hN
  have hcdB : ContDiff ℝ (⊤ : ℕ∞) (predictionRadius row N lval) :=
    contDiff_predictionRadius row N lval hθpos
  have hcdΓ : ContDiff ℝ (⊤ : ℕ∞) (predictionQGamma row N lval) :=
    contDiff_predictionQGamma row hrow hd hN hl hlh
  intro m
  let Csum : ℝ := ∑ i ∈ Finset.range (m + 1),
    (Nat.choose m i : ℝ) * CB i * CΓ (m - i)
  have hCsum0 : 0 ≤ Csum := by
    refine Finset.sum_nonneg ?_
    intro i hi
    exact mul_nonneg (mul_nonneg (by positivity) (hCB0 i)) (hCΓ0 _)
  refine ⟨Csum, hCsum0, ?_⟩
  intro W
  set r : ℝ := ‖W‖ with hrdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  set ρ : ℝ := predictionRho row N lval W with hρdef
  set θ : ℝ := predictionTheta row N lval with hθdef
  set s : ℝ := ‖W‖ ^ 2 with hsdef
  have hrnonneg : 0 ≤ r := norm_nonneg W
  have hs_eq : s = r ^ 2 := by rw [hsdef, hrdef]
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hρpos : 0 < ρ := predictionRho_pos row N lval W hθpos
  have hρgeθ : θ ≤ ρ := predictionTheta_le_rho hd hN hl hlh W
  have hbase1 : 0 < 1 + s := by positivity
  have hbase2 : 0 < θ ^ 2 + s := by positivity
  have hsmul := norm_iteratedFDeriv_smul_le
    (f := predictionRadius row N lval) (g := predictionQGamma row N lval)
    (hcdB.of_le (by exact_mod_cast le_top)) (hcdΓ.of_le (by exact_mod_cast le_top))
    W (n := m) le_rfl
  have hterm : ∀ i ∈ Finset.range (m + 1),
      r ^ a * ((Nat.choose m i : ℝ) *
        ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
        ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖) ≤
      ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
        ((signH row N) ^ (m + 2 - a) *
          B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := by
    intro i hi
    have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hb1 := hCB i W
    have hb2 := hCΓ (m - i) W
    have hthρpow : ρ ^ (-(i : ℝ)) ≤ θ ^ (-(i : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos hθpos hρgeθ
        (by exact neg_nonpos.mpr (Nat.cast_nonneg i))
    have hfac_eq : (1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) =
        1 / ((1 + s) * (θ ^ 2 + s) ^ (((m - i : ℕ) : ℝ) / 2 + 1)) := by
      rw [Real.rpow_neg hbase2.le]
      field_simp [hbase1.ne', hbase2.ne']
    have hmax := norm_pow_div_le_theta θ r hθpos hrnonneg a (m - i) ha
    have hbracket : r ^ a * (ρ ^ (-(i : ℝ)) *
          ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) ≤
        θ ^ (-((m : ℝ) + 2 - (a : ℝ))) := by
      calc r ^ a * (ρ ^ (-(i : ℝ)) *
            ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))
          ≤ r ^ a * (θ ^ (-(i : ℝ)) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) := by
            gcongr
        _ = θ ^ (-(i : ℝ)) *
              (r ^ a * ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) := by
            ring
        _ = θ ^ (-(i : ℝ)) *
              (r ^ a / ((1 + s) * (θ ^ 2 + s) ^ (((m - i : ℕ) : ℝ) / 2 + 1))) := by
            rw [hfac_eq]; ring
        _ ≤ θ ^ (-(i : ℝ)) * θ ^ (-(((m - i : ℕ) : ℝ) + 2 - (a : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg hθpos.le _)
        _ = θ ^ (-(i : ℝ) + (-(((m - i : ℕ) : ℝ) + 2 - (a : ℝ)))) := by
            rw [← Real.rpow_add hθpos]
        _ = θ ^ (-((m : ℝ) + 2 - (a : ℝ))) := by
            have hcast : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
              rw [Nat.cast_sub hile]
            rw [hcast]; congr 1; ring
    have hθbound : θ ^ (-((m : ℝ) + 2 - (a : ℝ))) ≤
        (signH row N) ^ (m + 2 - a) *
          B ^ (-((m : ℝ) - (a : ℝ) + 2)) := by
      let n : ℕ := m + 2 - a
      have hncast : (n : ℝ) = (m : ℝ) + 2 - (a : ℝ) := by
        rw [show n = m + 2 - a from rfl]
        have hna : a ≤ m + 2 := by omega
        rw [Nat.cast_sub hna]
        push_cast
        ring
      have hexp_neg : -((m : ℝ) + 2 - (a : ℝ)) = -((n : ℝ)) := by rw [hncast]
      rw [hexp_neg]
      have hinvθ := predictionTheta_inv_le row hd hN hl hlh W
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hθpos.le) hinvθ n
      have hpowθ : (θ⁻¹) ^ n = θ ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hθpos.le, Real.rpow_natCast, inv_pow]
      have hpowB : (signH row N * B⁻¹) ^ n =
          (signH row N) ^ n * (B ^ n)⁻¹ := by rw [mul_pow, inv_pow]
      have hBpow : (B ^ n)⁻¹ = B ^ (-((m : ℝ) - (a : ℝ) + 2)) := by
        have h1 : ((m : ℝ) - (a : ℝ) + 2) = (n : ℝ) := by
          rw [hncast]; ring
        rw [h1, Real.rpow_neg hBpos.le, Real.rpow_natCast]
      rw [hpowθ, hpowB, hBpow] at hpow
      simpa [n] using hpow
    have hstep : B * (r ^ a * (ρ ^ (-(i : ℝ)) *
          ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) ≤
        (signH row N) ^ (m + 2 - a) * B ^ (-((m : ℝ) + 1 - (a : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left (hbracket.trans hθbound) hBpos.le
      have hBcomb : B * B ^ (-((m : ℝ) - (a : ℝ) + 2)) =
          B ^ (-((m : ℝ) + 1 - (a : ℝ))) := by
        calc B * B ^ (-((m : ℝ) - (a : ℝ) + 2))
            = B ^ (1 : ℝ) * B ^ (-((m : ℝ) - (a : ℝ) + 2)) := by rw [Real.rpow_one]
          _ = B ^ ((1 : ℝ) + -((m : ℝ) - (a : ℝ) + 2)) := by rw [Real.rpow_add hBpos]
          _ = B ^ (-((m : ℝ) + 1 - (a : ℝ))) := by congr 1; ring
      calc B * (r ^ a * (ρ ^ (-(i : ℝ)) *
            ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))))
          ≤ B * ((signH row N) ^ (m + 2 - a) *
              B ^ (-((m : ℝ) - (a : ℝ) + 2))) := hmul
        _ = (signH row N) ^ (m + 2 - a) *
              (B * B ^ (-((m : ℝ) - (a : ℝ) + 2))) := by ring
        _ = (signH row N) ^ (m + 2 - a) *
              B ^ (-((m : ℝ) + 1 - (a : ℝ))) := by rw [hBcomb]
    have hfac_nonneg :
        0 ≤ (1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hbase2.le _)
    have hRHS1_nonneg : 0 ≤ CB i * B * ρ ^ (-(i : ℝ)) :=
      mul_nonneg (mul_nonneg (hCB0 i) hBpos.le) (Real.rpow_nonneg hρpos.le _)
    have hraw := mul_le_mul hb1 hb2 (norm_nonneg _) hRHS1_nonneg
    have hprod_bound :
        r ^ a * (‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖) ≤
        CB i * CΓ (m - i) *
          ((signH row N) ^ (m + 2 - a) *
            B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := by
      have hcombine : (CB i * B * ρ ^ (-(i : ℝ))) *
            (CΓ (m - i) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))) =
          CB i * CΓ (m - i) *
            (B * (ρ ^ (-(i : ℝ)) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) := by ring
      have hrawa := mul_le_mul_of_nonneg_left hraw (pow_nonneg hrnonneg a)
      have hcombine : r ^ a * ((CB i * B * ρ ^ (-(i : ℝ))) *
            (CΓ (m - i) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) =
          CB i * CΓ (m - i) *
            (B * (r ^ a * (ρ ^ (-(i : ℝ)) *
              ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))))) := by ring
      calc r ^ a * (‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖)
          ≤ r ^ a * ((CB i * B * ρ ^ (-(i : ℝ))) *
              (CΓ (m - i) *
                ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1))))) := hrawa
        _ = CB i * CΓ (m - i) *
              (B * (r ^ a * (ρ ^ (-(i : ℝ)) *
                ((1 + s)⁻¹ * (θ ^ 2 + s) ^ (-(((m - i : ℕ) : ℝ) / 2 + 1)))))) := hcombine
        _ ≤ CB i * CΓ (m - i) *
              ((signH row N) ^ (m + 2 - a) *
                B ^ (-((m : ℝ) + 1 - (a : ℝ)))) :=
            mul_le_mul_of_nonneg_left hstep (mul_nonneg (hCB0 i) (hCΓ0 _))
    calc r ^ a * ((Nat.choose m i : ℝ) *
          ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖)
        = (Nat.choose m i : ℝ) * (r ^ a *
            (‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
              ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖)) := by ring
      _ ≤ (Nat.choose m i : ℝ) *
            (CB i * CΓ (m - i) *
              ((signH row N) ^ (m + 2 - a) *
                B ^ (-((m : ℝ) + 1 - (a : ℝ))))) :=
            mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
            ((signH row N) ^ (m + 2 - a) *
              B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := by ring
  have hsum_le : ∑ i ∈ Finset.range (m + 1),
        r ^ a * ((Nat.choose m i : ℝ) *
          ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
          ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖) ≤
      Csum * ((signH row N) ^ (m + 2 - a) *
        B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := by
    calc ∑ i ∈ Finset.range (m + 1),
          r ^ a * ((Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖)
        ≤ ∑ i ∈ Finset.range (m + 1),
            ((Nat.choose m i : ℝ) * CB i * CΓ (m - i)) *
              ((signH row N) ^ (m + 2 - a) *
                B ^ (-((m : ℝ) + 1 - (a : ℝ)))) :=
            Finset.sum_le_sum hterm
      _ = Csum * ((signH row N) ^ (m + 2 - a) *
            B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := by
            rw [← Finset.sum_mul]
  have hsmul_r := mul_le_mul_of_nonneg_left hsmul (pow_nonneg hrnonneg a)
  calc r ^ a * ‖iteratedFDeriv ℝ m
        (fun W : Pos => predictionRadius row N lval W * predictionQGamma row N lval W) W‖
      = r ^ a * ‖iteratedFDeriv ℝ m
          (fun y : Pos => predictionRadius row N lval y • predictionQGamma row N lval y) W‖ := by
          rfl
    _ ≤ r ^ a * ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖ := hsmul_r
    _ = ∑ i ∈ Finset.range (m + 1),
          r ^ a * ((Nat.choose m i : ℝ) *
            ‖iteratedFDeriv ℝ i (predictionRadius row N lval) W‖ *
            ‖iteratedFDeriv ℝ (m - i) (predictionQGamma row N lval) W‖) := by
          rw [Finset.mul_sum]
    _ ≤ Csum * ((signH row N) ^ (m + 2 - a) *
          B ^ (-((m : ℝ) + 1 - (a : ℝ)))) := hsum_le
    _ = Csum * (signH row N) ^ (m + 2 - a) *
          (predictionRadius row N lval W) ^ (-((m : ℝ) + 1 - (a : ℝ))) := by ring

lemma crossPos_smul_left (c : ℝ) (u v : Pos) :
    crossPos (c • u) v = c • crossPos u v := by
  ext i
  fin_cases i <;> simp [crossPos_apply] <;> ring

lemma crossPos_triple (W v : Pos) :
    crossPos W (crossPos v W) = ‖W‖ ^ 2 • v - ⟪v, W⟫_ℝ • W := by
  ext i
  fin_cases i <;>
    simp [crossPos_apply, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] <;>
    ring

lemma predictionGradRadius_eq_F_smul {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    predictionGradRadius row N lval W =
      (-(predictionP row) * (1 - predictionTheta row N lval ^ 2) *
        (predictionRadius row N lval W * predictionQGamma row N lval W)) • W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hDpos : 0 < (1 + ‖W‖ ^ 2) *
      (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) := by positivity
  have hscalar : 2 * predScalarDeriv row N lval (‖W‖ ^ 2) =
      -(predictionP row) * (1 - predictionTheta row N lval ^ 2) *
        (predictionRadius row N lval W * predictionQGamma row N lval W) := by
    unfold predScalarDeriv predictionQGamma
    rw [← predictionRadius_eq_predScalar row hN hl W]
    field_simp [hDpos.ne']
  unfold predictionGradRadius
  rw [hscalar]

noncomputable def predictionCurlOp (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    Pos →L[ℝ] Pos :=
  (crossPosLeftL (predictionGradRadius row N lval W)).comp (crossPosRightL W)

lemma predictionCurlOp_apply (row : ScalesRow) (N : ℕ) (lval : ℝ) (W v : Pos) :
    predictionCurlOp row N lval W v =
      crossPos (predictionGradRadius row N lval W) (crossPos v W) := rfl

lemma predictionCurlOp_eq_smul {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    predictionCurlOp row N lval W =
      (-(predictionP row) * (1 - predictionTheta row N lval ^ 2)) •
        ((predictionRadius row N lval W * predictionQGamma row N lval W) •
          ((‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos -
            (innerSL ℝ W).smulRight W)) := by
  set c : ℝ := -(predictionP row) * (1 - predictionTheta row N lval ^ 2) with hcdef
  set F : ℝ := predictionRadius row N lval W * predictionQGamma row N lval W with hFdef
  ext v
  have hL : predictionCurlOp row N lval W v =
      (c * F) • (‖W‖ ^ 2 • v - ⟪W, v⟫_ℝ • W) := by
    calc predictionCurlOp row N lval W v
        = crossPos (predictionGradRadius row N lval W) (crossPos v W) :=
          predictionCurlOp_apply row N lval W v
      _ = crossPos ((c * F) • W) (crossPos v W) := by
          rw [predictionGradRadius_eq_F_smul hN hl W]
      _ = (c * F) • crossPos W (crossPos v W) := by rw [crossPos_smul_left]
      _ = (c * F) • (‖W‖ ^ 2 • v - ⟪v, W⟫_ℝ • W) := by rw [crossPos_triple]
      _ = (c * F) • (‖W‖ ^ 2 • v - ⟪W, v⟫_ℝ • W) := by rw [real_inner_comm]
  have hR : (c • (F • ((‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos -
        (innerSL ℝ W).smulRight W))) v =
      (c * F) • (‖W‖ ^ 2 • v - ⟪W, v⟫_ℝ • W) := by
    simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_sub, smul_smul, mul_assoc]
  rw [hL, hR]

lemma norm_iteratedFDeriv_bilinear_id_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : Pos →L[ℝ] Pos →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    (k : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ k (fun y : Pos => B y y) W‖ ≤
      (if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0) := by
  have hbil := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
    (𝕜 := ℝ) B (f := (id : Pos → Pos)) (g := (id : Pos → Pos))
    contDiff_id contDiff_id W (N := (k : WithTop ℕ∞)) (n := k) le_rfl hB
  have hnorm_id0 : ∀ x : Pos, ‖iteratedFDeriv ℝ 0 (id : Pos → Pos) x‖ = ‖x‖ := by
    intro x; simp [norm_iteratedFDeriv_zero]
  have hnorm_id1 : ∀ x : Pos, ‖iteratedFDeriv ℝ 1 (id : Pos → Pos) x‖ = 1 := by
    intro x
    rw [norm_iteratedFDeriv_one, fderiv_id]
    simp
  have hnorm_idge2 : ∀ j : ℕ, 2 ≤ j → ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (id : Pos → Pos) x‖ = 0 :=
    fun j hj x => norm_iteratedFDeriv_id_eq_zero_of_two_le hj x
  rcases k with _ | _ | _ | k
  · simpa [pow_two] using hbil
  · have hsum : (∑ i ∈ Finset.range (1 + 1), ((Nat.choose 1 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (1 - i) (id : Pos → Pos) W‖) = 2 * ‖W‖ := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1]
      ring
    rw [ite_eq_right (by norm_num), ite_eq_left rfl]
    simpa [hsum] using hbil
  · have hsum : (∑ i ∈ Finset.range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ (2 - i) (id : Pos → Pos) W‖) = 2 := by
      simp [Finset.sum_range_succ, hnorm_id0, hnorm_id1, hnorm_idge2 2 (by norm_num) W]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    simpa [hsum] using hbil
  · have hsum : (∑ i ∈ Finset.range ((k + 3) + 1), ((Nat.choose (k + 3) i : ℕ) : ℝ) *
        ‖iteratedFDeriv ℝ i (id : Pos → Pos) W‖ *
        ‖iteratedFDeriv ℝ ((k + 3) - i) (id : Pos → Pos) W‖) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      by_cases hi2 : 2 ≤ i
      · rw [hnorm_idge2 i hi2 W]; ring
      · have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · have : 2 ≤ (k + 3) - 0 := by omega
          rw [hnorm_idge2 (k + 3 - 0) this W]; ring
        · have : 2 ≤ (k + 3) - 1 := by omega
          rw [hnorm_idge2 (k + 3 - 1) this W]; ring
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    simpa [hsum] using hbil


end RieszChaos
