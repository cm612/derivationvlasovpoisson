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

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase11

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

lemma norm_iteratedFDeriv_clm_le_of_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Pos → (Pos →L[ℝ] F)} {W : Pos} {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ContDiffAt ℝ (k : WithTop ℕ∞) f W)
    (happly : ∀ c : Pos,
      ‖iteratedFDeriv ℝ k (fun W' : Pos => f W' c) W‖ ≤ C * ‖c‖) :
    ‖iteratedFDeriv ℝ k f W‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound (f := iteratedFDeriv ℝ k f W) hC ?_
  intro m
  refine ContinuousLinearMap.opNorm_le_bound (iteratedFDeriv ℝ k f W m)
    (mul_nonneg hC (Finset.prod_nonneg (fun i _ => norm_nonneg (m i)))) ?_
  intro c
  let ev : (Pos →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F c
  have hcomp := ev.iteratedFDeriv_comp_left hf le_rfl
  have hleft : (fun W' : Pos => (ev ∘ f) W') = fun W' : Pos => f W' c := by
    funext W'; rfl
  have hcomp' : iteratedFDeriv ℝ k (fun W' : Pos => f W' c) W =
      ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k f W) := by
    simpa [hleft] using hcomp
  have hEq : (iteratedFDeriv ℝ k f W m) c =
      (iteratedFDeriv ℝ k (fun W' : Pos => f W' c) W) m := by
    rw [hcomp']
    rfl
  calc ‖(iteratedFDeriv ℝ k f W m) c‖
      = ‖(iteratedFDeriv ℝ k (fun W' : Pos => f W' c) W) m‖ := by rw [hEq]
    _ ≤ ‖iteratedFDeriv ℝ k (fun W' : Pos => f W' c) W‖ *
          ∏ i : Fin k, ‖m i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (C * ‖c‖) * ∏ i : Fin k, ‖m i‖ := by
        have hp : 0 ≤ ∏ i : Fin k, ‖m i‖ :=
          Finset.prod_nonneg (fun i _ => norm_nonneg (m i))
        exact mul_le_mul_of_nonneg_right (happly c) hp
    _ = (C * ∏ i : Fin k, ‖m i‖) * ‖c‖ := by ring

lemma norm_iteratedFDeriv_inner_smul_sq_le (K : Pos) (r : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ r (fun W : Pos => (innerSL ℝ W) K • W) W‖ ≤
      (if r = 0 then ‖W‖ ^ 2 else if r = 1 then 2 * ‖W‖ else if r = 2 then 2 else 0) *
        ‖K‖ := norm_iteratedFDeriv_inner_mul_le K r W

lemma norm_iteratedFDeriv_tensor_sq_le (k : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ k (fun W : Pos => (innerSL ℝ W).smulRight W) W‖ ≤
      (if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0) := by
  let C : ℝ :=
    if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0
  have hC : 0 ≤ C := by
    dsimp [C]
    split_ifs <;> positivity
  have hinner_cd : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ)) := by
    rw [contDiff_clm_apply_iff]
    intro c
    have hfun : (fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ) c) =
        fun W : Pos => (innerSL ℝ c) W := by
      funext W
      simp [innerSL_apply_apply, real_inner_comm]
    rw [hfun]
    exact (innerSL ℝ c).contDiff
  have hcd : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => (innerSL ℝ W).smulRight W) := by
    simpa [Function.comp_def] using hinner_cd.smulRight (f := fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ))
      (g := fun W : Pos => W) contDiff_id
  refine norm_iteratedFDeriv_clm_le_of_apply hC
    (hcd.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt ?_
  intro c
  have hcongr : (fun W' : Pos =>
      ((fun W : Pos => (innerSL ℝ W).smulRight W) W') c) =
      fun W' : Pos => (innerSL ℝ W') c • W' := by
    funext W'
    rw [ContinuousLinearMap.smulRight_apply]
  rw [hcongr]
  exact norm_iteratedFDeriv_inner_smul_sq_le c k W

noncomputable def predictionCurlPoly (W : Pos) : Pos →L[ℝ] Pos :=
  (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos - (innerSL ℝ W).smulRight W

lemma norm_iteratedFDeriv_curlPoly_le (k : ℕ) (W : Pos) :
    ‖iteratedFDeriv ℝ k predictionCurlPoly W‖ ≤
      (if k = 0 then 2 * ‖W‖ ^ 2 else if k = 1 then 4 * ‖W‖ else if k = 2 then 4 else 0) := by
  have hq1cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun W : Pos => ‖W‖ ^ 2) :=
      contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))
    exact h1.smul contDiff_const
  have hq2cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun W : Pos => (innerSL ℝ W).smulRight W) := by
    have hinner_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ)) := by
      rw [contDiff_clm_apply_iff]
      intro c
      have hfun : (fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ) c) =
          fun W : Pos => (innerSL ℝ c) W := by
        funext W
        simp [innerSL_apply_apply, real_inner_comm]
      rw [hfun]
      exact (innerSL ℝ c).contDiff
    simpa [Function.comp_def] using hinner_cd.smulRight
      (f := fun W : Pos => (innerSL ℝ W : Pos →L[ℝ] ℝ)) (g := fun W : Pos => W) contDiff_id
  have hsub : ∀ k : ℕ,
      iteratedFDeriv ℝ k predictionCurlPoly W =
        iteratedFDeriv ℝ k (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) W -
        iteratedFDeriv ℝ k (fun W : Pos => (innerSL ℝ W).smulRight W) W := by
    intro k
    have hd1 : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) W :=
      (hq1cd.of_le (by exact_mod_cast le_top)).contDiffAt
    have hd2 : ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun W : Pos => (innerSL ℝ W).smulRight W) W :=
      (hq2cd.of_le (by exact_mod_cast le_top)).contDiffAt
    exact iteratedFDeriv_sub_apply hd1 hd2
  -- bound for scalar multiple constant map
  have hq1bound : ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) W‖ ≤
        (if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0) := by
    intro k
    have hcd : ContDiffAt ℝ (k : WithTop ℕ∞) (fun W : Pos => ‖W‖ ^ 2) W :=
      (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).of_le (by exact_mod_cast le_top) |>.contDiffAt
    rw [iteratedFDeriv_smul_const_apply (v := (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)) hcd]
    set T : ℝ →L[ℝ] (Pos →L[ℝ] Pos) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)
    have hTnorm : ‖T‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one ?_
      intro a
      change ‖a • (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)‖ ≤ 1 * ‖a‖
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, one_mul]
    have hcomp := T.norm_compContinuousMultilinearMap_le
      (iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W)
    calc ‖T.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W)‖
        ≤ ‖T‖ * ‖iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W‖ := hcomp
      _ ≤ 1 * ‖iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W‖ :=
          mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ k (fun W : Pos => ‖W‖ ^ 2) W‖ := one_mul _
      _ ≤ (if k = 0 then ‖W‖ ^ 2 else if k = 1 then 2 * ‖W‖ else if k = 2 then 2 else 0) :=
          norm_iteratedFDeriv_norm_sq_le k W
  rw [hsub k]
  have htri := norm_sub_le
    (iteratedFDeriv ℝ k (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) W)
    (iteratedFDeriv ℝ k (fun W : Pos => (innerSL ℝ W).smulRight W) W)
  have h1 := hq1bound k
  have h2 := norm_iteratedFDeriv_tensor_sq_le k W
  refine htri.trans ?_
  by_cases hk0 : k = 0
  · subst k
    simp only [↓reduceIte] at h1 h2 ⊢
    linarith
  · by_cases hk1 : k = 1
    · subst k
      norm_num at h1 h2 ⊢
      linarith
    · by_cases hk2 : k = 2
      · subst k
        norm_num at h1 h2 ⊢
        linarith
      · have h1' : ‖iteratedFDeriv ℝ k (fun W : Pos => (‖W‖ ^ 2) • ContinuousLinearMap.id ℝ Pos) W‖ ≤ 0 := by
          simpa [hk0, hk1, hk2] using h1
        have h2' : ‖iteratedFDeriv ℝ k (fun W : Pos => (innerSL ℝ W).smulRight W) W‖ ≤ 0 := by
          simpa [hk0, hk1, hk2] using h2
        have htarget : (if k = 0 then 2 * ‖W‖ ^ 2 else if k = 1 then 4 * ‖W‖ else if k = 2 then 4 else 0) = 0 := by
          simp [hk0, hk1, hk2]
        rw [htarget]
        linarith


end RieszChaos
