module

public import RieszChaos.ProofsB.CutBIII.PB.DerivAux

/-!
# One-step derivative helpers for the recursive paths
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_norm_integralUpdate_zero_le {d : ℝ → Pos} {r H B : ℝ}
    (hr0 : 0 ≤ r) (hrH : r ≤ H) (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (hB0 : 0 ≤ B)
    (hbd : ∀ q ∈ Set.Icc (0 : ℝ) r, ‖d q‖ ≤ B) :
    ‖integralUpdate d (0 : Phase) r‖ ≤ B * H := by
  have hvel : ‖velocity (integralUpdate d (0 : Phase) r)‖ ≤ B * H := by
    have hvel_eq : velocity (integralUpdate d (0 : Phase) r) =
        ∫ q in (0 : ℝ)..r, d q := by
      simp [integralUpdate, velocity]
    rw [hvel_eq]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := r) (C := B) (f := d) ?_
    · rw [sub_zero, abs_of_nonneg hr0] at h
      calc ‖∫ q in (0 : ℝ)..r, d q‖ ≤ B * r := h
        _ ≤ B * H := mul_le_mul_of_nonneg_left hrH hB0
    · intro q hq
      rw [Set.uIoc_of_le hr0] at hq
      exact hbd q ⟨hq.1.le, hq.2⟩
  have hpos : ‖position (integralUpdate d (0 : Phase) r)‖ ≤ B * H := by
    have hpos_eq : position (integralUpdate d (0 : Phase) r) =
        ∫ q in (0 : ℝ)..r, (∫ p in (0 : ℝ)..q, d p) := by
      simp [integralUpdate, position, velocity]
    rw [hpos_eq]
    have hinner : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖∫ p in (0 : ℝ)..q, d p‖ ≤ B * H := by
      intro q hq
      have hq0 : 0 ≤ q := hq.1
      have hqH : q ≤ H := le_trans hq.2 hrH
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := q) (C := B) (f := d) ?_
      · rw [sub_zero, abs_of_nonneg hq0] at h
        calc ‖∫ p in (0 : ℝ)..q, d p‖ ≤ B * q := h
          _ ≤ B * H := mul_le_mul_of_nonneg_left hqH hB0
      · intro p hp
        rw [Set.uIoc_of_le hq0] at hp
        exact hbd p ⟨hp.1.le, le_trans hp.2 hq.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := r) (C := B * H)
      (f := fun q => ∫ p in (0 : ℝ)..q, d p) ?_
    · rw [sub_zero, abs_of_nonneg hr0] at h
      have hBH0 : 0 ≤ B * H := mul_nonneg hB0 hH0
      have hr1 : r ≤ 1 := le_trans hrH hH1
      calc ‖∫ q in (0 : ℝ)..r, (∫ p in (0 : ℝ)..q, d p)‖ ≤ (B * H) * r := h
        _ ≤ (B * H) * 1 := mul_le_mul_of_nonneg_left hr1 hBH0
        _ = B * H := by ring
    · intro q hq
      rw [Set.uIoc_of_le hr0] at hq
      exact hinner q ⟨hq.1.le, hq.2⟩
  have hpair : integralUpdate d (0 : Phase) r =
      (position (integralUpdate d (0 : Phase) r),
        velocity (integralUpdate d (0 : Phase) r)) := rfl
  rw [hpair, Prod.norm_def]
  exact max_le hpos hvel

/-- Differentiability and derivative bound of the phase-space kernel of
`predictionQ` for a prediction radius. -/
lemma m1_predictionQ_phase_data
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hlval : lval = signB row N ∨ lval = signBPrime row N) :
    let Lq : ℝ := qLipConst α row χ hχ N
    0 ≤ Lq ∧ Differentiable ℝ
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) ∧
      ∀ p : Phase,
        ‖fderiv ℝ (fun p : Phase => predictionQ α χ row N lval p.1 p.2) p‖ ≤ Lq := by
  intro Lq
  obtain ⟨hLq0, hlip⟩ := predictionQ_lipschitz_lval_const hα hχ hrow hN
  have hdiff : Differentiable ℝ
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) :=
    (RieszChaos.contDiff_predictionQ_fun hχ row N lval).differentiable (by simp)
  have hQlip : LipschitzWith (Real.toNNReal Lq)
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) := by
    refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
    rw [Real.coe_toNNReal _ hLq0, dist_eq_norm, dist_eq_norm]
    exact hlip lval hlval p q
  refine ⟨hLq0, hdiff, fun p => ?_⟩
  have hfd := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := p) hQlip
  rwa [Real.coe_toNNReal _ hLq0] at hfd

/-- Chain rule and bound for `predictionQ` composed with a difference of two
parameter-dependent paths. -/
lemma m1_predictionQ_comp_hasDerivWithinAt
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {P Q : ℝ → Phase} {dP dQ : Phase} {S : Set ℝ} {σ : ℝ}
    (hP : HasDerivWithinAt P dP S σ) (hQ : HasDerivWithinAt Q dQ S σ)
    (hLq0 : 0 ≤ qLipConst α row χ hχ N)
    (hfd : ∀ p : Phase,
      ‖fderiv ℝ (fun p : Phase => predictionQ α χ row N lval p.1 p.2) p‖ ≤
        qLipConst α row χ hχ N)
    (hdiff : Differentiable ℝ
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2)) :
    ∃ D : Pos,
      HasDerivWithinAt (fun τ : ℝ =>
        predictionQ α χ row N lval
          (position (P τ - Q τ)) (velocity (P τ - Q τ))) D S σ ∧
      ‖D‖ ≤ qLipConst α row χ hχ N * (‖dP‖ + ‖dQ‖) := by
  let Lq : ℝ := qLipConst α row χ hχ N
  let Qf : Phase → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hA : HasDerivWithinAt (fun τ : ℝ => P τ - Q τ) (dP - dQ) S σ :=
    hP.sub hQ
  have hF : HasFDerivAt Qf (fderiv ℝ Qf (P σ - Q σ)) (P σ - Q σ) :=
    (hdiff (P σ - Q σ)).hasFDerivAt
  have hcomp := hF.comp_hasDerivWithinAt σ hA
  have hfun : (Qf ∘ fun τ : ℝ => P τ - Q τ) =
      fun τ : ℝ => predictionQ α χ row N lval
        (position (P τ - Q τ)) (velocity (P τ - Q τ)) := rfl
  refine ⟨fderiv ℝ Qf (P σ - Q σ) (dP - dQ), ?_, ?_⟩
  · rwa [hfun] at hcomp
  · have h1 : ‖fderiv ℝ Qf (P σ - Q σ) (dP - dQ)‖ ≤
        ‖fderiv ℝ Qf (P σ - Q σ)‖ * ‖dP - dQ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖dP - dQ‖ ≤ ‖dP‖ + ‖dQ‖ := norm_sub_le _ _
    calc ‖fderiv ℝ Qf (P σ - Q σ) (dP - dQ)‖
        ≤ Lq * ‖dP - dQ‖ := by
          refine h1.trans ?_
          exact mul_le_mul_of_nonneg_right (hfd (P σ - Q σ)) (norm_nonneg _)
      _ ≤ Lq * (‖dP‖ + ‖dQ‖) := mul_le_mul_of_nonneg_left h2 hLq0


/-- Explicit-derivative form of `m1_predictionQ_comp_hasDerivWithinAt`. -/
lemma m1_predictionQ_comp_deriv_explicit
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {P Q : ℝ → Phase} {dP dQ : Phase} {S : Set ℝ} {σ : ℝ}
    (hP : HasDerivWithinAt P dP S σ) (hQ : HasDerivWithinAt Q dQ S σ)
    (hLq0 : 0 ≤ qLipConst α row χ hχ N)
    (hfd : ∀ p : Phase,
      ‖fderiv ℝ (fun p : Phase => predictionQ α χ row N lval p.1 p.2) p‖ ≤
        qLipConst α row χ hχ N)
    (hdiff : Differentiable ℝ
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2)) :
    HasDerivWithinAt (fun τ : ℝ =>
        predictionQ α χ row N lval
          (position (P τ - Q τ)) (velocity (P τ - Q τ)))
      (fderiv ℝ (fun p : Phase => predictionQ α χ row N lval p.1 p.2) (P σ - Q σ)
        (dP - dQ)) S σ ∧
      ‖fderiv ℝ (fun p : Phase => predictionQ α χ row N lval p.1 p.2) (P σ - Q σ)
        (dP - dQ)‖ ≤ qLipConst α row χ hχ N * (‖dP‖ + ‖dQ‖) := by
  let Lq : ℝ := qLipConst α row χ hχ N
  let Qf : Phase → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hA : HasDerivWithinAt (fun τ : ℝ => P τ - Q τ) (dP - dQ) S σ :=
    hP.sub hQ
  have hF : HasFDerivAt Qf (fderiv ℝ Qf (P σ - Q σ)) (P σ - Q σ) :=
    (hdiff (P σ - Q σ)).hasFDerivAt
  have hcomp := hF.comp_hasDerivWithinAt σ hA
  have hfun : (Qf ∘ fun τ : ℝ => P τ - Q τ) =
      fun τ : ℝ => predictionQ α χ row N lval
        (position (P τ - Q τ)) (velocity (P τ - Q τ)) := rfl
  rw [hfun] at hcomp
  refine ⟨hcomp, ?_⟩
  have h1 : ‖fderiv ℝ Qf (P σ - Q σ) (dP - dQ)‖ ≤
      ‖fderiv ℝ Qf (P σ - Q σ)‖ * ‖dP - dQ‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖dP - dQ‖ ≤ ‖dP‖ + ‖dQ‖ := norm_sub_le _ _
  calc ‖fderiv ℝ Qf (P σ - Q σ) (dP - dQ)‖
      ≤ Lq * ‖dP - dQ‖ := by
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_right (hfd (P σ - Q σ)) (norm_nonneg _)
    _ ≤ Lq * (‖dP‖ + ‖dQ‖) := mul_le_mul_of_nonneg_left h2 hLq0

end RieszChaos.ProofsB.CutBIII.PB
