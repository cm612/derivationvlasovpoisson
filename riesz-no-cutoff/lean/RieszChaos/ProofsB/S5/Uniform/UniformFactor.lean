module

public import RieszChaos.ProofsB.S5.Assembly.S5FiberAssembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos

set_option maxHeartbeats 400000 in
/-- Pointwise factorized bound for the derivative of one scaled summand update.

For a path derivative bound `D` at the base point `z` on `[0,h]`, the derivative
of the scaled summand update at time `u ∈ [0,h]` is bounded by
`(u/h) · N⁻¹ · C₁ · D · h² · Mbar`, where `Mbar` is the global majorant of
`predictionM`.  The key point is the explicit factor `u/h`: the velocity part
integrates over `[0,u]` and the position part over a triangle of area `u²/2`. -/
lemma norm_fderivScaledSummandUpdate_le_factor
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    {D : ℝ} {z : Phase} (hD0 : 0 ≤ D)
    (hN : 1 ≤ N) (hd : (row.d : ℝ) < 1)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (hD : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ q) z‖ ≤ D)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := signBPrime row N) (h := signH row N)
      (γ := γ) (B := B) (w₂ := w₂) u z‖ ≤
      (u / signH row N) * ((N : ℝ)⁻¹ * (hQ.C 1 * D * (signH row N) ^ 2 *
        (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))))) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  let Mbar : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar := by
    dsimp [Mbar]
    have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hl.le _
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hC0 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hderivQ : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * Mbar := by
    intro p
    have hQder := hQ.deriv 1 le_rfl le_rfl p
    rw [norm_iteratedFDeriv_one] at hQder
    have hpow : (b / lval) ^ (1 - 1 : ℕ) = 1 := by rw [pow_zero]
    rw [hpow, mul_one] at hQder
    have hM := predictionMScaled_le_Mbar row hd hN hl hlh b h p
    calc ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * predictionMScaled row N lval b h p := hQder
      _ ≤ hQ.C 1 * h * Mbar := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 hh.le)
        simpa [Mbar] using hM
  let G : ℝ → (Phase →L[ℝ] Pos) := fun q =>
    (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
      (fderiv ℝ (scaledPath b h γ q) z)
  have hGbound : ∀ q ∈ Set.Icc (0 : ℝ) h, ‖G q‖ ≤ hQ.C 1 * h * Mbar * D := by
    intro q hq
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂)))
      (fderiv ℝ (scaledPath b h γ q) z)
    have hQ1 := hderivQ (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))
    have hDq := hD q hq
    calc ‖G q‖
        ≤ ‖fderiv ℝ Q (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))‖ *
            ‖fderiv ℝ (scaledPath b h γ q) z‖ := hcomp
      _ ≤ (hQ.C 1 * h * Mbar) * D := by
          exact mul_le_mul hQ1 hDq (norm_nonneg _) (mul_nonneg (mul_nonneg hC0 hh.le) hMbar0)
      _ = hQ.C 1 * h * Mbar * D := by ring
  let Bnd : ℝ := (N : ℝ)⁻¹ * (hQ.C 1 * h * Mbar * D)
  have hBnd0 : 0 ≤ Bnd := by
    dsimp [Bnd]
    have : 0 ≤ hQ.C 1 * h * Mbar * D :=
      mul_nonneg (mul_nonneg (mul_nonneg hC0 hh.le) hMbar0) hD0
    positivity
  have hvelB : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ ≤ Bnd * r := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hru : r ≤ u := hr.2
    have hint : ‖∫ q in (0 : ℝ)..r, G q‖ ≤ (hQ.C 1 * h * Mbar * D) * r := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun q : ℝ => G q) (a := (0 : ℝ)) (b := r)
        (C := hQ.C 1 * h * Mbar * D) ?_
      · simpa [sub_zero, abs_of_nonneg hr0] using h
      · intro q hq
        rw [Set.uIoc_of_le hr0] at hq
        have hqIcc : q ∈ Set.Icc (0 : ℝ) h :=
          ⟨le_of_lt hq.1, le_trans hq.2 (le_trans hru hu.2)⟩
        exact hGbound q hqIcc
    have hsm : ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ =
        (N : ℝ)⁻¹ * ‖∫ q in (0 : ℝ)..r, G q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    rw [hsm]
    calc (N : ℝ)⁻¹ * ‖∫ q in (0 : ℝ)..r, G q‖
        ≤ (N : ℝ)⁻¹ * ((hQ.C 1 * h * Mbar * D) * r) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hNpos.le)
      _ = Bnd * r := by dsimp [Bnd]; ring
  have hvel : ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q‖ ≤
      (u / h) * ((N : ℝ)⁻¹ * (hQ.C 1 * D * h ^ 2 * Mbar)) := by
    have h0 := hvelB u ⟨hu.1, le_rfl⟩
    have heq : Bnd * u =
        (u / h) * ((N : ℝ)⁻¹ * (hQ.C 1 * D * h ^ 2 * Mbar)) := by
      dsimp [Bnd]
      field_simp [hh.ne']
    exact h0.trans_eq heq
  have hposBound : ‖(h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
        (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ ≤
      (N : ℝ)⁻¹ * (hQ.C 1 * D * Mbar) * u ^ 2 := by
    have hint : ‖∫ r in (0 : ℝ)..u,
          (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ ≤ (Bnd * u) * u := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r : ℝ => (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q)
        (a := (0 : ℝ)) (b := u) (C := Bnd * u) ?_
      · simpa [sub_zero, abs_of_nonneg hu.1] using h
      · intro r hr
        rw [Set.uIoc_of_le hu.1] at hr
        have hrIcc : r ∈ Set.Icc (0 : ℝ) u := ⟨le_of_lt hr.1, hr.2⟩
        have hrb := hvelB r hrIcc
        exact hrb.trans (mul_le_mul_of_nonneg_left hr.2 hBnd0)
    have hsm : ‖(h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
          (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ =
        h⁻¹ * ‖∫ r in (0 : ℝ)..u,
          (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    rw [hsm]
    calc h⁻¹ * ‖∫ r in (0 : ℝ)..u,
            (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖
        ≤ h⁻¹ * ((Bnd * u) * u) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)
      _ = (N : ℝ)⁻¹ * (hQ.C 1 * D * Mbar) * u ^ 2 := by
          dsimp [Bnd]
          field_simp [hh.ne']
  have hpos : ‖(h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
        (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q‖ ≤
      (u / h) * ((N : ℝ)⁻¹ * (hQ.C 1 * D * h ^ 2 * Mbar)) := by
    refine hposBound.trans ?_
    have hle : u ^ 2 ≤ u * h := by nlinarith [hu.1, hu.2]
    have hcoef : 0 ≤ (N : ℝ)⁻¹ * (hQ.C 1 * D * Mbar) := by
      have : 0 ≤ hQ.C 1 * D * Mbar := mul_nonneg (mul_nonneg hC0 hD0) hMbar0
      positivity
    calc (N : ℝ)⁻¹ * (hQ.C 1 * D * Mbar) * u ^ 2
        ≤ (N : ℝ)⁻¹ * (hQ.C 1 * D * Mbar) * (u * h) :=
          mul_le_mul_of_nonneg_left hle hcoef
      _ = (u / h) * ((N : ℝ)⁻¹ * (hQ.C 1 * D * h ^ 2 * Mbar)) := by
          field_simp [hh.ne']
  have hgoal : ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
      (lval := lval) (b := signBPrime row N) (h := signH row N)
      (γ := γ) (B := B) (w₂ := w₂) u z‖ =
      ‖((h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u,
          (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, G q).prod
        ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, G q)‖ := by
    unfold fderivScaledSummandUpdate
    dsimp [G, Q, b, h]
  rw [hgoal, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le hpos hvel

end RieszChaos.ProofsB.S5Uniform

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos

set_option maxHeartbeats 600000 in
/-- **Closed unit-ball perturbation with the exact time factor `q/h`.**

The successor tested iterate has derivative `freeScaledCLM + ∑ summand updates`.
Applying the factorized single-summand bound to each of the at most `N`
summands gives the perturbation bound `(q/h) · C₁ · D · h² · Mbar`. -/
theorem testedFamily_closedBall_one_perturbation_q
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ D) :
    ∀ t : ℕ, 1 ≤ t → t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
          freeScaledCLM (signH row N) q‖ ≤
        (q / signH row N) *
          (hQ.C 1 * D * (signH row N) ^ 2 *
            (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))) := by
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos'' row hN
  have hC0 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N :=
    (signBPrime_le_signB_le_signH row hrow hN).2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨H, hJcontAll⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j start Z hstart
  have hScontAll : ∀ t : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j start Z t) q x)
      (Set.Icc (0 : ℝ) h) :=
    fun t x => continuousOn_scaledPath_testedFamily (Φ := flow.Φ)
      flow.characteristic hχ hrow hN hs hT n i j start Z t x
  have hBcontAll : ∀ k : Fin N, ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j n k r Z) (Set.Icc (0 : ℝ) h) :=
    fun k => continuousOn_backgroundPath_final (Φ := flow.Φ)
      flow.characteristic hχ hrow hN hs hT n i j Z k
  intro t ht1 htn q hq z hz
  rcases t with _ | t'
  · omega
  have htle : t' ≤ n := Nat.le_of_succ_le htn
  have hder := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ)
    (row := row) (N := N) hχ hN hrow hd flow.Φ n s i j start Z
    (t := t') hstart hQ (H t') (hScontAll t') (hJcontAll t') hBcontAll hq z
  have hfd : fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j start Z (t' + 1)) q) z =
      freeScaledCLM h q +
        ∑ k ∈ predictionIndexSet i j,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := signBPrime row N) (h := signH row N)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t')
            (B := fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z)
            (w₂ := (0 : Phase)) q z := by
    simpa [h] using hder.fderiv
  rw [hfd, add_sub_cancel_left]
  let B0 : ℝ :=
    (q / signH row N) *
      ((N : ℝ)⁻¹ * (hQ.C 1 * D * (signH row N) ^ 2 *
        (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))))
  have hB00 : 0 ≤ B0 := by
    dsimp [B0]
    have hq0 : 0 ≤ q := hq.1
    have hMbar0 : 0 ≤ 1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))) := by
      have h1 : (0 : ℝ) ≤ signB row N ^ (-(3 - (row.d : ℝ))) :=
        Real.rpow_nonneg hlpos.le _
      positivity
    have hdiv : 0 ≤ q / signH row N := div_nonneg hq0 hhpos.le
    have hmul : 0 ≤ hQ.C 1 * D * (signH row N) ^ 2 *
        (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ))))) := by
      have hh2 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
      positivity
    exact mul_nonneg hdiv (mul_nonneg (inv_nonneg.mpr hNpos.le) hmul)
  have hterm : ∀ k ∈ predictionIndexSet i j,
      ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          (γ := testedFamily α χ row flow.Φ n s N i j start Z t')
          (B := fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z)
          (w₂ := (0 : Phase)) q z‖ ≤ B0 := by
    intro k _hk
    have hbound := norm_fderivScaledSummandUpdate_le_factor
      (α := α) (χ := χ) (row := row) (N := N) (lval := signB row N)
      (γ := testedFamily α χ row flow.Φ n s N i j start Z t')
      (B := fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z)
      (w₂ := (0 : Phase)) (D := D) (z := z) hD0 hN hd hlpos hlh hQ
      (fun q' hq' => hD t' htle q' hq' z hz) hq
    simpa [B0] using hbound
  have hcardle : ((predictionIndexSet i j).card : ℝ) ≤ (N : ℝ) := by
    have hcard : (predictionIndexSet i j).card ≤ Fintype.card (Fin N) :=
      Finset.card_le_univ _
    simpa using hcard
  have hsum : ‖∑ k ∈ predictionIndexSet i j,
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := signB row N) (b := signBPrime row N) (h := signH row N)
        (γ := testedFamily α χ row flow.Φ n s N i j start Z t')
        (B := fun r => backgroundPath α χ row flow.Φ n s N i j n k r Z)
        (w₂ := (0 : Phase)) q z‖ ≤
      (q / signH row N) *
        (hQ.C 1 * D * (signH row N) ^ 2 *
          (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))) := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have h2 : (∑ k ∈ predictionIndexSet i j, B0) =
        ((predictionIndexSet i j).card : ℝ) * B0 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((predictionIndexSet i j).card : ℝ) * B0 ≤ (N : ℝ) * B0 :=
      mul_le_mul_of_nonneg_right hcardle hB00
    have h4 : (N : ℝ) * B0 =
        (q / signH row N) *
          (hQ.C 1 * D * (signH row N) ^ 2 *
            (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))) := by
      dsimp [B0]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hNne]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  exact hsum

end RieszChaos.ProofsB.S5Uniform

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

