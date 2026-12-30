module

public import RieszChaos.ProofsB.S5.Perturb.LocalGoodExplicit
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageScalingAdapter

/-!
# Scaling-adapter consequence of the explicit local perturbation

Feeds the explicit scaled perturbation bound `scaledLocalDelta` through
`fiberX_x_deriv_close_of_scaled` and `fiberX_v_deriv_close_of_scaled`, giving
the exact unscaled section bounds

* `‖∂_x fiberX - id‖ ≤ δ`, and
* `‖∂_v fiberX - u • id‖ ≤ h δ`

on the scaled good-event ball.  When `δ ≤ 1/20` and `h δ ≤ u/20` this is
precisely the `S5FiberInput` derivative field on that ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos
open RieszChaos.ProofsB.S5TwoPreimage
open RieszChaos.ProofsB.S7

/-- Fibre map is invariant under updating the fibre label `j` at the base
configuration. -/
lemma fiberX_update_base_eq
    {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) (z₀ w : Phase) :
    fiberX α χ row flow n s N i j u (Function.update Z j z₀) w =
      fiberX α χ row flow n s N i j u Z w := by
  have hupd : Function.update (Function.update Z j z₀) j w =
      Function.update Z j w := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update, hk]
  simp only [fiberX, predictedPos, predictedPath, hupd]

set_option maxHeartbeats 400000 in
/-- **Scaled perturbation to the unscaled x/v section bounds on the good ball.**
For a good fibre configuration `z₀`, there is an explicit radius `ρ > 0` in the
scaled distance such that every `w` within `ρ` of `z₀` satisfies the two
section derivative bounds with constants `δ` and `h δ`, where
`δ = scaledLocalDelta ... 1 (forceOrderOneMajorant ...)`. -/
theorem fiberX_section_deriv_close_of_good_local
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hsmallcore : LocalSmallnessCore row N 1
      (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row))
    (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (huh : u ≤ signH row N)
    {Z : Config N} {z₀ : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z₀) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ w : Phase,
        fiberScaledDist (signBPrime row N) (signH row N) w z₀ < ρ →
          (‖fderiv ℝ (fun x' : Pos =>
              fiberX α χ row flow n s N i j u Z (x', velocity w))
              (position w) - (1 : Pos →L[ℝ] Pos)‖ ≤
            scaledLocalDelta (α := α) (T := T) hf row N 1
              (forceOrderOneMajorant α χ hχ row)) ∧
          (‖fderiv ℝ (fun v' : Pos =>
              fiberX α χ row flow n s N i j u Z (position w, v'))
              (velocity w) -
              u • (1 : Pos →L[ℝ] Pos)‖ ≤
            signH row N * scaledLocalDelta (α := α) (T := T) hf row N 1
              (forceOrderOneMajorant α χ hχ row)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Z' : Config N := Function.update Z j z₀
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos'' row hN
  have hz' : PredictionGood 1 α T f χ flow s N Z' := by
    simpa [fiberGood, Z'] using hz
  obtain ⟨ρ, hρpos, _hrow, _hderiv, hpert⟩ :=
    testedFamily_local_deriv_perturbation_explicit_of_good (flow := flow)
      (s := s) (C := 1) (N := N) (Z := Z') hα hχ hf hrow hd hdα hN hs hT
      (by norm_num) hz' n i j j i (Or.inr rfl) (Or.inl rfl) (Ne.symm hij) hn
      hsmallcore
  obtain ⟨H, _hJcont⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z' (Or.inr rfl)
  refine ⟨ρ, hρpos, ?_⟩
  intro w hw
  have hwball : scalePhase b h w ∈
      Metric.ball (scalePhase b h (Z' j)) ρ := by
    have hcenter : Z' j = z₀ := by simp [Z']
    have hdist : ‖scalePhase b h w - scalePhase b h z₀‖ = fiberScaledDist b h w z₀ := by
      rw [← scalePhase_sub, norm_scalePhase_sub_eq_fiberScaledDist b h hb hh]
    rw [Metric.mem_ball, dist_eq_norm, hcenter, hdist]
    exact hw
  have huIcc : u ∈ Set.Icc (0 : ℝ) h := ⟨hu0.le, huh⟩
  have hδ : ‖fderiv ℝ (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j j Z' n) u) (scalePhase b h w) -
        freeScaledCLM h u‖ ≤
      scaledLocalDelta (α := α) (T := T) hf row N 1
        (forceOrderOneMajorant α χ hχ row) :=
    hpert n hn le_rfl u huIcc (scalePhase b h w) hwball
  have hΓ : HasFDerivAt (scaledPath b h
      (testedFamily α χ row flow.Φ n s N i j j Z' n) u)
      (fderiv ℝ (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j j Z' n) u) (scalePhase b h w))
      (scalePhase b h w) :=
    (((H n).contDiff u huIcc).differentiable (by simp) (scalePhase b h w)).hasFDerivAt
  have hx' := fiberX_x_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hv' := fiberX_v_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hZeq : ∀ w : Phase, fiberX α χ row flow n s N i j u Z' w =
      fiberX α χ row flow n s N i j u Z w :=
    fun w => fiberX_update_base_eq (n := n) (s := s) hij u Z z₀ w
  constructor
  · have hfun : (fun x' : Pos => fiberX α χ row flow n s N i j u Z' (x', velocity w)) =
        fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity w) := by
      funext x'
      exact hZeq (x', velocity w)
    simpa [hfun] using hx'
  · have hfun : (fun v' : Pos => fiberX α χ row flow n s N i j u Z' (position w, v')) =
        fun v' : Pos => fiberX α χ row flow n s N i j u Z (position w, v') := by
      funext v'
      exact hZeq (position w, v')
    simpa [hfun] using hv'

end RieszChaos.S5Perturb
