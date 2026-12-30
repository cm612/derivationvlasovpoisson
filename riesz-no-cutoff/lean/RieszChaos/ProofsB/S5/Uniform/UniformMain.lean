module

public import RieszChaos.ProofsB.S5.Uniform.UniformSection

/-!
# Unconditional uniform all-offset `S5FiberInput`

This is the unconditional all-offset theorem.  The boundary-layer spike in
the velocity-output row of the scaled derivative is harmless for the two
`S5FiberInput` derivative fields, which depend only on the position-output
row.  The latter carries the extra factor `u / signH row N`, so the exact
`1/20` and `u/20` bounds hold with a single eventual threshold in `N`,
uniformly for `u ∈ (0, signH row N]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage

set_option maxHeartbeats 600000 in
/-- **Uniform all-offset `S5FiberInput` assembly (unconditional).**  Under the
standard exponent, cutoff, strong-profile, sign-row and scale hypotheses, for
all sufficiently large `N`, every `s ∈ [0,T]`, every distinct `i, j`, every
configuration `Z`, iterate count `n ≥ 1`, and every offset
`u ∈ (0, signH row N]`, the fibre carries a full `S5FiberInput` structure with
`S := fiberGoodZone`.  The eventual threshold in `N` is independent of `u`. -/
theorem eventually_nonempty_S5FiberInput_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) := by
  have hT : 0 ≤ T := hf.hT.le
  have hfC2 : C2Profile α T f := hf.toBaseProfile.toC2
  have hderivEv :=
    eventually_fiberGoodZone_section_deriv_close_twentieth_uniform
      (flow := flow) hα hχ hf hrow hd hdα
  have hsmallEv :=
    eventually_local_smallness_actual_structures
      (α := α) hα hχ row hrow hd hdα (C := (1 : ℝ)) zero_le_one
  have hlipEv :=
    eventually_vlasovField_lipschitz_absorption (α := α) (T := T) (f := f)
      hf row hrow
  have hgapEv := eventually_two_preimage_scale_gap row hrow
  filter_upwards [eventually_ge_atTop (1 : ℕ), hderivEv, hsmallEv, hlipEv, hgapEv]
    with N hNge hderivN hsmallAll hlip hgap
  intro s hs i j hij Z n hn u hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
  let S : Set Phase := fiberGoodZone (χ := χ) (row := row) flow n s N i j Z
  have hgoodZone : ∀ z z' : Phase,
      fiberGood α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S :=
    fiberGoodZone_good_zone (χ := χ) (row := row) flow n s N i j Z
  have hdiffX : ∀ z ∈ S, DifferentiableAt ℝ
      (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
      (position z) := fun z _ =>
    fiberX_x_section_differentiableAt (flow := flow) (s := s) (N := N)
      (i := i) (j := j) hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z
  have hdiffV : ∀ z ∈ S, DifferentiableAt ℝ
      (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
      (velocity z) := fun z _ =>
    fiberX_v_section_differentiableAt (flow := flow) (s := s) (N := N)
      (i := i) (j := j) hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z
  have hderiv : ∀ z' ∈ S,
      (‖fderiv ℝ (fun x' : Pos =>
          fiberX α χ row flow n s N i j u Z (x', velocity z'))
          (position z') - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
      (‖fderiv ℝ (fun v' : Pos =>
          fiberX α χ row flow n s N i j u Z (position z', v'))
          (velocity z') - u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) :=
    fun z' hz' => hderivN s hs i j hij Z n hn u hu z' hz'
  have hderivX : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) :=
    fun z hz => (hderiv z hz).1
  have hderivV : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u := by
    intro z hz
    have h := (hderiv z hz).2
    have hdiv : u / 20 = (1 / 20 : ℝ) * u := by ring
    have hone : (1 : Pos →L[ℝ] Pos) = ContinuousLinearMap.id ℝ Pos := rfl
    rw [hdiv, hone] at h
    exact h
  have hdetX : ∀ z ∈ S,
      (1 / 2 : ℝ) ≤
        |(fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z)).det| :=
    fun z hz => det_ge_half_of_norm_sub_id_le_twenty _ (hderivX z hz)
  have hdetV : ∀ z ∈ S,
      u ^ 3 / 2 ≤
        |(fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z)).det| :=
    fun z hz => det_ge_cube_half_of_norm_sub_smul_id_le_twenty u hu.1 _ (hderivV z hz)
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hNge
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hNge
  have hsmallCore : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1) :=
    hsmallAll hNge
  have hpre := fiberX_preimage_close_x_v_of_local_good_and_deriv
    (flow := flow) (s := s) (N := N) (i := i) (j := j) hij
    hα hχ hf hrow hd hNge hs hT hQ0 hQ1 hsmallCore n hu.1 hu.2 hlip hgap
    hgoodZone hdiffX hderivX hdiffV hderivV
  refine ⟨{
    S := S
    measurable_good :=
      measurableSet_fiberGood_of_profile hα hfC2 hχ flow hs Z
    continuous_X := fun z _ =>
      (fiberX_differentiableAt (flow := flow) (s := s) (N := N) (i := i) (j := j)
        hα hχ hf hrow hd hdα hNge hij hs hT n huIcc Z z).continuousAt.continuousWithinAt
    good_zone := hgoodZone
    diff_x := hdiffX
    deriv_x_bound := hderivX
    diff_v := hdiffV
    deriv_v_bound := hderivV
    det_x_lower := hdetX
    det_v_lower := hdetV
    preimage_close_x := hpre.1
    preimage_close_v := hpre.2
  }⟩

end RieszChaos.ProofsB.S5Uniform
