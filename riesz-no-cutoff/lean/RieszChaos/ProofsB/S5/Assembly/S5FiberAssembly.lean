module

public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivSmallness
public import RieszChaos.ProofsB.S5.Perturb.RadiusOneCompose
public import RieszChaos.ProofsB.S5.Limit.S5DetLower
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageS5Fields
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageAsymptotics

/-!
# Fixed-offset assembly of `S5FiberInput`

For a fixed positive offset `u > 0`, eventually in `N`, every admissible
fibre configuration satisfies the full `S5FiberInput` structure with the
radius-one zone `S := fiberGoodZone`.

Every field is filled at its exact type:

* `measurable_good` — `measurableSet_fiberGood_of_profile`;
* `continuous_X` — `fiberX_differentiableAt` (differentiability at every
  phase implies continuity);
* `good_zone` — `fiberGoodZone_good_zone`;
* `diff_x`, `diff_v` — `fiberX_x_section_differentiableAt`,
  `fiberX_v_section_differentiableAt`;
* `deriv_x_bound`, `deriv_v_bound` —
  `eventually_fiberGoodZone_section_deriv_close_twentieth` (the exact
  `1/20` and `u/20` bounds on `fiberGoodZone`);
* `det_x_lower`, `det_v_lower` —
  `det_ge_half_of_norm_sub_id_le_twenty` and
  `det_ge_cube_half_of_norm_sub_smul_id_le_twenty`;
* `preimage_close_x`, `preimage_close_v` —
  `fiberX_preimage_close_x_v_of_local_good_and_deriv` with the explicit
  order-one force inputs, the eventual `LocalSmallnessCore`, the eventual
  Vlasov-field Lipschitz absorption and the eventual two-preimage scale gap
  `eventually_two_preimage_scale_gap`.

The quantifier order keeps `u > 0` fixed before the eventual filter; no
uniform statement over all `u ∈ (0, signH row N]` is claimed.
-/

@[expose] public section

open Filter Set Topology
open scoped Real BigOperators

namespace RieszChaos.ProofsB.S5Assembly

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage
open RieszChaos.S5Perturb

/-- **Fixed-offset `S5FiberInput` assembly.**

Let `u > 0` be fixed. Under the standard exponent, cutoff, strong-profile,
sign-row and scale hypotheses (`d < 1`, `d ≤ 2 - α`), for all sufficiently
large `N`, every `s ∈ [0, T]`, distinct `i, j`, configuration `Z`, iterate
count `n ≥ 1`, and offset `0 < u ≤ signH row N`, the fibre carries a full
`S5FiberInput` structure with `S := fiberGoodZone`. -/
theorem eventually_nonempty_S5FiberInput
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      u ≤ signH row N →
        Nonempty (S5FiberInput α T f χ row flow n s N i j u Z) := by
  have hT : 0 ≤ T := hf.hT.le
  have hfC2 : C2Profile α T f := hf.toBaseProfile.toC2
  -- All eventual inputs, with `u > 0` fixed before the filter.
  have hderivEv :=
    eventually_fiberGoodZone_section_deriv_close_twentieth
      (flow := flow) hα hχ hf hrow hd hdα hu
  have hsmallEv :=
    eventually_local_smallness_actual_structures
      (α := α) hα hχ row hrow hd hdα (C := (1 : ℝ)) zero_le_one
  have hlipEv :=
    eventually_vlasovField_lipschitz_absorption (α := α) (T := T) (f := f)
      hf row hrow
  have hgapEv := eventually_two_preimage_scale_gap row hrow
  filter_upwards [eventually_ge_atTop (1 : ℕ), hderivEv, hsmallEv, hlipEv, hgapEv]
    with N hNge hderiv hsmallAll hlip hgap
  intro s hs i j hij Z n hn huh
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.le, huh⟩
  let S : Set Phase := fiberGoodZone (χ := χ) (row := row) flow n s N i j Z
  -- Exact `good_zone` via the radius-one zone.
  have hgoodZone : ∀ z z' : Phase,
      fiberGood α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 → z' ∈ S :=
    fiberGoodZone_good_zone (χ := χ) (row := row) flow n s N i j Z
  -- Section differentiability everywhere (hence on `S`).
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
  -- Exact `1/20` and `u/20` derivative bounds on `fiberGoodZone`.
  have hderivX : ∀ z ∈ S,
      ‖fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z) - ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) :=
    fun z hz => (hderiv s hs hT i j hij Z n hn huh z hz).1
  have hderivV : ∀ z ∈ S,
      ‖fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z) - u • ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ) * u := by
    intro z hz
    have h := (hderiv s hs hT i j hij Z n hn huh z hz).2
    have hdiv : u / 20 = (1 / 20 : ℝ) * u := by ring
    have hone : (1 : Pos →L[ℝ] Pos) = ContinuousLinearMap.id ℝ Pos := rfl
    rw [hdiv, hone] at h
    exact h
  -- Determinant lower bounds from the section derivative bounds.
  have hdetX : ∀ z ∈ S,
      (1 / 2 : ℝ) ≤
        |(fderiv ℝ (fun x' : Pos => fiberX α χ row flow n s N i j u Z (x', velocity z))
          (position z)).det| :=
    fun z hz => det_ge_half_of_norm_sub_id_le_twenty _ (hderivX z hz)
  have hdetV : ∀ z ∈ S,
      u ^ 3 / 2 ≤
        |(fderiv ℝ (fun v' : Pos => fiberX α χ row flow n s N i j u Z (position z, v'))
          (velocity z)).det| :=
    fun z hz => det_ge_cube_half_of_norm_sub_smul_id_le_twenty u hu _ (hderivV z hz)
  -- Explicit order-one force constants and the local smallness core.
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hNge
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hNge
  have hsmallCore : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1) :=
    hsmallAll hNge
  -- Exact two-preimage fields (with the stated radii, indeed equality).
  have hpre := fiberX_preimage_close_x_v_of_local_good_and_deriv
    (flow := flow) (s := s) (N := N) (i := i) (j := j) hij
    hα hχ hf hrow hd hNge hs hT hQ0 hQ1 hsmallCore n hu huh hlip hgap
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

end RieszChaos.ProofsB.S5Assembly
