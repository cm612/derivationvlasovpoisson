module

public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageRadius

/-!
# Scaling adapter: scaled path derivative perturbation to `fiberX` sections

This file converts a perturbation bound

`‖fderiv (scaledPath b' h γ u) (scalePhase b' h z) - freeScaledCLM h u‖ ≤ δ`

for the scaled tested path `γ` into the two unscaled section bounds of
`S5FiberInput`:

* `‖∂_x fiberX - id‖ ≤ δ` (the factor `1/b'` cancels), and
* `‖∂_v fiberX - u • id‖ ≤ h δ`.

In particular if the remaining local derivative input says `δ ≤ 1/20` and
`h δ ≤ u/20`, then the exact `S5FiberInput` derivative bounds on a convex
scale-dependent neighbourhood follow.
-/

@[expose] public section

open Set Filter Topology
open scoped Real BigOperators

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Elementary scaling evaluations -/

lemma scalePhaseCLM_inl_apply (b h : ℝ) (x : Pos) :
    scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos x) =
      ((b⁻¹ : ℝ) • x, (0 : Pos)) := by
  ext i <;> simp [scalePhaseCLM, ContinuousLinearMap.inl]

lemma scalePhaseCLM_inr_apply (b h : ℝ) (v : Pos) :
    scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos v) =
      ((0 : Pos), ((h / b : ℝ) • v)) := by
  ext i <;> simp [scalePhaseCLM, ContinuousLinearMap.inr]

lemma fst_freeScaledCLM_scalePhaseCLM_inl (b h u : ℝ) (hb : b ≠ 0) (x : Pos) :
    b • position (freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos x))) =
      x := by
  rw [scalePhaseCLM_inl_apply]
  simp only [freeScaledCLM_apply, freeScaled, position, velocity, smul_zero, add_zero]
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

lemma fst_freeScaledCLM_scalePhaseCLM_inr (b h u : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) (v : Pos) :
    b • position (freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos v))) =
      u • v := by
  rw [scalePhaseCLM_inr_apply]
  simp only [freeScaledCLM_apply, freeScaled, position, velocity, zero_add]
  rw [smul_smul, smul_smul]
  have hc : (b : ℝ) * (u / h) * (h / b) = u := by field_simp [hb, hh]
  rw [hc]

lemma norm_position_le_norm_phase (z : Phase) : ‖position z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

/-! ## `fiberX` as the scaled position of `testedFamily` -/

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
  {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
  {u : ℝ} {Z : Config N}

lemma fiberX_eq_scaledPosition_testedFamily
    (hij : i ≠ j) (hN : 1 ≤ N) (u : ℝ) (Z : Config N) (z : Phase) :
    fiberX α χ row flow n s N i j u Z z =
      signBPrime row N •
        position (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) u
          (scalePhase (signBPrime row N) (signH row N) z)) := by
  have hb : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hh : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  rw [fiberX_eq_position_testedPath (χ := χ) (row := row) (flow := flow) hij u Z z]
  have hz : unscalePhase (signBPrime row N) (signH row N)
      (scalePhase (signBPrime row N) (signH row N) z) = z :=
    unscalePhase_scalePhase hb hh z
  simp only [scaledPath, testedFamily, hz]
  rw [show scalePhase (signBPrime row N) (signH row N)
      (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z)) =
      ((signBPrime row N)⁻¹ •
          position (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z)),
        ((signH row N / signBPrime row N) •
          velocity (testedPath α χ row flow.Φ n s N i j j n u (Function.update Z j z)))) from rfl]
  simp only [position]
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

/-- Chain rule for `fiberX` viewed through a scaled path. -/
lemma hasFDerivAt_fiberX_of_scaledPath
    {Γ : Phase → Phase} {E : Phase →L[ℝ] Phase} {z : Phase}
    (hEq : ∀ z' : Phase,
      fiberX α χ row flow n s N i j u Z z' =
        signBPrime row N • position (Γ (scalePhase (signBPrime row N) (signH row N) z')))
    (hΓ : HasFDerivAt Γ E (scalePhase (signBPrime row N) (signH row N) z)) :
    HasFDerivAt (fiberX α χ row flow n s N i j u Z)
      (((signBPrime row N : ℝ) •
          ((ContinuousLinearMap.fst ℝ Pos Pos).comp E)).comp
        (scalePhaseCLM (signBPrime row N) (signH row N))) z := by
  have hpos : HasFDerivAt (fun p : Phase => position p)
      (ContinuousLinearMap.fst ℝ Pos Pos)
      (Γ (scalePhase (signBPrime row N) (signH row N) z)) := by
    simpa [position] using
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos)
        (p := Γ (scalePhase (signBPrime row N) (signH row N) z)))
  have h1 : HasFDerivAt (fun w : Phase => position (Γ w))
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp E)
      (scalePhase (signBPrime row N) (signH row N) z) :=
    hpos.comp _ hΓ
  have h2 : HasFDerivAt
      (fun w : Phase => (signBPrime row N : ℝ) • position (Γ w))
      ((signBPrime row N : ℝ) • ((ContinuousLinearMap.fst ℝ Pos Pos).comp E))
      (scalePhase (signBPrime row N) (signH row N) z) :=
    h1.const_smul (signBPrime row N : ℝ)
  have hscale : HasFDerivAt (scalePhase (signBPrime row N) (signH row N))
      (scalePhaseCLM (signBPrime row N) (signH row N)) z := by
    have h := (scalePhaseCLM (signBPrime row N) (signH row N)).hasFDerivAt (x := z)
    convert h using 1
    funext w
    exact (scalePhaseCLM_apply (signBPrime row N) (signH row N) w).symm
  have hcomp := h2.comp z hscale
  change HasFDerivAt (fun z' : Phase => (signBPrime row N : ℝ) •
      position (Γ (scalePhase (signBPrime row N) (signH row N) z')))
      (((signBPrime row N : ℝ) •
          ((ContinuousLinearMap.fst ℝ Pos Pos).comp E)).comp
        (scalePhaseCLM (signBPrime row N) (signH row N))) z at hcomp
  have hfun : (fun z' : Phase => (signBPrime row N : ℝ) •
      position (Γ (scalePhase (signBPrime row N) (signH row N) z'))) =
      fiberX α χ row flow n s N i j u Z := by
    funext z'
    exact (hEq z').symm
  rw [hfun] at hcomp
  exact hcomp

/-! ## Section perturbation bounds -/

/-- The scaled-perturbation bound yields the unscaled position-section
bound with the same constant `δ` (the `1/b'` cancels exactly). -/
theorem fiberX_x_deriv_close_of_scaled
    (hij : i ≠ j) (hN : 1 ≤ N)
    {z : Phase}
    (hΓ : HasFDerivAt
      (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z))
      (scalePhase (signBPrime row N) (signH row N) z))
    {δ : ℝ}
    (hδ : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z) -
      freeScaledCLM (signH row N) u‖ ≤ δ) :
    ‖fderiv ℝ (fun x' : Pos =>
        fiberX α χ row flow n s N i j u Z (x', velocity z)) (position z) -
      (1 : Pos →L[ℝ] Pos)‖ ≤ δ := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hbne : b ≠ 0 := hb.ne'
  let E : Phase →L[ℝ] Phase := fderiv ℝ (scaledPath b h
    (testedFamily α χ row flow.Φ n s N i j j Z n) u)
    (scalePhase b h z)
  let Err : Phase →L[ℝ] Phase := E - freeScaledCLM h u
  let D : Phase →L[ℝ] Pos := ((b : ℝ) •
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp E)).comp (scalePhaseCLM b h)
  have hFD : HasFDerivAt (fiberX α χ row flow n s N i j u Z) D z := by
    have hEq : ∀ z' : Phase,
        fiberX α χ row flow n s N i j u Z z' =
          b • position (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j j Z n) u
            (scalePhase b h z')) := by
      intro z'
      simpa [b, h] using fiberX_eq_scaledPosition_testedFamily (flow := flow)
        (n := n) (s := s) (N := N) (i := i) (j := j) hij hN u Z z'
    have hΓ' : HasFDerivAt (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j j Z n) u) E (scalePhase b h z) := by
      simpa [b, h, E] using hΓ
    have h := hasFDerivAt_fiberX_of_scaledPath (flow := flow) (n := n) (s := s)
      (N := N) (i := i) (j := j) (u := u) (Z := Z) hEq hΓ'
    simpa [b, h, D, E] using h
  have hmap : HasFDerivAt (fun x' : Pos => (x', velocity z))
      (ContinuousLinearMap.inl ℝ Pos Pos) (position z) :=
    hasFDerivAt_prodMk_left (position z) (velocity z)
  have hsec := hFD.comp (position z) hmap
  change HasFDerivAt (fun x' : Pos =>
      fiberX α χ row flow n s N i j u Z (x', velocity z))
      (D.comp (ContinuousLinearMap.inl ℝ Pos Pos)) (position z) at hsec
  have hfderiv : fderiv ℝ (fun x' : Pos =>
      fiberX α χ row flow n s N i j u Z (x', velocity z)) (position z) =
      D.comp (ContinuousLinearMap.inl ℝ Pos Pos) := hsec.fderiv
  rw [hfderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (le_trans (norm_nonneg _) hδ) ?_
  intro dx
  change ‖D (ContinuousLinearMap.inl ℝ Pos Pos dx) - dx‖ ≤ δ * ‖dx‖
  have hDapply : D (ContinuousLinearMap.inl ℝ Pos Pos dx) =
      b • position (E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) := by
    simp [D, position]
  have hEsplit : E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) =
      freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) +
        Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) := by
    change E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) =
      freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) +
        (E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) -
          freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)))
    abel
  rw [hDapply, hEsplit]
  have hpos_add : position (freeScaledCLM h u
        (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) +
      Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) =
      position (freeScaledCLM h u
        (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) +
      position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) := rfl
  rw [hpos_add, smul_add]
  have hfree : b • position (freeScaledCLM h u
      (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) = dx := by
    simpa [b, h] using fst_freeScaledCLM_scalePhaseCLM_inl b h u hbne dx
  rw [hfree]
  have hsub : dx +
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) - dx =
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) := by
    abel
  rw [hsub]
  have h1 : ‖b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)))‖ ≤
      b * ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (norm_position_le_norm_phase _) hb.le
  have h2 : ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))‖ ≤
      ‖Err‖ * (b⁻¹ * ‖dx‖) := by
    have hle := ContinuousLinearMap.le_opNorm Err
      (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))
    have hS : ‖scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)‖ ≤ b⁻¹ * ‖dx‖ := by
      rw [scalePhaseCLM_inl_apply]
      have hprod : ‖((b⁻¹ : ℝ) • dx, (0 : Pos))‖ ≤ b⁻¹ * ‖dx‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
        · have h0 : ‖((0 : Pos))‖ = 0 := norm_zero
          rw [h0]
          exact mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg dx)
      exact hprod
    exact hle.trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  have hErr : ‖Err‖ ≤ δ := by simpa [Err, E, b, h] using hδ
  calc ‖b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)))‖
      ≤ b * ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))‖ := h1
    _ ≤ b * (‖Err‖ * (b⁻¹ * ‖dx‖)) :=
        mul_le_mul_of_nonneg_left h2 hb.le
    _ = ‖Err‖ * ‖dx‖ := by field_simp [hbne]
    _ ≤ δ * ‖dx‖ := mul_le_mul_of_nonneg_right hErr (norm_nonneg _)

/-- The scaled-perturbation bound yields the unscaled velocity-section
bound with constant `h δ`. -/
theorem fiberX_v_deriv_close_of_scaled
    (hij : i ≠ j) (hN : 1 ≤ N)
    {z : Phase}
    (hΓ : HasFDerivAt
      (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z))
      (scalePhase (signBPrime row N) (signH row N) z))
    {δ : ℝ}
    (hδ : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z) -
      freeScaledCLM (signH row N) u‖ ≤ δ) :
    ‖fderiv ℝ (fun v' : Pos =>
        fiberX α χ row flow n s N i j u Z (position z, v')) (velocity z) -
      u • (1 : Pos →L[ℝ] Pos)‖ ≤ signH row N * δ := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hbne : b ≠ 0 := hb.ne'
  have hh : 0 < h := signH_pos'' row hN
  let E : Phase →L[ℝ] Phase := fderiv ℝ (scaledPath b h
    (testedFamily α χ row flow.Φ n s N i j j Z n) u)
    (scalePhase b h z)
  let Err : Phase →L[ℝ] Phase := E - freeScaledCLM h u
  let D : Phase →L[ℝ] Pos := ((b : ℝ) •
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp E)).comp (scalePhaseCLM b h)
  have hFD : HasFDerivAt (fiberX α χ row flow n s N i j u Z) D z := by
    have hEq : ∀ z' : Phase,
        fiberX α χ row flow n s N i j u Z z' =
          b • position (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j j Z n) u
            (scalePhase b h z')) := by
      intro z'
      simpa [b, h] using fiberX_eq_scaledPosition_testedFamily (flow := flow)
        (n := n) (s := s) (N := N) (i := i) (j := j) hij hN u Z z'
    have hΓ' : HasFDerivAt (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j j Z n) u) E (scalePhase b h z) := by
      simpa [b, h, E] using hΓ
    have h := hasFDerivAt_fiberX_of_scaledPath (flow := flow) (n := n) (s := s)
      (N := N) (i := i) (j := j) (u := u) (Z := Z) hEq hΓ'
    simpa [b, h, D, E] using h
  have hmap : HasFDerivAt (fun v' : Pos => (position z, v'))
      (ContinuousLinearMap.inr ℝ Pos Pos) (velocity z) :=
    hasFDerivAt_prodMk_right (position z) (velocity z)
  have hsec := hFD.comp (velocity z) hmap
  change HasFDerivAt (fun v' : Pos =>
      fiberX α χ row flow n s N i j u Z (position z, v'))
      (D.comp (ContinuousLinearMap.inr ℝ Pos Pos)) (velocity z) at hsec
  have hfderiv : fderiv ℝ (fun v' : Pos =>
      fiberX α χ row flow n s N i j u Z (position z, v')) (velocity z) =
      D.comp (ContinuousLinearMap.inr ℝ Pos Pos) := hsec.fderiv
  rw [hfderiv]
  have hHδ : 0 ≤ h * δ := by
    have hδnn : 0 ≤ δ := le_trans (norm_nonneg _) hδ
    exact mul_nonneg hh.le hδnn
  refine ContinuousLinearMap.opNorm_le_bound _ hHδ ?_
  intro dv
  change ‖D (ContinuousLinearMap.inr ℝ Pos Pos dv) - u • dv‖ ≤ h * δ * ‖dv‖
  have hDapply : D (ContinuousLinearMap.inr ℝ Pos Pos dv) =
      b • position (E (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) := by
    simp [D, position]
  have hEsplit : E (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) =
      freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) +
        Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) := by
    change E (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) =
      freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) +
        (E (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) -
          freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)))
    abel
  rw [hDapply, hEsplit]
  have hpos_add : position (freeScaledCLM h u
        (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) +
      Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) =
      position (freeScaledCLM h u
        (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) +
      position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) := rfl
  rw [hpos_add, smul_add]
  have hfree : b • position (freeScaledCLM h u
      (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) = u • dv := by
    simpa [b, h] using fst_freeScaledCLM_scalePhaseCLM_inr b h u hbne hh.ne' dv
  rw [hfree]
  have hsub : u • dv +
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) - u • dv =
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) := by
    abel
  rw [hsub]
  have h1 : ‖b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)))‖ ≤
      b * ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (norm_position_le_norm_phase _) hb.le
  have h2 : ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))‖ ≤
      ‖Err‖ * ((h / b) * ‖dv‖) := by
    have hle := ContinuousLinearMap.le_opNorm Err
      (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))
    have hS : ‖scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)‖ ≤ (h / b) * ‖dv‖ := by
      rw [scalePhaseCLM_inr_apply]
      have hprod : ‖((0 : Pos), ((h / b : ℝ) • dv))‖ ≤ (h / b) * ‖dv‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · have h0 : ‖((0 : Pos))‖ = 0 := norm_zero
          rw [h0]
          exact mul_nonneg (div_nonneg hh.le hb.le) (norm_nonneg dv)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
      exact hprod
    exact hle.trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))
  have hErr : ‖Err‖ ≤ δ := by simpa [Err, E, b, h] using hδ
  calc ‖b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)))‖
      ≤ b * ‖Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))‖ := h1
    _ ≤ b * (‖Err‖ * ((h / b) * ‖dv‖)) :=
        mul_le_mul_of_nonneg_left h2 hb.le
    _ = h * ‖Err‖ * ‖dv‖ := by field_simp [hbne]
    _ ≤ h * δ * ‖dv‖ := by
        have hmul := mul_le_mul_of_nonneg_right hErr (norm_nonneg dv)
        have hhδ := mul_le_mul_of_nonneg_left hmul hh.le
        calc h * ‖Err‖ * ‖dv‖ = h * (‖Err‖ * ‖dv‖) := by ring
          _ ≤ h * (δ * ‖dv‖) := hhδ
          _ = h * δ * ‖dv‖ := by ring

end RieszChaos.ProofsB.S5TwoPreimage
