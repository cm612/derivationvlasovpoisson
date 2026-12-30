module

public import RieszChaos.ProofsB.S5.Uniform.UniformAssembly
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageScalingAdapter
public import RieszChaos.ProofsB.S5.Uniform.PositionRowGood

/-!
# Position-row scaling adapter and uniform section derivative bounds

The `S5FiberInput` x- and v-section derivative fields depend only on the
position-output row of the scaled derivative difference.  We replace the
full-norm scaling adapter by its position-row form: a bound
`‖fst ∘ (DΦ - free)‖ ≤ δ` yields `‖∂_x fiberX - I‖ ≤ δ` and
`‖∂_v fiberX - u I‖ ≤ h δ`.

Combined with the position-row perturbation of `PositionRow.lean`, the
`h = signH row N` factor in the velocity field produces an extra `u / h`
which, together with `δ ≤ (u / h) * Δ_N`, gives the exact uniform `1/20`
and `u/20` bounds with `Δ_N → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S5TwoPreimage

/-- Position-row scaling adapter for the x-section. -/
theorem fiberX_x_deriv_close_of_scaled_pos
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {u : ℝ} {Z : Config N}
    (hij : i ≠ j) (hN : 1 ≤ N) {z : Phase}
    (hΓ : HasFDerivAt
      (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z))
      (scalePhase (signBPrime row N) (signH row N) z))
    {δ : ℝ}
    (hδ : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) u)
          (scalePhase (signBPrime row N) (signH row N) z) -
        freeScaledCLM (signH row N) u)‖ ≤ δ) :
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
  have hδnn : 0 ≤ δ := le_trans (norm_nonneg _) hδ
  refine ContinuousLinearMap.opNorm_le_bound _ hδnn ?_
  intro dx
  change ‖D (ContinuousLinearMap.inl ℝ Pos Pos dx) - dx‖ ≤ δ * ‖dx‖
  have hDapply : D (ContinuousLinearMap.inl ℝ Pos Pos dx) =
      b • position (E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) := by
    simp [D, position]
  have hEsplit : E (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) =
      freeScaledCLM h u (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) +
        Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) := by
    change E _ = freeScaledCLM h u _ + (E _ - freeScaledCLM h u _)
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
  have hposErr : position (Err (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))) =
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)) := rfl
  rw [hposErr]
  have h1 : ‖b • (((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)))‖ ≤
      b * (δ * (b⁻¹ * ‖dx‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    have hS : ‖scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)‖ ≤ b⁻¹ * ‖dx‖ := by
      rw [scalePhaseCLM_inl_apply]
      have hprod : ‖((b⁻¹ : ℝ) • dx, (0 : Pos))‖ ≤ b⁻¹ * ‖dx‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
        · simp only [norm_zero]
          exact mul_nonneg (inv_nonneg.mpr hb.le) (norm_nonneg dx)
      exact hprod
    have hle := ContinuousLinearMap.le_opNorm
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
      (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx))
    have hErr : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp Err‖ ≤ δ := by
      simpa [Err, E, b, h] using hδ
    exact hle.trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right hErr (by positivity)))
  calc ‖b • (((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inl ℝ Pos Pos dx)))‖
      ≤ b * (δ * (b⁻¹ * ‖dx‖)) := h1
    _ = δ * ‖dx‖ := by field_simp [hbne]

/-- Position-row scaling adapter for the v-section. -/
theorem fiberX_v_deriv_close_of_scaled_pos
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {u : ℝ} {Z : Config N}
    (hij : i ≠ j) (hN : 1 ≤ N) {z : Phase}
    (hΓ : HasFDerivAt
      (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z))
      (scalePhase (signBPrime row N) (signH row N) z))
    {δ : ℝ}
    (hδ : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j j Z n) u)
          (scalePhase (signBPrime row N) (signH row N) z) -
        freeScaledCLM (signH row N) u)‖ ≤ δ) :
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
    change E _ = freeScaledCLM h u _ + (E _ - freeScaledCLM h u _)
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
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) -
        u • dv =
      b • position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) := by
    abel
  rw [hsub]
  have hposErr : position (Err (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))) =
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)) := rfl
  rw [hposErr]
  have hS : ‖scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)‖ ≤ (h / b) * ‖dv‖ := by
    rw [scalePhaseCLM_inr_apply]
    have hprod : ‖((0 : Pos), ((h / b : ℝ) • dv))‖ ≤ (h / b) * ‖dv‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hh hb)]
    exact hprod
  have hErr : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp Err‖ ≤ δ := by
    simpa [Err, E, b, h] using hδ
  have h1 : ‖b • (((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)))‖ ≤
      b * (δ * ((h / b) * ‖dv‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    have hle := ContinuousLinearMap.le_opNorm
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
      (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv))
    exact hle.trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right hErr (by positivity)))
  calc ‖b • (((ContinuousLinearMap.fst ℝ Pos Pos).comp Err)
        (scalePhaseCLM b h (ContinuousLinearMap.inr ℝ Pos Pos dv)))‖
      ≤ b * (δ * ((h / b) * ‖dv‖)) := h1
    _ = h * δ * ‖dv‖ := by field_simp [hbne]

end RieszChaos.ProofsB.S5Uniform


namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage

set_option maxHeartbeats 600000 in
/-- **Uniform all-offset section derivative bounds on the radius-one good
zone.**  Eventually in `N`, for every offset `u ∈ (0, signH row N]` and every
point of `fiberGoodZone`, the two sections of `fiberX` satisfy exactly the
`1/20` and `u/20` fields of `S5FiberInput`, with no dependence of the
threshold in `N` on `u`. -/
theorem eventually_fiberGoodZone_section_deriv_close_twentieth_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (‖fderiv ℝ (fun x' : Pos =>
              fiberX α χ row flow n s N i j u Z (x', velocity z'))
              (position z') - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
          (‖fderiv ℝ (fun v' : Pos =>
              fiberX α χ row flow n s N i j u Z (position z', v'))
              (velocity z') - u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) := by
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  let Dind : ℝ := m2IndependentDerivBound (α := α) (T := T) (f := f) hf
  let Dbound : ℝ := max Dind 4
  have hDind0 : 0 ≤ Dind :=
    m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf
  have hDbound0 : 0 ≤ Dbound := le_trans hDind0 (le_max_left _ _)
  have hM0 : 0 ≤ M := forceOrderOneMajorant_nonneg hα hχ row hd
  -- The coefficient `9 M Dbound (2 target)` tends to zero.
  have hlim : Tendsto (fun N : ℕ =>
      9 * M * Dbound * (2 * predictionTarget row N 0)) atTop (𝓝 0) := by
    have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
      (9 * M * Dbound * 2)
    have h' : (fun N : ℕ => 9 * M * Dbound * 2 * predictionTarget row N 0) =
        fun N : ℕ => 9 * M * Dbound * (2 * predictionTarget row N 0) := by
      funext N; ring
    rw [h'] at h
    simpa using h
  have hSmall : ∀ᶠ N : ℕ in atTop,
      9 * M * Dbound * (2 * predictionTarget row N 0) ≤ (1 / 20 : ℝ) := by
    have hle := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
    filter_upwards [hle] with N hN
    exact hN
  have hT : 0 ≤ T := hf.hT.le
  filter_upwards [eventually_ge_atTop 1,
    eventually_fiberGoodZone_position_perturbation
      (flow := flow) hα hχ hf hrow hd hdα,
    hSmall] with N hN hPos hSmallN
  intro s hs i j hij Z n hn u hu z' hz'
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
  -- position-row perturbation bound at the final iterate `n`
  have hδ : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z') -
      freeScaledCLM (signH row N) u)‖ ≤
      (u / signH row N) * (9 * M * Dbound * (2 * predictionTarget row N 0)) := by
    have h := hPos s hs hT i j hij Z n hn n hn le_rfl u huIcc z' hz'
    simpa [M, Dbound, Dind] using h
  -- differentiability in the scaled initial phase at `u`
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  have hcd : ContDiff ℝ 1 (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u) :=
    (H n).contDiff u huIcc
  have hΓ : HasFDerivAt (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z'))
      (scalePhase (signBPrime row N) (signH row N) z') :=
    (hcd.differentiable (by simp) (scalePhase (signBPrime row N) (signH row N) z')).hasFDerivAt
  have hx := fiberX_x_deriv_close_of_scaled_pos (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hv := fiberX_v_deriv_close_of_scaled_pos (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hratio : u / signH row N ≤ 1 := (div_le_one hhpos).mpr hu.2
  have hδle : (u / signH row N) *
      (9 * M * Dbound * (2 * predictionTarget row N 0)) ≤ (1 / 20 : ℝ) := by
    have hc0 : 0 ≤ 9 * M * Dbound * (2 * predictionTarget row N 0) := by
      have ht0 : 0 ≤ predictionTarget row N 0 :=
        (predictionTarget_pos row hrow hN 0).le
      positivity
    calc (u / signH row N) * (9 * M * Dbound * (2 * predictionTarget row N 0))
        ≤ 1 * (9 * M * Dbound * (2 * predictionTarget row N 0)) :=
          mul_le_mul_of_nonneg_right hratio hc0
      _ ≤ (1 / 20 : ℝ) := by simpa using hSmallN
  have hδu : signH row N * ((u / signH row N) *
      (9 * M * Dbound * (2 * predictionTarget row N 0))) ≤ u / 20 := by
    have heq : signH row N * ((u / signH row N) *
        (9 * M * Dbound * (2 * predictionTarget row N 0))) =
        u * (9 * M * Dbound * (2 * predictionTarget row N 0)) := by
      field_simp [hhpos.ne']
    rw [heq]
    have h3 : u / 20 = u * (1 / 20 : ℝ) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hSmallN hu.1.le
  constructor
  · exact hx.trans hδle
  · exact hv.trans hδu

end RieszChaos.ProofsB.S5Uniform
