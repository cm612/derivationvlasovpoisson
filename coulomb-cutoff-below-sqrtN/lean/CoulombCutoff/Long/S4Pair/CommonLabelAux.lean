module

public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Short.S4Average.Translation

/-!
# rev3 §4.5: auxiliary lemmas for `pair_derivative` (node B.4.12)

Auxiliary to `pair_derivative` (`CommonLabel.lean`; rev3 L1313-1318); no numbered statement is
realised here: the Leibniz rule for `N⁻¹ ∫_t^{t+l} (1 - (u - t)/l) U_u du` with a time integrand
continuous only near `[t, t + l]`, the symmetry of `P^l`, and the translation of the time
integral along the characteristics.

Main declarations: `comm_leibniz_local`, `PairEnv.comm_primP_symm`, `PairEnv.comm_primP_leibniz`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory


/-- Leibniz rule for `h ↦ ∫_0^l (1 - s/l) w(t + h + s) ds` with `w` continuous. -/
theorem comm_leibniz_cont (w : ℝ → ℝ) (hw : Continuous w) (t l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun h : ℝ => ∫ s in (0:ℝ)..l, (1 - s / l) * w (t + h + s))
      (-w t + l⁻¹ * ∫ s in (0:ℝ)..l, w (t + s)) 0 := by
  set F : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..y, w x with hF
  set G : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..y, x * w x with hG
  have hFd : ∀ y, HasDerivAt F (w y) y := fun y => (hw.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hGd : ∀ y, HasDerivAt G (y * w y) y := fun y =>
    ((continuous_id.mul hw).integral_hasStrictDerivAt 0 y).hasDerivAt
  have hi : ∀ a b : ℝ, IntervalIntegrable w volume a b := fun a b => hw.intervalIntegrable a b
  have hi' : ∀ a b : ℝ, IntervalIntegrable (fun x => x * w x) volume a b := fun a b =>
    (continuous_id.mul hw).intervalIntegrable a b
  have hshift : ∀ d : ℝ, ∫ s in (0:ℝ)..l, w (d + s) = F (d + l) - F d := by
    intro d
    rw [intervalIntegral.integral_comp_add_left (fun x => w x) d]
    have := intervalIntegral.integral_interval_sub_left (hi 0 (d + l)) (hi 0 d)
    simp only [hF, add_zero]
    exact this.symm
  have hshift' : ∀ d : ℝ, ∫ s in (0:ℝ)..l, (d + s) * w (d + s) = G (d + l) - G d := by
    intro d
    rw [intervalIntegral.integral_comp_add_left (fun x => x * w x) d]
    have := intervalIntegral.integral_interval_sub_left (hi' 0 (d + l)) (hi' 0 d)
    simp only [hG, add_zero]
    exact this.symm
  have hJ : (fun h : ℝ => ∫ s in (0:ℝ)..l, (1 - s / l) * w (t + h + s)) =
      fun h => (1 + (t + h) / l) * (F (t + h + l) - F (t + h)) -
        l⁻¹ * (G (t + h + l) - G (t + h)) := by
    funext h
    have e1 : ∀ s : ℝ, (1 - s / l) * w (t + h + s) =
        (1 + (t + h) / l) * w (t + h + s) - l⁻¹ * ((t + h + s) * w (t + h + s)) := by
      intro s; field_simp; ring
    simp only [e1]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hshift (t + h), hshift' (t + h)]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hJ]
  have h1 : HasDerivAt (fun h : ℝ => t + h) 1 0 := (hasDerivAt_id (0:ℝ)).const_add t
  have h2 : HasDerivAt (fun h : ℝ => t + h + l) 1 0 := h1.add_const l
  have hFa : HasDerivAt (fun h : ℝ => F (t + h + l)) (w (t + 0 + l) * 1) 0 :=
    (hFd (t + 0 + l)).comp_of_eq (0:ℝ) h2 (by simp)
  have hFb : HasDerivAt (fun h : ℝ => F (t + h)) (w (t + 0) * 1) 0 :=
    (hFd (t + 0)).comp_of_eq (0:ℝ) h1 (by simp)
  have hGa : HasDerivAt (fun h : ℝ => G (t + h + l)) ((t + 0 + l) * w (t + 0 + l) * 1) 0 :=
    (hGd (t + 0 + l)).comp_of_eq (0:ℝ) h2 (by simp)
  have hGb : HasDerivAt (fun h : ℝ => G (t + h)) ((t + 0) * w (t + 0) * 1) 0 :=
    (hGd (t + 0)).comp_of_eq (0:ℝ) h1 (by simp)
  have hc : HasDerivAt (fun h : ℝ => 1 + (t + h) / l) (1 / l) 0 := by
    simpa using (h1.div_const l).const_add 1
  have := (hc.mul (hFa.sub hFb)).sub ((hGa.sub hGb).const_mul l⁻¹)
  refine this.congr_deriv ?_
  have e1 := hshift t
  simp only [Pi.sub_apply, add_zero, mul_one]
  rw [e1]
  field_simp
  ring

/-- Leibniz rule for `h ↦ ∫_0^l (1 - s/l) w(t + h + s) ds` with `w` continuous on a neighbourhood of
`[t, t + l]` only. -/
theorem comm_leibniz_local (w : ℝ → ℝ) (t l δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hw : ContinuousOn w (Set.Ioo (t - δ) (t + l + δ))) :
    HasDerivAt (fun h : ℝ => ∫ s in (0:ℝ)..l, (1 - s / l) * w (t + h + s))
      (-w t + l⁻¹ * ∫ s in (0:ℝ)..l, w (t + s)) 0 := by
  have hab : t - δ / 2 ≤ t + l + δ / 2 := by linarith
  set wt : ℝ → ℝ := fun x => w (Set.projIcc (t - δ / 2) (t + l + δ / 2) hab x) with hwt
  have hsub : Set.Icc (t - δ / 2) (t + l + δ / 2) ⊆ Set.Ioo (t - δ) (t + l + δ) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hwtc : Continuous wt := by
    have h1 : ContinuousOn w (Set.Icc (t - δ / 2) (t + l + δ / 2)) := hw.mono hsub
    have h2 : Continuous (fun x : ℝ => ((Set.projIcc (t - δ / 2) (t + l + δ / 2) hab x : Set.Icc _ _) : ℝ)) :=
      continuous_subtypeVal.comp (continuous_projIcc)
    exact h1.comp_continuous h2 (fun x => (Set.projIcc _ _ hab x).2)
  have hwe : ∀ x ∈ Set.Icc (t - δ / 2) (t + l + δ / 2), wt x = w x := fun x hx => by
    simp only [hwt, Set.projIcc_of_mem hab hx]
  have hmain := comm_leibniz_cont wt hwtc t l hl
  have ht : wt t = w t := hwe t ⟨by linarith, by linarith⟩
  have hint : ∫ s in (0:ℝ)..l, wt (t + s) = ∫ s in (0:ℝ)..l, w (t + s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl.le] at hs
    exact hwe _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [ht, hint] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  have : ∀ᶠ h in nhds (0:ℝ), |h| < δ / 2 := by
    have : IsOpen {h : ℝ | |h| < δ / 2} := isOpen_lt (by fun_prop) continuous_const
    exact this.mem_nhds (by simp [hδ])
  filter_upwards [this] with h hh
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hl.le] at hs
  have := hwe (t + h + s) ⟨by linarith [hs.1, (abs_lt.1 hh).1], by linarith [hs.2, (abs_lt.1 hh).2]⟩
  simp only [this]

/-- `K^τ` of the environment is odd. -/
theorem PairEnv.comm_Ktau_neg (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (x : Pos) : e.Ktau N (-x) = -e.Ktau N x := by
  unfold PairEnv.Ktau PairEnv.Kcut kernelCut
  rw [norm_neg, hK.odd x, smul_neg]

/-- `P^l` of the environment is symmetric (`K_ε` odd). -/
theorem PairEnv.comm_primP_symm (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (l t : ℝ) (a b : Phase) : e.primP N l t a b = e.primP N l t b a := by
  unfold PairEnv.primP AvgCtx.primPQ
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [AvgCtx.Ukernel]
  rw [UQ_symm_odd _ _ _ (e.comm_Ktau_neg hK N)]

/-- **Translation of the time integral** (rev3 L1119-1120, "translating the integral gives";
B.4.12): along the characteristics, `h ↦ P^l(t + h, φ_{t+h,t} z, φ_{t+h,t} z')` has derivative
`-U_t(z, z')/N + B^l(t, z, z')` at `h = 0`, if `u ↦ U_u(φ_{u,t} z, φ_{u,t} z')` is continuous on a
neighbourhood of `[t, t + l]`. -/
theorem PairEnv.comm_primP_leibniz (e : PairEnv) (N : ℕ) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (l : ℝ) (hl : 0 < l) (t : ℝ) (z z' : Phase)
    (hU : ∃ δ > 0, ContinuousOn
      (fun u => e.ctx.Ukernel (e.Ktau N) u (e.φ u t z) (e.φ u t z'))
      (Set.Ioo (t - δ) (t + l + δ))) :
    HasDerivAt (fun h => e.primP N l (t + h) (e.φ (t + h) t z) (e.φ (t + h) t z'))
      (-(e.ctx.Ukernel (e.Ktau N) t z z') / N + e.primB N l t z z') 0 := by
  obtain ⟨δ, hδ, hw⟩ := hU
  set w : ℝ → ℝ := fun u => e.ctx.Ukernel (e.Ktau N) u (e.φ u t z) (e.φ u t z') with hwdef
  have hfun : (fun h => e.primP N l (t + h) (e.φ (t + h) t z) (e.φ (t + h) t z')) =
      fun h => (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (1 - s / l) * w (t + h + s) := by
    funext h
    unfold PairEnv.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [AvgCtx.pathAt, hwdef]
    show (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + h + s)
        (e.φ (t + h + s) (t + h) (e.φ (t + h) t z)) (e.φ (t + h + s) (t + h) (e.φ (t + h) t z'))
      = (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + h + s) (e.φ (t + h + s) t z)
        (e.φ (t + h + s) t z')
    rw [IsVlasovCharacteristic.comp_aux hsol hchar, IsVlasovCharacteristic.comp_aux hsol hchar]
  rw [hfun]
  have hL := (comm_leibniz_local w t l δ hl hδ hw).const_mul (N : ℝ)⁻¹
  refine hL.congr_deriv ?_
  have h0 : w t = e.ctx.Ukernel (e.Ktau N) t z z' := by
    simp only [hwdef, hchar.self]
  have hB : e.primB N l t z z' = ((N : ℝ) * l)⁻¹ * ∫ s in (0 : ℝ)..l, w (t + s) := rfl
  rw [h0, hB]
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · field_simp

/-! ### Slices of a function of `(t, z, z')` -/

/-- Partial derivative in the velocity of the first phase point. -/
theorem comm_slice_v1 {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase × Phase → β) (t : ℝ) (x v : Pos) (z' : Phase)
    (hF : DifferentiableAt ℝ F (t, (x, v), z')) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (x, u), z')) v w =
      fderiv ℝ F (t, (x, v), z') (0, (0, w), 0) := by
  have hι : HasFDerivAt (fun u : Pos => (t, ((x, u), z')))
      ((0 : Pos →L[ℝ] ℝ).prod
        (((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod 0)) v :=
    (hasFDerivAt_const t v).prodMk
      (((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)).prodMk (hasFDerivAt_const z' v))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, (x, u), z')) = F ∘ (fun u : Pos => (t, ((x, u), z'))) from rfl,
    this]
  simp

/-- Partial derivative in the position of the first phase point. -/
theorem comm_slice_x1 {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase × Phase → β) (t : ℝ) (x v : Pos) (z' : Phase)
    (hF : DifferentiableAt ℝ F (t, (x, v), z')) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (u, v), z')) x w =
      fderiv ℝ F (t, (x, v), z') (0, (w, 0), 0) := by
  have hι : HasFDerivAt (fun u : Pos => (t, ((u, v), z')))
      ((0 : Pos →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)).prod 0)) x :=
    (hasFDerivAt_const t x).prodMk
      (((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)).prodMk (hasFDerivAt_const z' x))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, (u, v), z')) = F ∘ (fun u : Pos => (t, ((u, v), z'))) from rfl,
    this]
  simp

/-- Partial derivative in the velocity of the second phase point. -/
theorem comm_slice_v2 {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase × Phase → β) (t : ℝ) (z : Phase) (x v : Pos)
    (hF : DifferentiableAt ℝ F (t, z, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, z, (x, u))) v w =
      fderiv ℝ F (t, z, (x, v)) (0, 0, (0, w)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (z, (x, u))))
      ((0 : Pos →L[ℝ] ℝ).prod
        ((0 : Pos →L[ℝ] Phase).prod
          ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))) v :=
    (hasFDerivAt_const t v).prodMk
      ((hasFDerivAt_const z v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, z, (x, u))) = F ∘ (fun u : Pos => (t, (z, (x, u)))) from rfl,
    this]
  simp

/-- Partial derivative in the position of the second phase point. -/
theorem comm_slice_x2 {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase × Phase → β) (t : ℝ) (z : Phase) (x v : Pos)
    (hF : DifferentiableAt ℝ F (t, z, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, z, (u, v))) x w =
      fderiv ℝ F (t, z, (x, v)) (0, 0, (w, 0)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (z, (u, v))))
      ((0 : Pos →L[ℝ] ℝ).prod
        ((0 : Pos →L[ℝ] Phase).prod
          ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)))) x :=
    (hasFDerivAt_const t x).prodMk
      ((hasFDerivAt_const z x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, z, (u, v))) = F ∘ (fun u : Pos => (t, (z, (u, v)))) from rfl,
    this]
  simp

end CoulombCutoff
