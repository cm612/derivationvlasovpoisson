module
public import RepulsiveChaos.Stress.Rest.Removable.BumpDecay
public import RepulsiveChaos.Stress.Rest.Removable.Defs
public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Removable work: the bump along a trajectory (blueprint `R5`, free-flow identity).

`positiveBump (freeCoordinate Tn t z - c)` along a trajectory `(x, v)` with `ẋ = v`, `v̇ = A` has time derivative equal to the
velocity-direction derivative `A` (the transport terms `∂_t + v·∂_x` cancel). Also `|∇ positiveBump w| ≤ 2 positiveBump w`,
so the bump packing bounds the velocity gradient of the majorant. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- `positiveBump` is smooth. -/
theorem positiveBump_contDiff : ContDiff ℝ 3 positiveBump := by
  have h : positiveBump = fun u => Real.exp (-Real.sqrt (1 + sqQ u)) := funext positiveBump_eq
  rw [h]
  have h1 : ContDiff ℝ 3 (fun u => 1 + sqQ u) := contDiff_const.add sqQ_contDiff
  have h2 : ContDiff ℝ 3 (fun u => Real.sqrt (1 + sqQ u)) :=
    h1.sqrt (fun u => (by linarith [sqQ_nonneg u] : (0:ℝ) < 1 + sqQ u).ne')
  exact Real.contDiff_exp.comp h2.neg

/-- `|∇ positiveBump (w) h| ≤ 2 · positiveBump (w) · ‖h‖`. -/
theorem positiveBump_fderiv_le (w h : Phase) :
    |fderiv ℝ positiveBump w h| ≤ 2 * positiveBump w * ‖h‖ := by
  have hsq : HasFDerivAt sqQ (fderiv ℝ sqQ w) w :=
    ((sqQ_contDiff.differentiable (by norm_num)) w).hasFDerivAt
  have hs : HasFDerivAt (fun u => 1 + sqQ u) (fderiv ℝ sqQ w) w := hsq.const_add 1
  have hpos : (1 + sqQ w) ≠ 0 := (by linarith [sqQ_nonneg w] : (0:ℝ) < 1 + sqQ w).ne'
  have hsqrt := hs.sqrt hpos
  have hexp := hsqrt.neg.exp
  have hP : positiveBump = fun u => Real.exp (-Real.sqrt (1 + sqQ u)) := funext positiveBump_eq
  have hHas : HasFDerivAt positiveBump
      (Real.exp (-Real.sqrt (1 + sqQ w)) • -((1 / (2 * Real.sqrt (1 + sqQ w))) • fderiv ℝ sqQ w)) w := by
    rw [hP]; exact hexp
  rw [hHas.fderiv]
  -- bound on the derivative of `sqQ`
  have hDsq : |fderiv ℝ sqQ w h| ≤ 4 * ‖w‖ * ‖h‖ := by
    have h1 : ‖fderiv ℝ sqQ w‖ ≤ 2 * ‖w.1‖ + 2 * ‖w.2‖ := by
      have := sqQ_iter1 w
      rwa [norm_iteratedFDeriv_one] at this
    have h2 : |fderiv ℝ sqQ w h| ≤ ‖fderiv ℝ sqQ w‖ * ‖h‖ := by
      rw [← Real.norm_eq_abs]
      exact (fderiv ℝ sqQ w).le_opNorm h |>.trans_eq (by ring)
    have h3 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
    have h4 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
    have h5 : 0 ≤ ‖h‖ := norm_nonneg _
    nlinarith [norm_nonneg w.1, norm_nonneg w.2]
  -- `‖w‖ ≤ sqrt(1 + sqQ w)`
  have hsw : ‖w‖ ≤ Real.sqrt (1 + sqQ w) := by
    have hsq2 : ‖w‖ ^ 2 ≤ 1 + sqQ w := by
      have hn : ‖w‖ = max ‖w.1‖ ‖w.2‖ := Prod.norm_def w
      rw [hn, sqQ]
      rcases le_total ‖w.1‖ ‖w.2‖ with hle | hle
      · rw [max_eq_right hle]; nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
      · rw [max_eq_left hle]; nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
    calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 + sqQ w) := Real.sqrt_le_sqrt hsq2
  have hspos : 0 < Real.sqrt (1 + sqQ w) := Real.sqrt_pos.2 (by linarith [sqQ_nonneg w])
  have hE : 0 ≤ Real.exp (-Real.sqrt (1 + sqQ w)) := (Real.exp_pos _).le
  show |(Real.exp (-Real.sqrt (1 + sqQ w)) • -((1 / (2 * Real.sqrt (1 + sqQ w))) • fderiv ℝ sqQ w)) h| ≤
      2 * positiveBump w * ‖h‖
  rw [positiveBump_eq w]
  show |Real.exp (-Real.sqrt (1 + sqQ w)) * -((1 / (2 * Real.sqrt (1 + sqQ w))) * fderiv ℝ sqQ w h)| ≤
      2 * Real.exp (-Real.sqrt (1 + sqQ w)) * ‖h‖
  have hkey : |-(1 / (2 * Real.sqrt (1 + sqQ w)) * fderiv ℝ sqQ w h)| ≤
      2 * ‖h‖ * (‖w‖ / Real.sqrt (1 + sqQ w)) := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.sqrt (1 + sqQ w)))]
    have : 1 / (2 * Real.sqrt (1 + sqQ w)) * |fderiv ℝ sqQ w h| ≤
        1 / (2 * Real.sqrt (1 + sqQ w)) * (4 * ‖w‖ * ‖h‖) :=
      mul_le_mul_of_nonneg_left hDsq (by positivity)
    have e : 1 / (2 * Real.sqrt (1 + sqQ w)) * (4 * ‖w‖ * ‖h‖) = 2 * ‖h‖ * (‖w‖ / Real.sqrt (1 + sqQ w)) := by
      field_simp
      ring
    linarith
  have hratio : ‖w‖ / Real.sqrt (1 + sqQ w) ≤ 1 := (div_le_one hspos).2 hsw
  have hh : 0 ≤ ‖h‖ := norm_nonneg _
  calc |Real.exp (-Real.sqrt (1 + sqQ w)) * -(1 / (2 * Real.sqrt (1 + sqQ w)) * fderiv ℝ sqQ w h)|
      = Real.exp (-Real.sqrt (1 + sqQ w)) * |-(1 / (2 * Real.sqrt (1 + sqQ w)) * fderiv ℝ sqQ w h)| := by
        rw [abs_mul, abs_of_nonneg hE]
    _ ≤ Real.exp (-Real.sqrt (1 + sqQ w)) * (2 * ‖h‖ * (‖w‖ / Real.sqrt (1 + sqQ w))) :=
        mul_le_mul_of_nonneg_left hkey hE
    _ ≤ Real.exp (-Real.sqrt (1 + sqQ w)) * (2 * ‖h‖ * 1) := by
        apply mul_le_mul_of_nonneg_left _ hE
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * Real.exp (-Real.sqrt (1 + sqQ w)) * ‖h‖ := by ring

/-- Free-flow identity: along `ẋ = v`, `v̇ = A` the time derivative of the bump equals the velocity-gradient
pairing `fderiv` in the velocity direction `A`. -/
theorem bumpTime_traj_hasDerivAt (Tn : ℝ) (c : Phase) (t : ℝ) (x v : ℝ → Pos) (A : Pos)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v A t) :
    HasDerivAt (fun s => positiveBump (freeCoordinate Tn s (x s, v s) - c))
      (fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (x t, u) - c)) (v t) A) t := by
  -- derivative of the trajectory of the free coordinate
  have h1 : HasDerivAt (fun s : ℝ => s • v s) (t • A + (1:ℝ) • v t) t :=
    (hasDerivAt_id' t).smul hv
  have h2 : HasDerivAt (fun s => x s - s • v s) (v t - (t • A + (1:ℝ) • v t)) t := hx.sub h1
  have h3 : HasDerivAt (fun s => (Tn⁻¹ • (x s - s • v s) - c.1, v s - c.2))
      (Tn⁻¹ • (v t - (t • A + (1:ℝ) • v t)), A) t :=
    ((h2.const_smul Tn⁻¹).sub_const c.1).prodMk (hv.sub_const c.2)
  have hfun : (fun s => freeCoordinate Tn s (x s, v s) - c) =
      fun s => (Tn⁻¹ • (x s - s • v s) - c.1, v s - c.2) := by
    funext s
    ext <;> simp [freeCoordinate]
  rw [show (fun s => positiveBump (freeCoordinate Tn s (x s, v s) - c)) =
      positiveBump ∘ (fun s => freeCoordinate Tn s (x s, v s) - c) from rfl, hfun]
  have hQ := (positiveBump_contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h3
  convert hQ using 1
  set Mt : Pos →L[ℝ] Phase :=
    ((-(Tn⁻¹ * t)) • ContinuousLinearMap.id ℝ Pos).prod (ContinuousLinearMap.id ℝ Pos) with hMt
  have hL : (fun u : Pos => freeCoordinate Tn t (x t, u) - c) =
      fun u => (Tn⁻¹ • x t - c.1, -c.2) + Mt u := by
    funext u
    ext
    · simp [freeCoordinate, hMt, smul_sub, smul_smul]
      module
    · simp [freeCoordinate, hMt]
      abel
  have hLd : HasFDerivAt (fun u : Pos => freeCoordinate Tn t (x t, u) - c) Mt (v t) := by
    rw [hL]
    exact Mt.hasFDerivAt.const_add _
  have hLc : HasFDerivAt (fun u : Pos => positiveBump (freeCoordinate Tn t (x t, u) - c))
      ((fderiv ℝ positiveBump (freeCoordinate Tn t (x t, v t) - c)).comp Mt) (v t) :=
    (positiveBump_contDiff.differentiable (by norm_num) _).hasFDerivAt.comp (v t) hLd
  rw [hLc.fderiv, ContinuousLinearMap.comp_apply]
  have hpt : freeCoordinate Tn t (x t, v t) - c =
      (Tn⁻¹ • (x t - t • v t) - c.1, v t - c.2) := by
    ext <;> simp [freeCoordinate]
  have hMA : Mt A = (Tn⁻¹ • (v t - (t • A + (1:ℝ) • v t)), A) := by
    have e : v t - (t • A + (1:ℝ) • v t) = -(t • A) := by rw [one_smul]; abel
    rw [e, smul_neg, smul_smul]
    ext
    · simp [hMt, neg_smul]
    · simp [hMt]
  rw [hpt, hMA]

end RepulsiveChaos
end
