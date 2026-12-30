module

public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.Proofs.RegKernel1
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set RieszChaos.Proofs
open scoped BigOperators Topology

private theorem mthree_kernel_scale {α : ℝ} {χ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    shellRieszKernel α χ r =
      fun x : Pos => r ^ (-α) • shellRieszKernel α χ 1 (r⁻¹ • x) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, shellRieszKernel, rieszKernel_zero]
  have hi : 0 < r⁻¹ := inv_pos.mpr hr
  have hx' : r⁻¹ • x ≠ 0 := smul_ne_zero hi.ne' hx
  have hn : ‖r⁻¹ • x‖ = ‖x‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, div_eq_mul_inv, mul_comm]
  have hp : r ^ (-α) * r⁻¹ ^ (-(1 + α)) * r⁻¹ = 1 := by
    rw [Real.rpow_neg_eq_inv_rpow r⁻¹ (1 + α), inv_inv, ← Real.rpow_neg_one r,
      ← Real.rpow_add hr, ← Real.rpow_add hr]
    rw [show -α + (1 + α) + (-1) = 0 by ring, Real.rpow_zero]
  have hk : rieszKernel α x = r ^ (-α) • rieszKernel α (r⁻¹ • x) := by
    rw [rieszKernel_of_ne_zero α hx, rieszKernel_of_ne_zero α hx', norm_smul,
      Real.norm_eq_abs, abs_of_pos hi, Real.mul_rpow hi.le (norm_nonneg x)]
    simp only [smul_smul]
    congr 1
    calc
      _ = (r ^ (-α) * r⁻¹ ^ (-(1 + α)) * r⁻¹) * ‖x‖ ^ (-(1 + α)) := by
        rw [hp, one_mul]
      _ = _ := by ring
  simp only [shellRieszKernel, hr, zero_lt_one, ite_true, hn, div_one]
  rw [show 2 * (‖x‖ / r) = 2 * ‖x‖ / r by ring]
  nth_rw 1 [hk]
  exact smul_comm _ _ _

/-- At any positive radius the shell kernel is smooth, including at the origin. -/
theorem mthree_kernel_smooth {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : 0 < r) : ContDiff ℝ (⊤ : ℕ∞) (shellRieszKernel α χ r) := by
  rw [show shellRieszKernel α χ r = fun x =>
    regularisedKernel α χ (r / 2) x - regularisedKernel α χ r x from
      funext (msh_shellRieszKernel_eq_sub α χ r)]
  suffices hs : ∀ R : ℝ, 0 < R → ContDiff ℝ (⊤ : ℕ∞) (regularisedKernel α χ R) by
    exact (hs (r / 2) (by positivity)).sub (hs r hr)
  intro R hR
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ‖x‖ < R
  · refine (contDiffAt_const (c := (0 : Pos))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact rk_regKernel_eq_zero_of_norm_le hχ hR hy.le
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (by simpa using hR)
    have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx0
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => χ (‖y‖ / R)) x :=
      (hχ.contDiffOn.contDiffAt (Ici_mem_nhds (div_pos (norm_pos_iff.2 hx0) hR))).comp x
        (hn.div_const R)
    have hk : ContDiffAt ℝ (⊤ : ℕ∞) (rieszKernel α) x := by
      refine ((hn.rpow_const_of_ne (p := -(1 + α)) (norm_ne_zero_iff.mpr hx0)).smul
        contDiffAt_id).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      exact rieszKernel_of_ne_zero α hy
    exact ((contDiffAt_const.sub hc).smul hk).congr_of_eventuallyEq
      (Eventually.of_forall (regularisedKernel_of_pos hR))

/-- Shell kernel derivatives vanish on the open exterior of the shell. -/
theorem mthree_kernel_jet_zero {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : 0 < r) (m : ℕ) {x : Pos} (hx : 2 * r < ‖x‖) :
    iteratedFDeriv ℝ m (shellRieszKernel α χ r) x = 0 := by
  have hn : shellRieszKernel α χ r =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y
      (hy : 2 * r < ‖y‖)
    rw [msh_shellRieszKernel_eq_sub,
      rk_regKernel_eq_riesz_of_two_mul_le hχ (show 0 < r / 2 by positivity) (by linarith),
      rk_regKernel_eq_riesz_of_two_mul_le hχ hr hy.le, sub_self]
  rw [(hn.iteratedFDeriv ℝ m).eq_of_nhds]
  exact congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := Pos) (F := Pos) (n := m)) x

/-- The order-`m` derivative costs `m` inverse powers of the shell radius. -/
theorem mthree_kernel_jet_bounds {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ m : ℕ, m ≤ n → ∀ x : Pos,
      ‖iteratedFDeriv ℝ m (shellRieszKernel α χ r) x‖ ≤
        C * r ^ (-α - (m : ℝ)) * (if ‖x‖ ≤ 2 * r then 1 else 0) := by
  let K := shellRieszKernel α χ 1
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := mthree_kernel_smooth hχ zero_lt_one
  have hbound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, ‖iteratedFDeriv ℝ m K x‖ ≤ C := by
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn
      (hK.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
    refine ⟨max A 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ 2
    · exact (hA x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ m K x = 0 :=
        mthree_kernel_jet_zero hχ zero_lt_one m (by simpa using lt_of_not_ge hx)
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose B hB hBK using hbound
  let C := ∑ i ∈ Finset.range (n + 1), B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB i
  refine ⟨C, hC, fun r hr m hm x => ?_⟩
  by_cases hx : ‖x‖ ≤ 2 * r
  · have hCm : B m ≤ C :=
      Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    have hKm : ContDiff ℝ m K := hK.of_le (by simp)
    have hscaled : ContDiff ℝ m (fun z : Pos => K (r⁻¹ • z)) :=
      hKm.comp ((r⁻¹ • ContinuousLinearMap.id ℝ Pos).contDiff)
    rw [ite_eq_left hx, mul_one, mthree_kernel_scale hr,
      iteratedFDeriv_const_smul_apply' hscaled.contDiffAt]
    change ‖r ^ (-α) • iteratedFDeriv ℝ m (fun z => K (r⁻¹ • z)) x‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul r⁻¹ hKm, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _)]
    calc
      _ ≤ r ^ (-α) * (r⁻¹ ^ m * C) := by gcongr; exact (hBK m _).trans hCm
      _ = _ := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, sub_eq_add_neg,
          Real.rpow_add hr]
        ring
  · rw [mthree_kernel_jet_zero hχ hr m (lt_of_not_ge hx), norm_zero, ite_eq_right hx, mul_zero]

theorem mthree_kernel_jets {α : ℝ} (_hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ContDiff ℝ 4 (shellRieszKernel α χ r) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszKernel α χ r) x‖ ≤
          C * r ^ (-α - (m : ℝ)) * (if ‖x‖ ≤ 2 * r then 1 else 0) := by
  obtain ⟨C, _, hC⟩ := mthree_kernel_jet_bounds (α := α) hχ 3
  exact ⟨C, fun r hr => ⟨(mthree_kernel_smooth hχ hr).of_le (by simp), hC r hr⟩⟩

end RieszChaos.ProofsB
