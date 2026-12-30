module

public import RieszChaos.ProofsB.SoftReverse.SdgGrad
public import RieszChaos.ProofsB.SoftReverse.SdgGradB
public import RieszChaos.ProofsB.SoftReverse.SdgGradC
public import RieszChaos.ProofsB.SoftReverse.SdgBeta

/-! # Pointwise bound of the first-mark derivative of the two-point kernel (prefix `sds2_`)

For `t ≤ t'` in `[0,T]`, the first-mark derivative of `O.P t t'` is bounded pointwise by a constant
times `t' - t`. This is the Volterra identity of `sdg_grad_formula` read pointwise: the three
integrands are bounded (`sdg_V1_bd`, `sdg_smul_int_bd`), and the bound is integrated in time with
`sdg_time_int`. Only qualitative constants are needed (they depend on the data). -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

set_option maxHeartbeats 800000 in
/-- **Pointwise first-mark derivative bound.** `‖D₁ P_{t,t'}(z,z')‖ ≤ M (t' - t)`, with `M` independent
of `t, t', z, z'`. -/
theorem sds2_D1_pt {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, t ≤ t' →
      ∀ z z' : Phase, ‖fderiv ℝ (fun a => O.P t t' a z') z‖ ≤ M * (t' - t) := by
  obtain ⟨Cd, hCd0, hdiff⟩ := sdk_W_diff C
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  obtain ⟨LP, hLP⟩ := sdg_P_dbd hD O
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hd : 0 < d := hD.d_pos
  have hT : 0 < T := hD.T_pos
  have hmem : ∀ u, sdgClamp T u ∈ softTimeInterval T := sdgClamp_mem hT
  set DW : ℝ := Cd * (d ^ (-(3 : ℝ)) + 1) with hDWdef
  set DP : ℝ := max LP 0 with hDPdef
  have hDP0 : 0 ≤ DP := le_max_right _ _
  have hDW0 : 0 ≤ DW := by
    rw [hDWdef]
    exact mul_nonneg hCd0 (by have := Real.rpow_nonneg hd.le (-(3 : ℝ)); linarith)
  have hCW2 : 0 ≤ CW / d ^ 2 := div_nonneg hCW0 (sq_nonneg d)
  have hj : ∀ u a b, ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ (sdgClamp T u) q.1 q.2) (a, b)‖
      ≤ DW := by
    intro u a b
    refine ((hdiff d T χ g Φ hD _ (hmem u)).2 a b).trans ?_
    have hE : sdyE 3 d (sdyX Φ (sdgClamp T u) a b) ≤ d ^ (-(3 : ℝ)) :=
      (le_abs_self _).trans (sdt_E_abs (by norm_num) hd _)
    exact mul_le_mul_of_nonneg_left (by linarith) hCd0
  have hW : SdgKer (fun u => sdyW χ d g Φ (sdgClamp T u)) (CW / d ^ 2) DW :=
    { cont := sdg_comp_W hD (sdgClamp T) (sdgClamp_cont T) hmem
      c1 := fun u => (hdiff d T χ g Φ hD _ (hmem u)).1
      bd := fun u a b => (hCW d T χ g Φ hD _ (hmem u) a b).2
      bd1 := fun u a b => ((sdg_D_le _ (hdiff d T χ g Φ hD _ (hmem u)).1 a b).1).trans (hj u a b)
      bd2 := fun u a b => ((sdg_D_le _ (hdiff d T χ g Φ hD _ (hmem u)).1 a b).2).trans (hj u a b) }
  refine ⟨2 * DW + |C₁ / d| * DW + CW / d ^ 2 * DP, ?_, ?_⟩
  · have h1 : 0 ≤ |C₁ / d| * DW := mul_nonneg (abs_nonneg _) hDW0
    have h2 : 0 ≤ CW / d ^ 2 * DP := mul_nonneg hCW2 hDP0
    linarith
  intro t ht t' ht' htt' z z'
  have hPj : ∀ u a b, ‖fderiv ℝ (fun q : Phase × Phase => O.P (sdgClamp T u) t' q.1 q.2) (a, b)‖
      ≤ DP := fun u a b => (hLP _ (hmem u) t' ht' a b).trans (le_max_left _ _)
  have hP : SdgKer (fun u => O.P (sdgClamp T u) t') (|C₁ / d|) DP :=
    { cont := sdg_P_clamp_cont O (sdgClamp T) (sdgClamp_cont T) hmem t' ht'
      c1 := fun u => O.P_C1 _ (hmem u) t' ht'
      bd := fun u a b => (O.P_sup _ (hmem u) t' ht' a b).trans (le_abs_self _)
      bd1 := fun u a b => ((sdg_D_le _ (O.P_C1 _ (hmem u) t' ht') a b).1).trans (hPj u a b)
      bd2 := fun u a b => ((sdg_D_le _ (O.P_C1 _ (hmem u) t' ht') a b).2).trans (hPj u a b) }
  have hvol : ∀ z1 z2 : Phase, O.P t t' z1 z2 = ∫ u in t..t', ((sdyW χ d g Φ (sdgClamp T u) z1 z2
      + sdyW χ d g Φ (sdgClamp T u) z2 z1)
      - ∫ w, (sdyW χ d g Φ (sdgClamp T u) w z1 * O.P (sdgClamp T u) t' w z2
        + O.P (sdgClamp T u) t' z1 w * sdyW χ d g Φ (sdgClamp T u) w z2) ∂(vlasovMeasure g 0)) := by
    intro z1 z2
    rw [O.P_volterra t ht t' ht' z1 z2]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htt'] at hu
    have hcl : sdgClamp T u = u := sdgClamp_eq ⟨ht.1.trans hu.1, hu.2.trans ht'.2⟩
    simp only [hcl]
  have key := sdg_grad_formula (μ := vlasovMeasure g 0) hW hP htt' (P0 := O.P t t') hvol z z'
  -- the three integrands are bounded pointwise
  have hV1 := sdg_time_int (sdg_V1_meas hW) (M := 2 * DW) (fun q => sdg_V1_bd hW q) htt'
  have hV2b : ∀ q : ℝ × Phase × Phase,
      ‖sdgV2 (vlasovMeasure g 0) (fun u => sdyW χ d g Φ (sdgClamp T u))
        (fun u => O.P (sdgClamp T u) t') q‖ ≤ |C₁ / d| * DW := fun q =>
    sdg_smul_int_bd (μ := vlasovMeasure g 0) (c := fun w => O.P (sdgClamp T q.1) t' w q.2.2)
      (V := fun w => sdx_D2 (fun a b => sdyW χ d g Φ (sdgClamp T q.1) a b) w q.2.1)
      (fun w => (O.P_sup _ (hmem q.1) t' ht' w q.2.2).trans (le_abs_self _))
      (fun w => hW.bd2 q.1 w q.2.1)
  have hV3b : ∀ q : ℝ × Phase × Phase,
      ‖sdgV3 (vlasovMeasure g 0) (fun u => sdyW χ d g Φ (sdgClamp T u))
        (fun u => O.P (sdgClamp T u) t') q‖ ≤ CW / d ^ 2 * DP := fun q =>
    sdg_smul_int_bd (μ := vlasovMeasure g 0) (c := fun w => sdyW χ d g Φ (sdgClamp T q.1) w q.2.2)
      (V := fun w => sdx_D1 (O.P (sdgClamp T q.1) t') q.2.1 w)
      (fun w => hW.bd q.1 w q.2.2)
      (fun w => ((sdg_D_le _ (O.P_C1 _ (hmem q.1) t' ht') q.2.1 w).1).trans (hPj q.1 q.2.1 w))
  have hV2 := sdg_time_int (sdg_V2_meas (μ := vlasovMeasure g 0) hW hP) (M := |C₁ / d| * DW)
    hV2b htt'
  have hV3 := sdg_time_int (sdg_V3_meas (μ := vlasovMeasure g 0) hW hP) (M := CW / d ^ 2 * DP)
    hV3b htt'
  rw [key]
  have tri : ∀ a b c : Phase →L[ℝ] ℝ, ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := fun a b c =>
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine (tri _ _ _).trans ?_
  have e1 := hV1.2 z z'
  have e2 := hV2.2 z z'
  have e3 := hV3.2 z z'
  have hΔ : 0 ≤ t' - t := sub_nonneg.mpr htt'
  have hexp : (2 * DW + |C₁ / d| * DW + CW / d ^ 2 * DP) * (t' - t)
      = 2 * DW * (t' - t) + |C₁ / d| * DW * (t' - t) + CW / d ^ 2 * DP * (t' - t) := by ring
  rw [hexp]
  linarith

end RieszChaos.ProofsB
