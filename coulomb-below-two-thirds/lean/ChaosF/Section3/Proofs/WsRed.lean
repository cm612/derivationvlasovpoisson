module

public import ChaosF.Section3.Proofs.WsDefs

/-! # Part F, `sel:signed`: the pointwise estimate for the reduction of `𝒵_v` to `H_g` (prefix `ws_`)

Derivative identities (chain rule), a Lipschitz bound for `H_g` in the velocity from the third
derivative, and the pointwise bound `|(A_g(v₁) - A_g(v₀)) F - ψ(w/U) H_g(v₀) w F| ≤ 10 C_g |F| |w| min(1,|w|/U)`
with `w = v₁ - v₀`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

/-- Evaluation of a difference of continuous linear maps (definitional). -/
theorem ws_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A B : E →L[ℝ] F) (x : E) : (A - B) x = A x - B x := rfl

/-- Evaluation of a difference of bilinear maps (definitional). -/
theorem ws_sub_apply2 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (A B : E →L[ℝ] F →L[ℝ] G) (x : E) (y : F) :
    (A - B) x y = A x y - B x y := rfl

/-- The switch `smoothSwitch` takes values in `[0,1]` (direct proof from the definition). -/
theorem ws_smooth_mem (r : ℝ) : 0 ≤ smoothSwitch r ∧ smoothSwitch r ≤ 1 := by
  unfold smoothSwitch
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h3 := Real.exp_pos (-r⁻¹)
    have h4 := Real.exp_pos (-(1 - r)⁻¹)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith

/-- `stressPsi = 1` on `‖w‖ ≤ 10`. -/
theorem ws_psi_eq_one {w : Pos} (hw : ‖w‖ ≤ 10) : stressPsi w = 1 := by
  unfold stressPsi smoothSwitch
  rw [if_pos (by linarith)]
  ring

/-- Chain rule for the velocity derivative of `v ↦ g (x,v)`. -/
theorem ws_fderiv_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Pos × Pos → E}
    (hg : Differentiable ℝ g) (x v : Pos) :
    fderiv ℝ (fun v => g (x, v)) v = (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have h1 : HasFDerivAt (fun v : Pos => (x, v)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  exact ((hg (x, v)).hasFDerivAt.comp v h1).fderiv

/-- The second velocity derivative of `g (x,·)` as the second derivative of `g`. -/
theorem ws_Hg_eq {g : Pos × Pos → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x v w F : Pos) :
    fderiv ℝ (fun v => fderiv ℝ (fun v => g (x, v)) v) v w F =
      fderiv ℝ (fderiv ℝ g) (x, v) (0, w) (0, F) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have e : (fun v => fderiv ℝ (fun v => g (x, v)) v) =
      fun v => (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
    funext fun v => ws_fderiv_path hd x v
  have hc : Differentiable ℝ (fun v : Pos => fderiv ℝ g (x, v)) := fun v =>
    (hdf (x, v)).comp v (by fun_prop)
  rw [e, fderiv_clm_comp (hc v) (differentiableAt_const _)]
  rw [ws_fderiv_path hdf x v]
  simp

/-- Lipschitz bound of the second derivative in terms of the third derivative on a convex set. -/
theorem ws_Hg_lip {φ : Pos → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {s : Set Pos} (hs : Convex ℝ s) {M : ℝ}
    (hM : ∀ p ∈ s, ‖iteratedFDeriv ℝ 3 φ p‖ ≤ M) {v v0 : Pos} (hv : v ∈ s) (hv0 : v0 ∈ s) (b c : Pos) :
    ‖(fderiv ℝ (fderiv ℝ φ) v - fderiv ℝ (fderiv ℝ φ) v0) b c‖ ≤ M * ‖v - v0‖ * ‖b‖ * ‖c‖ := by
  have hΦd : ∀ p, HasFDerivAt (iteratedFDeriv ℝ 2 φ) (fderiv ℝ (iteratedFDeriv ℝ 2 φ) p) p :=
    fun p => ((hφ.differentiable_iteratedFDeriv (by exact WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))) p).hasFDerivAt
  have hMVT := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := iteratedFDeriv ℝ 2 φ) (f' := fun p => fderiv ℝ (iteratedFDeriv ℝ 2 φ) p) (s := s)
    (fun p _ => (hΦd p).hasFDerivWithinAt)
    (fun p hp => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hM p hp) hs hv0 hv
  have e : (fderiv ℝ (fderiv ℝ φ) v - fderiv ℝ (fderiv ℝ φ) v0) b c =
      (iteratedFDeriv ℝ 2 φ v - iteratedFDeriv ℝ 2 φ v0) ![b, c] := by
    rw [ws_sub_apply2]
    simp [iteratedFDeriv_two_apply]
  rw [e]
  calc ‖(iteratedFDeriv ℝ 2 φ v - iteratedFDeriv ℝ 2 φ v0) ![b, c]‖
      ≤ ‖iteratedFDeriv ℝ 2 φ v - iteratedFDeriv ℝ 2 φ v0‖ * ∏ i, ‖(![b, c] : Fin 2 → Pos) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ (M * ‖v - v0‖) * ∏ i, ‖(![b, c] : Fin 2 → Pos) i‖ :=
        mul_le_mul_of_nonneg_right hMVT (Finset.prod_nonneg fun i _ => norm_nonneg _)
    _ = M * ‖v - v0‖ * ‖b‖ * ‖c‖ := by simp [Fin.prod_univ_two]; ring

/-- The pointwise estimate for one pair. -/
theorem ws_pt_bound (g : ℝ → Pos × Pos → ℝ) (u U Cg R : ℝ) (x v0 v1 F : Pos) (hU : 0 < U)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) (g u)) (hx : ‖x‖ ≤ R) (hv0 : ‖v0‖ ≤ R) (hv1 : ‖v1‖ ≤ R)
    (hH : ∀ v : Pos, ‖v‖ ≤ R → ‖Work.Hg g u x v‖ ≤ Cg)
    (hT : ∀ v : Pos, ‖v‖ ≤ R → ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg / U) :
    ‖(Work.Ag g u x v1 - Work.Ag g u x v0) F - stressPsi (U⁻¹ • (v1 - v0)) * Work.Hg g u x v0 (v1 - v0) F‖ ≤
      10 * Cg * ‖F‖ * ‖v1 - v0‖ * min 1 (‖v1 - v0‖ / U) := by
  set φ : Pos → ℝ := fun v => g u (x, v) with hφdef
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hsm.comp (contDiff_const.prodMk contDiff_id)
  have hAg : ∀ v, Work.Ag g u x v = fderiv ℝ φ v := fun v => rfl
  have hHg : ∀ v, Work.Hg g u x v = fderiv ℝ (fderiv ℝ φ) v := fun v => rfl
  simp only [hAg, hHg, ws_sub_apply]
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hCg : 0 ≤ Cg := le_trans (norm_nonneg (Work.Hg g u x 0)) (hH 0 (by simpa using hR))
  have hr0 : 0 ≤ ‖v1 - v0‖ := norm_nonneg _
  have hψ0 : 0 ≤ stressPsi (U⁻¹ • (v1 - v0)) := by
    have := (ws_smooth_mem (‖U⁻¹ • (v1 - v0)‖ - 10)).2
    unfold stressPsi
    linarith
  have hψ1 : stressPsi (U⁻¹ • (v1 - v0)) ≤ 1 := by
    have := (ws_smooth_mem (‖U⁻¹ • (v1 - v0)‖ - 10)).1
    unfold stressPsi
    linarith
  set s : Set Pos := Metric.closedBall v0 ‖v1 - v0‖ ∩ Metric.closedBall 0 R with hs_def
  have hs : Convex ℝ s := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have memS : ∀ v, v ∈ s ↔ ‖v - v0‖ ≤ ‖v1 - v0‖ ∧ ‖v‖ ≤ R := by
    intro v
    simp [hs_def, Metric.mem_closedBall, dist_eq_norm, mem_closedBall_zero_iff]
  have hv0s : v0 ∈ s := (memS v0).2 ⟨by simp, hv0⟩
  have hv1s : v1 ∈ s := (memS v1).2 ⟨le_rfl, hv1⟩
  -- derivative of `v ↦ fderiv φ v F`
  have hf_diff : ∀ v, HasFDerivAt (fun v => fderiv ℝ φ v F) ((fderiv ℝ (fderiv ℝ φ) v).flip F) v := by
    intro v
    have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) v) v :=
      (((hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)) v).hasFDerivAt
    have := hd.clm_apply (hasFDerivAt_const F v)
    simpa using this
  have hflip : ∀ v ∈ s, ‖(fderiv ℝ (fderiv ℝ φ) v).flip F‖ ≤ Cg * ‖F‖ := by
    intro v hv
    obtain ⟨-, hvR⟩ := (memS v).1 hv
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCg (norm_nonneg _)) (fun b => ?_)
    rw [ContinuousLinearMap.flip_apply]
    have hH1 : ‖fderiv ℝ (fderiv ℝ φ) v‖ ≤ Cg := hH v hvR
    calc ‖fderiv ℝ (fderiv ℝ φ) v b F‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) v b‖ * ‖F‖ :=
          (fderiv ℝ (fderiv ℝ φ) v b).le_opNorm F
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) v‖ * ‖b‖) * ‖F‖ := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ φ) v).le_opNorm b
      _ ≤ (Cg * ‖b‖) * ‖F‖ := by
          gcongr
      _ = Cg * ‖F‖ * ‖b‖ := by ring
  -- first order bound
  have h1 : ‖fderiv ℝ φ v1 F - fderiv ℝ φ v0 F‖ ≤ Cg * ‖F‖ * ‖v1 - v0‖ := by
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => fderiv ℝ φ v F) (f' := fun v => (fderiv ℝ (fderiv ℝ φ) v).flip F) (s := s)
      (fun v _ => (hf_diff v).hasFDerivWithinAt) (fun v hv => hflip v hv) hs hv0s hv1s
    simpa using this
  -- second order bound
  have hB : ∀ v, HasFDerivAt (fun v => (fderiv ℝ (fderiv ℝ φ) v0).flip F (v - v0))
      ((fderiv ℝ (fderiv ℝ φ) v0).flip F) v := fun v => by
    have h := ((fderiv ℝ (fderiv ℝ φ) v0).flip F).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const v0)
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hsec : ∀ v ∈ s, ‖(fderiv ℝ (fderiv ℝ φ) v).flip F - (fderiv ℝ (fderiv ℝ φ) v0).flip F‖ ≤
      Cg / U * ‖v1 - v0‖ * ‖F‖ := by
    intro v hv
    obtain ⟨hvr, -⟩ := (memS v).1 hv
    have hCU : 0 ≤ Cg / U := div_nonneg hCg hU.le
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hCU hr0) (norm_nonneg _)) (fun b => ?_)
    have key := ws_Hg_lip hφ hs (M := Cg / U) (fun p hp => hT p ((memS p).1 hp).2) hv hv0s b F
    have e : ((fderiv ℝ (fderiv ℝ φ) v).flip F - (fderiv ℝ (fderiv ℝ φ) v0).flip F) b =
        (fderiv ℝ (fderiv ℝ φ) v - fderiv ℝ (fderiv ℝ φ) v0) b F := rfl
    rw [e]
    calc ‖(fderiv ℝ (fderiv ℝ φ) v - fderiv ℝ (fderiv ℝ φ) v0) b F‖
        ≤ Cg / U * ‖v - v0‖ * ‖b‖ * ‖F‖ := key
      _ ≤ Cg / U * ‖v1 - v0‖ * ‖b‖ * ‖F‖ := by
          gcongr
      _ = Cg / U * ‖v1 - v0‖ * ‖F‖ * ‖b‖ := by ring
  have h2 : ‖(fderiv ℝ φ v1 F - (fderiv ℝ (fderiv ℝ φ) v0).flip F (v1 - v0)) -
      (fderiv ℝ φ v0 F - (fderiv ℝ (fderiv ℝ φ) v0).flip F (v0 - v0))‖ ≤
      Cg / U * ‖v1 - v0‖ * ‖F‖ * ‖v1 - v0‖ := by
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => fderiv ℝ φ v F - (fderiv ℝ (fderiv ℝ φ) v0).flip F (v - v0))
      (f' := fun v => (fderiv ℝ (fderiv ℝ φ) v).flip F - (fderiv ℝ (fderiv ℝ φ) v0).flip F)
      (s := s) (fun v _ => ((hf_diff v).sub (hB v)).hasFDerivWithinAt) (fun v hv => hsec v hv) hs hv0s hv1s
    exact this
  have e2 : (fderiv ℝ φ v1 F - (fderiv ℝ (fderiv ℝ φ) v0).flip F (v1 - v0)) -
      (fderiv ℝ φ v0 F - (fderiv ℝ (fderiv ℝ φ) v0).flip F (v0 - v0)) =
      (fderiv ℝ φ v1 F - fderiv ℝ φ v0 F) - fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F := by
    simp [ContinuousLinearMap.flip_apply] <;> abel
  rw [e2] at h2
  -- size of the second term
  have hY : ‖fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖ ≤ Cg * ‖v1 - v0‖ * ‖F‖ := by
    have hH0 : ‖fderiv ℝ (fderiv ℝ φ) v0‖ ≤ Cg := by
      rw [← hHg]
      exact hH v0 hv0
    calc ‖fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0)‖ * ‖F‖ := (fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0)).le_opNorm F
      _ ≤ (‖fderiv ℝ (fderiv ℝ φ) v0‖ * ‖v1 - v0‖) * ‖F‖ := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ φ) v0).le_opNorm _
      _ ≤ (Cg * ‖v1 - v0‖) * ‖F‖ := by gcongr
      _ = Cg * ‖v1 - v0‖ * ‖F‖ := rfl
  have hCgnn : 0 ≤ 10 * Cg * ‖F‖ * ‖v1 - v0‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg) (norm_nonneg _)) hr0
  -- case analysis on the size of `w = v₁ - v₀`
  by_cases hA : ‖v1 - v0‖ ≤ 10 * U
  · have hψeq : stressPsi (U⁻¹ • (v1 - v0)) = 1 := by
      apply ws_psi_eq_one
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hU.le), inv_mul_le_iff₀ hU]
      linarith
    rw [hψeq, one_mul]
    have hmin : ‖v1 - v0‖ / (10 * U) ≤ min 1 (‖v1 - v0‖ / U) := by
      refine le_min ?_ ?_
      · rw [div_le_one (by linarith)]
        exact hA
      · exact div_le_div_of_nonneg_left hr0 hU (by linarith)
    calc ‖(fderiv ℝ φ v1 F - fderiv ℝ φ v0 F) - fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖
        ≤ Cg / U * ‖v1 - v0‖ * ‖F‖ * ‖v1 - v0‖ := h2
      _ = 10 * Cg * ‖F‖ * ‖v1 - v0‖ * (‖v1 - v0‖ / (10 * U)) := by
          field_simp
      _ ≤ 10 * Cg * ‖F‖ * ‖v1 - v0‖ * min 1 (‖v1 - v0‖ / U) :=
          mul_le_mul_of_nonneg_left hmin hCgnn
  · have hA2 : 10 * U < ‖v1 - v0‖ := not_le.mp hA
    have hmin1 : min 1 (‖v1 - v0‖ / U) = 1 := by
      refine min_eq_left ?_
      rw [le_div_iff₀ hU]
      linarith
    rw [hmin1, mul_one]
    have hYψ : ‖stressPsi (U⁻¹ • (v1 - v0)) * fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖ ≤
        Cg * ‖v1 - v0‖ * ‖F‖ := by
      rw [norm_mul, Real.norm_of_nonneg hψ0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hψ1).trans hY
    calc ‖(fderiv ℝ φ v1 F - fderiv ℝ φ v0 F) -
          stressPsi (U⁻¹ • (v1 - v0)) * fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖
        ≤ ‖fderiv ℝ φ v1 F - fderiv ℝ φ v0 F‖ +
          ‖stressPsi (U⁻¹ • (v1 - v0)) * fderiv ℝ (fderiv ℝ φ) v0 (v1 - v0) F‖ := norm_sub_le _ _
      _ ≤ Cg * ‖F‖ * ‖v1 - v0‖ + Cg * ‖v1 - v0‖ * ‖F‖ := add_le_add h1 hYψ
      _ ≤ 10 * Cg * ‖F‖ * ‖v1 - v0‖ := by nlinarith [hCg, norm_nonneg F, hr0]

end ChaosF.Proofs
