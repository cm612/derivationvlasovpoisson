module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellLip

/-! ST9: pointwise bound of the shell gradient by the visit weight, from the ST8 Lipschitz bound
along the ray `t • e` (difference quotient at `t → 0`). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- (ST9) Pointwise shell gradient bound `|∇P z z' e| ≤ B U (‖e‖/ℓ) V`; the directional derivative is the limit of the ST8 difference quotient along `t • e` against `e' = 0`, and a non-differentiable point gives the junk value `0`. -/
theorem shell_gradient_bound (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh)
    (ball : ℝ) (hball : 8 ≤ ball) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z z' e : Phase,
        |shellGradient δ N late sh f φ t z z' e| ≤
          B*shellU δ N sh.r*(‖e‖/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ t z z' := by
  obtain ⟨B, small, hB, hsm0, hsm1, N₀, hN₀⟩ := shell_primitive_lipschitz δ σ T pad Cdata cdata Csh
    hδ hδ' hσ hσ' hCsh ball hball
  obtain ⟨B2, hB2, N₁, hN₁⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Csh
    hδ hδ' hσ hσ' hCsh ball (by linarith)
  refine ⟨B, hB, max N₀ N₁, fun N f φ t late sh hN hS z z' e => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hV : 0 ≤ shellVisit δ N late sh.r ball φ t z z' := (hN₁ N f φ t late sh hN1 hS z z').1
  have hN0pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hS.two_le)
  obtain ⟨hr0, -⟩ := hS.valid
  have hU : 0 ≤ shellU δ N sh.r := by
    unfold shellU charge
    exact div_nonneg (mul_nonneg (by positivity) hr0.le) (sq_nonneg _)
  have hellpos : 0 < shellEll δ N late sh.r := by
    unfold shellEll lagEnd
    split_ifs
    · exact div_pos hr0 (by unfold avgTau; exact Real.rpow_pos_of_pos hN0pos _)
    · exact div_pos hr0 (by unfold radiusR; exact Real.rpow_pos_of_pos hN0pos _)
  have hell' : 0 ≤ ‖e‖ / shellEll δ N late sh.r := div_nonneg (norm_nonneg _) hellpos.le
  unfold shellGradient
  by_cases hd : DifferentiableAt ℝ (fun e : Phase =>
      shellPrimitive δ N late sh f φ t (z + stepUnscale N e) z') 0
  · have hs0 : 0 < small * shellEll δ N late sh.r / (‖e‖ + 1) :=
      div_pos (mul_pos hsm0 hellpos) (by positivity)
    have hS0 : ∀ N' : ℕ, z + stepUnscale N' (0 : Phase) = z := fun N' => by simp [stepUnscale]
    have hlin : HasDerivAt (fun s : ℝ => s • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have hd0 : HasFDerivAt (fun e' : Phase => shellPrimitive δ N late sh f φ t (z + stepUnscale N e') z')
        (fderiv ℝ (fun e' : Phase => shellPrimitive δ N late sh f φ t (z + stepUnscale N e') z') 0)
        ((0 : ℝ) • e) := by
      rw [zero_smul]
      exact hd.hasFDerivAt
    have hP0 := hd0.comp_hasDerivAt (0 : ℝ) hlin
    have hT := hP0.tendsto_slope_zero_right
    have hbd : ∀ s ∈ Ioo (0 : ℝ) (small * shellEll δ N late sh.r / (‖e‖ + 1)),
        ‖s⁻¹ • (((fun e' : Phase => shellPrimitive δ N late sh f φ t (z + stepUnscale N e') z') ∘
            fun u : ℝ => u • e) (0 + s) -
          ((fun e' : Phase => shellPrimitive δ N late sh f φ t (z + stepUnscale N e') z') ∘
            fun u : ℝ => u • e) 0)‖
          ≤ B * shellU δ N sh.r * (‖e‖ / shellEll δ N late sh.r) * shellVisit δ N late sh.r ball φ t z z' := by
      intro s hs
      obtain ⟨hs0', hss⟩ := hs
      simp only [Function.comp_apply, zero_add, zero_smul]
      have hsm : (‖s • e‖ + ‖(0 : Phase)‖) / shellEll δ N late sh.r ≤ small := by
        rw [norm_zero, add_zero, norm_smul, Real.norm_of_nonneg hs0'.le, div_le_iff₀ hellpos]
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖e‖ + 1)).1 hss
        nlinarith [norm_nonneg e]
      have hst := hN₀ N f φ t late sh hN0 hS z z' (s • e) 0 hsm
      rw [hS0 N, sub_zero, norm_smul, Real.norm_of_nonneg hs0'.le] at hst
      rw [hS0 N, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs0')]
      calc s⁻¹ * |shellPrimitive δ N late sh f φ t (z + stepUnscale N (s • e)) z' -
            shellPrimitive δ N late sh f φ t z z'|
          ≤ s⁻¹ * (B * shellU δ N sh.r * (s * ‖e‖ / shellEll δ N late sh.r) *
              shellVisit δ N late sh.r ball φ t z z') :=
            mul_le_mul_of_nonneg_left hst (inv_nonneg.2 hs0'.le)
        _ = B * shellU δ N sh.r * (‖e‖ / shellEll δ N late sh.r) *
              shellVisit δ N late sh.r ball φ t z z' := by
            field_simp
    have hlim := le_of_tendsto hT.norm (Filter.eventually_of_mem (Ioo_mem_nhdsGT hs0) hbd)
    rw [← Real.norm_eq_abs]
    exact hlim
  · rw [fderiv_zero_of_not_differentiableAt hd]
    have h0 : |(0 : Phase →L[ℝ] ℝ) e| = 0 := by simp
    rw [h0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB.le hU) hell') hV

end RepulsiveChaos
