module

public import RieszChaos.ProofsB.Cut.DefectShift

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 530000 in
/-- For the derivative of the shift, the multiplier on the first and
third marks needs only a bounded pair first moment. The row in the
independent mark is still used at the translated phase. -/
theorem cut_defect_triple_weighted {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (S : Phase → Phase → Phase)
    (V : Phase → Phase → Phase → Pos) (W : Phase → Phase → ℝ)
    {R E A : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hG : Measurable (Function.uncurry G)) (hS : Measurable (Function.uncurry S))
    (hVmeas : Measurable (fun p : Phase × Phase × Phase => V p.1 p.2.1 p.2.2))
    (hW : Measurable (Function.uncurry W)) (hW₀ : ∀ z u, 0 ≤ W z u)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal R)
    (hW₁ : (∫⁻ z, ∫⁻ u, ENNReal.ofReal (W z u) ∂vlasovMeasure f s ∂vlasovMeasure f s) ≤
      ENNReal.ofReal A)
    (hV : ∀ z w u, ‖V z w u‖ ≤ (E*(N:ℝ)^(-2:ℝ))*W z u) :
    let P := fun Z : Config N => (N:ℝ)⁻¹ *
      midTripleSum (fun i j k => G (S (Z i) (Z k)) (Z j) (V (Z i) (Z j) (Z k)))
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ E*R*A := by
  intro P
  let U (z w u : Phase) := G (S z u) w (V z w u)
  let μ := vlasovMeasure f s
  let F : ℝ := E*(N:ℝ)^(-2:ℝ)
  let B := F*R*A
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have happly : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hφ : Measurable (fun p : Phase × Phase × Phase => (S p.1 p.2.2,p.2.1)) :=
    (hS.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst
  have hU : Measurable (fun p : Phase × Phase × Phase => U p.1 p.2.1 p.2.2) :=
    happly.measurable.comp ((hG.comp hφ).prodMk hVmeas)
  have hSwap : Measurable (fun p : Phase × Phase × Phase => U p.1 p.2.2 p.2.1) :=
    hU.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hUrow (z u) : (∫⁻ w, ENNReal.ofReal |U z w u| ∂μ) ≤
      ENNReal.ofReal (F*R) * ENNReal.ofReal (W z u) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hF hR),show F*R*W z u = (F*W z u)*R by ring]
    exact cut_defect_shifted_row G S (fun _ w _ => V z w u) hR (mul_nonneg hF (hW₀ z u)) hG hrow
      (fun _ w _ => hV z w u) z u
  have hBound (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (∫⁻ Z : Config N, ENNReal.ofReal |U (Z i) (Z j) (Z k)| ∂productLaw f s N) ≤
      ENNReal.ofReal B := by
    rw [S10.lintegral_triple_productLaw hik hij hjk.symm
      (fun z u w => ENNReal.ofReal |U z w u|) hSwap.abs.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ z, ∫⁻ u, ENNReal.ofReal (F*R) * ENNReal.ofReal (W z u) ∂μ ∂μ :=
        lintegral_mono fun z => lintegral_mono (hUrow z)
      _ = ENNReal.ofReal (F*R) * (∫⁻ z, ∫⁻ u, ENNReal.ofReal (W z u) ∂μ ∂μ) := by
        have hWm : Measurable (fun q : Phase × Phase => ENNReal.ofReal (W q.1 q.2)) :=
          hW.ennreal_ofReal
        have he (z : Phase) : (∫⁻ u, ENNReal.ofReal (F*R) * ENNReal.ofReal (W z u) ∂μ) =
            ENNReal.ofReal (F*R) * (∫⁻ u, ENNReal.ofReal (W z u) ∂μ) := by
          have hz : Measurable (fun u => ENNReal.ofReal (W z u)) :=
            hWm.comp (measurable_const.prodMk measurable_id)
          exact lintegral_const_mul _ hz
        simp_rw [he]
        rw [lintegral_const_mul _ hWm.lintegral_prod_right]
      _ ≤ ENNReal.ofReal (F*R)*ENNReal.ofReal A := mul_le_mul' le_rfl hW₁
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hF hR)).symm
  have hLocal (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Integrable (fun Z : Config N => U (Z i) (Z j) (Z k)) (productLaw f s N) ∧
      configL1Norm f s (fun Z : Config N => U (Z i) (Z j) (Z k)) ≤ B := by
    have hM : Measurable (fun Z : Config N => (Z i,Z j,Z k)) :=
      (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    have hi : Integrable (fun Z : Config N => U (Z i) (Z j) (Z k)) (productLaw f s N) := by
      refine ⟨(hU.comp hM).aestronglyMeasurable,?_⟩
      change (∫⁻ Z : Config N, ‖U (Z i) (Z j) (Z k)‖ₑ ∂productLaw f s N) < ⊤
      simp_rw [← ofReal_norm,Real.norm_eq_abs]
      exact (hBound i j k hij hik hjk).trans_lt ENNReal.ofReal_lt_top
    refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
    rw [configL1Norm,ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
    exact hBound i j k hij hik hjk
  have h := cut_defect_triple_sum hN (fun i j k (Z : Config N) => U (Z i) (Z j) (Z k)) hB hLocal
  refine ⟨h.1,h.2.trans_eq ?_⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hN)
  unfold B F
  rw [Real.rpow_neg (Nat.cast_nonneg N),Real.rpow_two]
  field_simp

end RieszChaos.ProofsB
