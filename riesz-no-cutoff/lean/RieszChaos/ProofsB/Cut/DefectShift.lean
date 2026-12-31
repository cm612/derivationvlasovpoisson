module

public import RieszChaos.ProofsB.Cut.DefectSum

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A shift chosen from the first and third marks does not change the
uniform first row in the independent second mark. A bounded vector
direction can depend on any of the marks. -/
theorem cut_defect_shifted_row {μ : Measure Phase}
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (S : Phase → Phase → Phase)
    (V : Phase → Phase → Phase → Pos)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hG : Measurable (Function.uncurry G))
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂μ) ≤ ENNReal.ofReal R)
    (hV : ∀ z w u, ‖V z w u‖ ≤ E) (z u : Phase) :
    (∫⁻ w, ENNReal.ofReal |G (S z u) w (V z w u)| ∂μ) ≤ ENNReal.ofReal (E*R) := by
  have hg : Measurable (fun w => ENNReal.ofReal ‖G (S z u) w‖) :=
    (hG.comp (measurable_const.prodMk measurable_id : Measurable (fun w => (S z u,w)))).norm.ennreal_ofReal
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal E * ENNReal.ofReal ‖G (S z u) w‖ ∂μ := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul hE, ← Real.norm_eq_abs, mul_comm E]
      exact ENNReal.ofReal_le_ofReal (((G (S z u) w).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hV z w u) (norm_nonneg _)))
    _ ≤ ENNReal.ofReal E * ENNReal.ofReal R := by
      rw [lintegral_const_mul _ hg]
      exact mul_le_mul' le_rfl (hrow (S z u))
    _ = _ := (ENNReal.ofReal_mul hE).symm

/-- Normalized pair field defect from a first row and the uniform
(N^{-2}) field difference. -/
theorem cut_defect_pair_field {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (V : Phase → Phase → Pos)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hG : Measurable (Function.uncurry G)) (hVmeas : Measurable (Function.uncurry V))
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal R)
    (hV : ∀ z w, ‖V z w‖ ≤ E*(N:ℝ)^(-2:ℝ)) :
    let P := fun Z : Config N => (N:ℝ)⁻¹ * midPairSum (fun i j => G (Z i) (Z j) (V (Z i) (Z j)))
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ E*R/(N:ℝ) := by
  intro P
  let U (z w : Phase) := G z w (V z w)
  have happly : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hU : Measurable (Function.uncurry U) :=
    happly.measurable.comp (hG.prodMk hVmeas)
  let B := E*(N:ℝ)^(-2:ℝ)*R
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hUrow (z) : (∫⁻ w, ENNReal.ofReal |U z w| ∂vlasovMeasure f s) ≤ ENNReal.ofReal B :=
    cut_defect_shifted_row G (fun z _ => z) (fun z w _ => V z w) hR (by positivity)
      hG hrow (fun z w _ => hV z w) z z
  have h := cut_defect_pair_sum hN (fun i j (Z : Config N) => U (Z i) (Z j)) hB
    (fun i j hij => cut_defect_pair_row hij hU hB hUrow)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hN)
  unfold B
  rw [Real.rpow_neg (Nat.cast_nonneg N),Real.rpow_two]
  field_simp

/-- Normalized shifted triple field defect. The two powers of (N)
from the distinct triple sum cancel the (N^{-2}) field defect. -/
theorem cut_defect_triple_field {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (S : Phase → Phase → Phase)
    (V : Phase → Phase → Phase → Pos)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hG : Measurable (Function.uncurry G)) (hS : Measurable (Function.uncurry S))
    (hVmeas : Measurable (fun p : Phase × Phase × Phase => V p.1 p.2.1 p.2.2))
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal R)
    (hV : ∀ z w u, ‖V z w u‖ ≤ E*(N:ℝ)^(-2:ℝ)) :
    let P := fun Z : Config N => (N:ℝ)⁻¹ *
      midTripleSum (fun i j k => G (S (Z i) (Z k)) (Z j) (V (Z i) (Z j) (Z k)))
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ E*R := by
  intro P
  let U (z w u : Phase) := G (S z u) w (V z w u)
  have happly : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hφ : Measurable (fun p : Phase × Phase × Phase => (S p.1 p.2.2,p.2.1)) :=
    (hS.comp (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst
  have hU : Measurable (fun p : Phase × Phase × Phase => U p.1 p.2.1 p.2.2) :=
    happly.measurable.comp ((hG.comp hφ).prodMk hVmeas)
  let B := E*(N:ℝ)^(-2:ℝ)*R
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hUrow (z u) : (∫⁻ w, ENNReal.ofReal |U z w u| ∂vlasovMeasure f s) ≤ ENNReal.ofReal B :=
    cut_defect_shifted_row G S V hR (by positivity) hG hrow hV z u
  have h := cut_defect_triple_sum hN (fun i j k (Z : Config N) => U (Z i) (Z j) (Z k)) hB
    (fun i j k hij hik hjk => cut_defect_triple_row hij hik hjk hU hB hUrow)
  refine ⟨h.1,h.2.trans_eq ?_⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hN)
  unfold B
  rw [Real.rpow_neg (Nat.cast_nonneg N),Real.rpow_two]
  field_simp

end RieszChaos.ProofsB
