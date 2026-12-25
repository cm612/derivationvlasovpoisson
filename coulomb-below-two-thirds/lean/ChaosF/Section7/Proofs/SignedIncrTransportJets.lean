module

public import ChaosF.Section6.Proofs.FrozenMeanMapGeometry
public import ChaosF.Section6.Proofs.FrozenMeanDeterminant
public import ChaosF.Section6.Proofs.FrozenMeanInverse
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open CoulombCutoff (Pos)
open scoped ContDiff

/-- Second-order product calculus in the normalized transported
coordinate. This applies to the displacement/score rank-one amplitude
and then to its product with the smooth bump and Jacobian. -/
theorem signed_incr_bilinear_jets {E G H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : G →L[ℝ] H →L[ℝ] W) (S : Set E) (hS : UniqueDiffOn ℝ S)
    (f : E → G) (g : E → H) (hf : ContDiffOn ℝ 2 f S) (hg : ContDiffOn ℝ 2 g S)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hF : ∀ x∈S, ∀ j ≤ (2:ℕ), ‖iteratedFDerivWithin ℝ j f S x‖ ≤ A)
    (hG : ∀ x∈S, ∀ j ≤ (2:ℕ), ‖iteratedFDerivWithin ℝ j g S x‖ ≤ B) :
    ContDiffOn ℝ 2 (fun x => L (f x) (g x)) S ∧
      ∀ x∈S, ∀ j ≤ (2:ℕ),
        ‖iteratedFDerivWithin ℝ j (fun y => L (f y) (g y)) S x‖ ≤ ‖L‖*2^j*A*B := by
  refine ⟨(L.contDiff.comp_contDiffOn hf).clm_apply hg,?_⟩
  intro x hx j hj
  have hcast : (j : ℕ∞ω) ≤ 2 := by exact_mod_cast hj
  have hD := L.norm_iteratedFDerivWithin_le_of_bilinear hf hg hS hx hcast
  have hsum : (∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) *
      ‖iteratedFDerivWithin ℝ k f S x‖ * ‖iteratedFDerivWithin ℝ (j-k) g S x‖) ≤
      ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ)*A*B := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k≤2 := by have := Finset.mem_range.mp hk; omega
    have hkj : j-k≤2 := by omega
    gcongr
    · exact hF x hx k hk'
    · exact hG x hx (j-k) hkj
  refine hD.trans ((mul_le_mul_of_nonneg_left hsum (norm_nonneg L)).trans_eq ?_)
  interval_cases j <;> norm_num [Finset.sum_range_succ] <;> ring

/-- The reciprocal Jacobian of a translated normalized map can be
replaced by the reciprocal Jacobian of the original map at the same
offset. The loss is proportional to the derivative of the translation. -/
theorem signed_incr_recip_det_replacement :
    ∃ K : ℝ, 0≤K ∧ ∀ (A B : Pos →L[ℝ] Pos),
      ‖A-ContinuousLinearMap.id ℝ Pos‖≤1/2 →
      ‖B-ContinuousLinearMap.id ℝ Pos‖≤1/2 →
      abs (|A.det|⁻¹ - |B.det|⁻¹) ≤ K*‖A-B‖ := by
  obtain ⟨δ,hδ,hlow⟩ := frozen_det_lower_bound
  obtain ⟨L,hL,hlip⟩ := frozen_det_lipschitz_on_ball 2
  refine ⟨L/δ^2,by positivity,?_⟩
  intro A B hA hB
  have hAn : ‖A‖≤2 := by
    have hh := norm_add_le (A-ContinuousLinearMap.id ℝ Pos) (ContinuousLinearMap.id ℝ Pos)
    rw [sub_add_cancel,ContinuousLinearMap.norm_id] at hh
    linarith
  have hBn : ‖B‖≤2 := by
    have hh := norm_add_le (B-ContinuousLinearMap.id ℝ Pos) (ContinuousLinearMap.id ℝ Pos)
    rw [sub_add_cancel,ContinuousLinearMap.norm_id] at hh
    linarith
  have h := frozen_jacobian_quotient 1 1 |A.det| |B.det| δ 1 0 (L*‖A-B‖)
    hδ (hlow A hA) (hlow B hB) (by norm_num) (by norm_num) (by norm_num)
    ((abs_abs_sub_abs_le_abs_sub _ _).trans (hlip A B hAn hBn))
  have h' : abs (|A.det|⁻¹ - |B.det|⁻¹) ≤ (L*‖A-B‖)/δ^2 := by
    simpa only [one_div,zero_div,one_mul,zero_add] using h
  exact h'.trans_eq (by ring)

end ChaosF.S7
