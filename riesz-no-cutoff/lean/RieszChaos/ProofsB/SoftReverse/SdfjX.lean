module

public import RieszChaos.ProofsB.SoftReverse.SdfjL3

/-! # Product fibre bounds on `μ.prod μ` (prefix `sdfj_`)

The four cross bounds `∫ A_t A_u`, `∫ B_t A_u`, `∫ A_t B_u`, `∫ B_t B_u` (from `sdt_cross`) and the
single bounds `∫ A_t`, `∫ B_t` on `μ.prod μ`, `μ = vlasovMeasure g 0`, for `0 ≤ t ≤ u ≤ T`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdfj_cross (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t u : ℝ, 0 ≤ t → t ≤ u → u ≤ T →
      (∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
          ≤ K * t * (1 + Real.log (1 / d))) ∧
      (∫ p, sdfj_B d Φ t p * sdfj_A d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
          ≤ K * t) ∧
      (∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
          ≤ K * t) ∧
      (∫ p, sdfj_B d Φ t p * sdfj_B d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
          ≤ K * t) := by
  obtain ⟨Cx, hCx0, hCx⟩ := sdt_cross C
  refine ⟨Cx, hCx0, ?_⟩
  intro d T χ g Φ hD t u ht htu huT
  have htT : t ≤ T := htu.trans huT
  have hu : 0 ≤ u := ht.trans htu
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hz := hCx d T χ g Φ hD t u ht htu huT
  have hA_t := sdfj_A_bdd hD.frame hD.d_pos ht htT
  have hA_u := sdfj_A_bdd hD.frame hD.d_pos hu huT
  have hB_t := sdfj_B_bdd hD.frame hD.d_pos ht htT
  have hB_u := sdfj_B_bdd hD.frame hD.d_pos hu huT
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sdfj_fiber (sdfj_Bdd_mul hA_t hA_u) (fun z => (hz z).1)
  · exact sdfj_fiber (sdfj_Bdd_mul hB_t hA_u) (fun z => (hz z).2.1)
  · exact sdfj_fiber (sdfj_Bdd_mul hA_t hB_u) (fun z => (hz z).2.2.1)
  · exact sdfj_fiber (sdfj_Bdd_mul hB_t hB_u) (fun z => (hz z).2.2.2)

/-- `∫ A_t` on `μ.prod μ`. -/
lemma sdfj_A_int (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∫ p, sdfj_A d Φ t p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ K * t := by
  obtain ⟨K, hK, h⟩ := sdfj_A_fib C
  refine ⟨K, hK, fun d T χ g Φ hD t ht htT => ?_⟩
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  exact sdfj_fiber (sdfj_A_bdd hD.frame hD.d_pos ht htT) (fun z => h d T χ g Φ hD t ht htT z)

/-- `∫ B_t` on `μ.prod μ`. -/
lemma sdfj_B_int (C : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∫ p, sdfj_B d Φ t p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ K * t := by
  obtain ⟨K, hK, h⟩ := sdfj_B_fib C
  refine ⟨K, hK, fun d T χ g Φ hD t ht htT => ?_⟩
  have hμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  exact sdfj_fiber (sdfj_B_bdd hD.frame hD.d_pos ht htT) (fun z => h d T χ g Φ hD t ht htT z)

end RieszChaos.ProofsB
