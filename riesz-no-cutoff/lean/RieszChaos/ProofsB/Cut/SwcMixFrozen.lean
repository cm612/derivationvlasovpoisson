module

public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.Cut.SwcForce

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 590000 in
theorem cut_swc_mix_frozen_mean (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ x y : Pos,
        (∫ W : Config N,
          ‖cut_swc_frozen_force D.α i j k x y (rieszField D.α D.g s x) W‖
          ∂productLaw (D.F N) s N) ≤ C * (N:ℝ)^(-(1+(D.row.d:ℝ))/3) +
            ‖rieszKernel D.α (x-y)‖/(N:ℝ) := by
  obtain ⟨A,hA,HA⟩ := cut_swc_mix_force_centered D hm
  obtain ⟨B,E,hB,hE,HE⟩ := cut_swc_mix_field_shift D hm
  obtain ⟨C,hC,HC⟩ := cut_mix_density_bracket D hm 8
  refine ⟨A+3*B+E,by positivity,?_⟩
  intro N hN s hs i j k hij hik hjk x y
  let μ := vlasovMeasure (D.F N) s
  have ht := profileTimeInterval_subset hs
  let _ := D.prob N hN s ht
  have hi := cut_slice_riesz_row D.hα (D.meas N hN s ht) (fun z => (HC N s ht z).1)
    hC (fun z => (HC N s ht z).2) x
  have H := cut_swc_frozen_force_mean hN i j k hij hik hjk x y (rieszField D.α D.g s x)
    hi (HA N hN s hs x (Finset.univ \ {i,j,k}))
  let p := (N:ℝ)^(-(1+(D.row.d:ℝ))/3)
  have hNh : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd := S11.predictionRow_d_lt_half D.hrow
  have hp : (N:ℝ)⁻¹ ≤ p := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNh (by linarith : (-1:ℝ) ≤ -(1+(D.row.d:ℝ))/3)
  have hp₂ : (N:ℝ)^(-2:ℝ) ≤ p :=
    Real.rpow_le_rpow_of_exponent_le hNh (by linarith : (-2:ℝ) ≤ -(1+(D.row.d:ℝ))/3)
  have hB' := mul_le_mul hp
    (mul_le_mul_of_nonneg_left (HE N hN s hs x).1 (by norm_num : (0:ℝ) ≤ 3))
    (by positivity) (by positivity)
  have hE' := (HE N hN s hs x).2.trans (mul_le_mul_of_nonneg_left hp₂ hE)
  rw [productLaw_eq_pi]
  refine H.trans ?_
  rw [div_eq_mul_inv]
  change A*p+(N:ℝ)⁻¹*(‖rieszKernel D.α (x-y)‖ +
      3*‖∫ z : Phase, rieszKernel D.α (x-position z) ∂μ‖) +
      ‖(∫ z : Phase, rieszKernel D.α (x-position z) ∂μ)-rieszField D.α D.g s x‖ ≤
      (A+3*B+E)*p+‖rieszKernel D.α (x-y)‖*(N:ℝ)⁻¹
  nlinarith only [hB',hE']

end RieszChaos.ProofsB
