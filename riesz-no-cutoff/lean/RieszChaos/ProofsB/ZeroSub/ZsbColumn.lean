module

public import RieszChaos.ProofsB.ZeroSub.ZsbColumnAux
public import RieszChaos.ProofsB.ZeroSub.ZsbArray

/-! # Weighted column estimate for the backward equation -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_mp_integral {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {φ : X → X} (hp : MeasurePreserving φ μ ν) {b : X → ℝ} (hi : Integrable b ν) :
    ∫ z, b (φ z) ∂μ = ∫ z, b z ∂ν := by
  rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hi.aestronglyMeasurable),
    hp.map_eq]

theorem zsb_col_dom {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (H : ZsbFamily α T f F E)
    {B : ℝ} (hB : 0 ≤ B) {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      let b := fun z : Phase => F n t z ^ (-(3*l)) * (‖rieszKernel α (x-z.1)‖ + B)
      Integrable b (vlasovMeasure (F n) t) ∧ (∫ z, b z ∂vlasovMeasure (F n) t) ≤ M := by
  obtain ⟨A,hA,ha⟩ := zsb_full_mass hα hχ H
  obtain ⟨C,hC,hc⟩ := H.decay 28
  refine ⟨A + max C 1 * Zmo.zmoI14 * B, add_nonneg hA (mul_nonneg
    (mul_nonneg (hC.trans (le_max_left _ _)) Zmo.zmoI14_nonneg) hB), fun n hn t ht x => ?_⟩
  have hp := (H.trans n hn).positive t ht
  have hm := H.meas n t ht
  obtain ⟨hi,hi'⟩ := Zmo.zmo_int hm hp hC (hc n hn t ht) (q := 3*l) (by linarith) (by linarith)
  obtain ⟨hj,hj'⟩ := ha n hn t ht x (3*l) (by linarith) (by linarith)
  let b := fun z : Phase => F n t z ^ (-(3*l)) * (‖rieszKernel α (x-z.1)‖ + B)
  have he : (fun z => F n t z * b z) = fun z =>
      F n t z ^ (1 - 3*l) * ‖rieszKernel α (x-z.1)‖ + F n t z ^ (1 - 3*l) * B := by
    funext z
    unfold b
    rw [sub_eq_add_neg (1:ℝ) (3*l), Real.rpow_add (hp z), Real.rpow_one, ← mul_add, mul_assoc]
  have h0 := (H.prob n t ht).1
  refine ⟨zov_withDensity_integrable hm h0 (g := b) (by rw [he]; exact hj.add (hi.mul_const B)), ?_⟩
  change (∫ z, b z ∂oneParticleMeasure (F n t)) ≤ _
  rw [zov_withDensity_integral hm h0, he, integral_add hj (hi.mul_const B), integral_mul_const]
  exact add_le_add hj' (mul_le_mul_of_nonneg_right hi' hB)

theorem zsb_col (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ y : Phase, (∫ z, (zsbF hα hf g n 0 z)^(-(2*l)) *
        |regularisedPulledBackKernel α χ R (zsbF hα hf g n) D.Φ t z y|
          ∂vlasovMeasure (zsbF hα hf g n) 0) ≤ C * (zsbF hα hf g n 0 y)^(-(2*l)) := by
  let F := zsbF hα hf g
  have H := zsb_family hα hf hg
  obtain ⟨B,hB,hb⟩ := zsb_reg_field_le hα hχ H
  obtain ⟨M,hM,hm⟩ := zsb_col_dom hα hχ H hB hl hu
  obtain ⟨A,hA,ha⟩ := H.score l hl (by linarith)
  obtain ⟨U,hU,hu'⟩ := H.decay 0
  refine ⟨A * M * U^(2*l), by positivity, fun R hR n hn t ht y => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hp := (H.trans n hn).positive t ht
  have hy : 0 < F n 0 y := (H.trans n hn).positive 0 h0 y
  have hu0 : F n 0 y ≤ U := by
    simpa only [F,zsbF,pow_zero,one_mul] using hu' n hn 0 h0 y
  have hright : 1 ≤ U^(2*l) * F n 0 y ^ (-(2*l)) := by
    rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hy _)]
    exact Real.rpow_le_rpow hy.le hu0 (by positivity)
  let φ := D.Φ t 0
  let x := (φ y).1
  let b := fun z : Phase => F n t z ^ (-(3*l)) * (‖rieszKernel α (x-z.1)‖ + B)
  have hφ := zsb_push hα hf D.frame.characteristics hg n h0 ht
  obtain ⟨hi,hj⟩ := hm n hn t ht x
  have hi' : Integrable (fun z => A * b (φ z)) (vlasovMeasure (F n) 0) :=
    (hφ.integrable_comp_of_integrable hi).const_mul A
  let k := regularisedPulledBackKernel α χ R (F n) D.Φ t
  refine (le_abs_self (∫ z, F n 0 z ^ (-(2*l)) * |k z y| ∂vlasovMeasure (F n) 0)).trans
    ((norm_integral_le_of_norm_le (f := fun z => F n 0 z ^ (-(2*l)) * |k z y|) hi' (Eventually.of_forall fun z => ?_)).trans ?_)
  · have he : F n t (φ z) = F n 0 z :=
      zsb_row_eq hα hf D.frame.characteristics g (zovEta n) ht z
    have hv : 0 < F n t (φ z) := hp (φ z)
    have hk : |k z y| ≤ A * F n t (φ z) ^ (-l) * (‖rieszKernel α (x-(φ z).1)‖ + B) := by
      have hk' := ecm1_regKernel_le_riesz (α := α) hχ R ((φ z).1-x)
      have hsym : ‖rieszKernel α ((φ z).1-x)‖ = ‖rieszKernel α (x-(φ z).1)‖ := by
        rw [← neg_sub x, rieszKernel_neg, norm_neg]
      rw [hsym] at hk'
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((ha n hn t ht).1 (φ z))
          ((norm_sub_le _ _).trans (add_le_add hk' (hb R hR n hn t ht _))) (norm_nonneg _)
          (mul_nonneg hA (Real.rpow_nonneg hv.le _)))
    rw [← he, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (abs_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hv.le (-(2*l)))).trans ?_
    unfold b
    rw [show -(3*l) = -(2*l) + -l by ring, Real.rpow_add hv]
    exact le_of_eq (by ring)
  · have he : (∫ z, b (φ z) ∂vlasovMeasure (F n) 0) = ∫ z, b z ∂vlasovMeasure (F n) t :=
      zsb_mp_integral hφ hi
    rw [integral_const_mul, he, mul_assoc (A * M)]
    exact (mul_le_mul_of_nonneg_left hj hA).trans
      (le_mul_of_one_le_right (mul_nonneg hA hM) hright)

#print axioms zsb_mp_integral
#print axioms zsb_col_dom
#print axioms zsb_col

end RieszChaos.ProofsB
