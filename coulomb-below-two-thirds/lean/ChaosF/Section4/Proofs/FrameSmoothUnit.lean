module
public import ChaosF.Section4.Proofs.FrameSmoothDefect
public import ChaosF.Section4.Proofs.FrameSmoothComplete

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

/-- Unit-scale moment-matched smooth force. The constants are independent
of the normalized core radius and even of the cutoff profile. -/
theorem frame_smooth_unit :
    ∃ B : ℕ→ℝ, (∀ j,0≤B j) ∧ ∀ ζ,Cutoff ζ→∀ a,0<a→a≤1→
      ∃ G : Pos→Pos, IsSmoothed B (coreForce ζ a) 1 G := by
  obtain ⟨B,hB⟩ := trK1_bound
  obtain ⟨A,hA0,hA⟩ := frame_moment_right_inverse
  obtain ⟨M,hM0,hM⟩ := frame_smooth_defect_moment_bound
  refine ⟨fun j=>max (B j) 0 + A j*M,fun j=>add_nonneg (le_max_right _ _) (mul_nonneg (hA0 j) hM0),?_⟩
  intro ζ hζ a ha ha1
  let D := frameSmoothDefect ζ a
  obtain ⟨hD,hDs,hDR,hDS⟩ := frame_smooth_defect_facts hζ ha ha1
  have hR := frame_moments_in_range D hD hDs hDR hDS
  obtain ⟨H,hH,hHb⟩ := hA (frameMoments D) hR
  let G := fun x=>trK1 x+H.val x
  refine ⟨G,?_⟩
  have hHc := H.property.1
  refine ⟨trK1_contDiff.add hHc,?_,?_,?_,?_⟩
  · obtain ⟨g,hg⟩ := H.property.2.1
    refine ⟨fun r=>(1-Real.smoothTransition (2-2*r))*(r^3)⁻¹+g r,fun x=>?_⟩
    simp [G,hg,trK1,trW,trT_eq,smul_smul,add_smul]
  · intro x hx
    simp only [G,H.property.2.2 x hx,add_zero,trK1,trW_of_ge hx,one_smul,trT]
  · intro j x
    rw [tr_pow_nat (1+‖x‖) (by positivity)]
    have he : iteratedFDeriv ℝ j G x=
      iteratedFDeriv ℝ j trK1 x+iteratedFDeriv ℝ j H.val x :=
      iteratedFDeriv_add_apply (trK1_contDiff.contDiffAt.of_le (by simp))
        (hHc.contDiffAt.of_le (by simp))
    rw [he]
    have hK := (hB j x).trans (mul_le_mul_of_nonneg_right (le_max_left (B j) 0) (by positivity))
    have hH' := (hHb j x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM ζ hζ a ha ha1) (hA0 j)) (by positivity))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (max (B j) 0)*((1+‖x‖)^(2+j))⁻¹+
          (A j*M)*((1+‖x‖)^(2+j))⁻¹ := add_le_add hK hH'
      _ = _ := by ring
  · intro j hj w
    have he : ∀ x,coreForce ζ a x-G x=D x-H.val x := by
      intro x
      dsimp [D,G,frameSmoothDefect]
      abel
    simp_rw [he]
    exact frame_moment_sub_zero D H.val hD hHc.continuous hDS H.property.2.2 hH.symm j hj w

end ChaosF.Proofs
