module

public import RieszChaos.ProofsB.Dense.ShortEncounterMassCaps
public import RieszChaos.ProofsB.Dense.ShortEncounterKernelMeas
public import RieszChaos.ProofsB.Dense.ShortRetainedOffDiagonalExplicit

/-! # The uniform retained cross estimate on the actual compact charts -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory

/-- The true compact mass lower bound, exact frame and score sign
supply the retained cross estimate. No uniform pairwise assumptions
are imposed away from the crossing boxes. -/
theorem dense_short_cross_from_compact_caps {T : ℝ} {f : ℝ→Phase→ℝ}
    (U : LinearisedPropagatorData 2 (T-1) f) (hf : SoftProfileCoulomb T f)
    (H : SoftVlasovFrameFields T f U.Φ) (hT : 0 < T)
    {E B : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hScore : ∀ s∈softTimeInterval T,∀ z,‖velocityScore f s z‖ ≤ B)
    (hField : ∀ s∈softTimeInterval T,∀ x,‖rieszField 2 f s x‖ ≤ E)
    {R V F f₀ M δ c₀ u : ℝ}
    (hV : 0 ≤ V) (hR : 2*(V+3)+E ≤ R)
    (hF : 0 < F) (hf₀ : 0 < f₀) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc₀ : 0 < c₀) (hu : 0 < u) (hu₀ : u ≤ 1/64)
    (hUpper : ∀ z∈closedBall (0:Phase) (2*R+5),f 0 z ≤ F)
    (hLower : ∀ z∈closedBall (0:Phase) (2*R+5),f₀ ≤ f 0 z)
    (hFrame : ∀ s∈softTimeInterval T,∀ p q,‖U.Φ s 0 p-U.Φ s 0 q‖ ≤ M*dist p q)
    (hTrans : ∀ s∈softTimeInterval T,∀ z,f s (U.Φ s 0 z)=f 0 z) :
    let c := denseShortCrossCoefficient (f₀^2*tbW^4*(δ/2)^6/32) f₀ F (64*c₀)
    ∀ ξ : ℝ,0 < ξ → ξ ≤ δ/2 → ξ ≤ 1/8 →
      ∀ m ≥ denseShortCrossStart (max 1 (8*M/δ)) u+⌈8/ξ⌉₊+1,∀ t : ℝ,0 < t → t ≤ T → t ≤ 1 →
        (m:ℝ)^(-(1/2:ℝ)) ≤ t → E*t ≤ ξ/4 →
        ∀ v w e : Pos,1 ≤ ‖v-w‖ → ‖v‖ ≤ V → ‖w‖ ≤ V → ‖e‖=1 →
        (∀ σ∈Icc (t/4) (3*t/4),∀ r∈Ioc 0 (u*t),∀ z z' : Phase,
          (U.Φ σ 0 z,U.Φ σ 0 z')∈tbStates 0 v w e δ r →
            c₀/r ≤ J_kernel (pulledBackKernel 2 f U.Φ) t z z' ∧
            (∀ s∈Icc 0 t,(r+|s-σ|)/4 ≤ ‖(U.Φ s 0 z).1-(U.Φ s 0 z').1‖) ∧
            ‖(U.Φ σ 0 z).1-(U.Φ σ 0 z').1‖ ≤ 2*r) →
        let C := denseVelocityGroup (tbCentres R m) v ξ ∪ denseVelocityGroup (tbCentres R m) w ξ
        c*t*ξ^6*Real.log m ≤
          ∑ q∈(C ×ˢ C).filter (fun p=>denseVelocitySide v ξ p.1≠denseVelocitySide v ξ p.2),
            (tbEntry U m t q.1 q.2)^2 := by
  have hR₀ : 0 ≤ R := (by positivity : 0 ≤ 2*(V+3)+E).trans hR
  intro c ξ hξ hξδ hξ₁
  have h := dense_short_off_diagonal_retained_explicit U hf hT hB hE hScore hField
    hR₀ hF hf₀ hf₀ hM hδ hc₀ hu hu₀ hUpper hLower
  intro m hm t ht htT ht1 hmt hVel v w e hsep hv hw he hEnc
  have hs {s : ℝ} (hs : s∈Icc (t/4) (3*t/4)) : s∈softTimeInterval T :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hJ : AEStronglyMeasurable (fun p : Phase×Phase=>J_kernel (pulledBackKernel 2 f U.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := (dense_short_encounter_kernel_meas hf H hT ⟨ht.le,htT⟩).aestronglyMeasurable
  refine h ξ hξ hξδ hξ₁ m hm t ht htT ht1 hmt hJ 0 v w e hsep (fun σ hσ=>hFrame σ (hs hσ)) ?_ ?_ hEnc
  · intro σ hσ z
    have hVel₁ := dense_short_frame_velocity_move H hField ⟨le_rfl,hT.le⟩ (hs hσ) z
    rw [sub_zero,abs_of_nonneg (hs hσ).1] at hVel₁
    exact (hVel₁.trans (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hE)).trans hVel
  · intro σ hσ r hr p q hp
    have hmass := dense_short_encounter_mass_caps H hE hV hField (hs hσ) (by linarith [hσ.2])
      hδ.le hδ₁ (by linarith) hr.1.le (by nlinarith [hr.2,mul_nonneg (sub_nonneg.mpr hu₀) ht.le])
      hv hw he (fun z hz=>hLower z (closedBall_subset_closedBall (by linarith) hz))
      (hTrans σ (hs hσ)) hp
    exact ⟨hmass.1,hmass.2.1,hmass.2.2.1.trans hR,hmass.2.2.2.trans hR⟩

end RieszChaos.ProofsB
