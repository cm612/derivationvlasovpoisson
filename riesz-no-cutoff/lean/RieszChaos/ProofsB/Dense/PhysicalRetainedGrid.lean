module

public import RieszChaos.ProofsB.Dense.ShortCrossFromCompactCaps
public import RieszChaos.ProofsB.Dense.ShortRetainedDiagonalExplicit
public import RieszChaos.ProofsB.Dense.ShortFrameClampedConvolution
public import RieszChaos.ProofsB.Dense.ShortFrameCompact
public import RieszChaos.ProofsB.Dense.ShortFrameVelocity
public import RieszChaos.ProofsB.Dense.ShortUniformRegularisedField
public import RieszChaos.ProofsB.InfoGram.ShortPropagatorData

/-! # Both retained-grid estimates for one genuine physical propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric
open scoped ENNReal NNReal

set_option maxHeartbeats 1000000 in
theorem dense_physical_retained_grid {T t R V F F₀ f₀ B S E D M δ c₀ u ξ : ℝ} {m : ℕ}
    {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f) (hT : 0<T)
    (U : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f U.Φ)
    (hΦc : Continuous (fun p : (ℝ×ℝ)×Phase=>U.Φ p.1.1 p.1.2 p.2))
    (hComp : ∀ t s r z,U.Φ t s (U.Φ s r z)=U.Φ t r z)
    (hFlow : CoulombCutoff.IsTimeDepFlow (softFrameVF T f) U.Φ)
    (L : NNReal) (hL : ∀ s ∈ softTimeInterval T,LipschitzWith L (rieszField 2 f s))
    (hFrame : ∀ s ∈ softTimeInterval T,∀ p q,‖U.Φ s 0 p-U.Φ s 0 q‖ ≤ M*dist p q)
    (hTrans : ∀ s ∈ softTimeInterval T,∀ z,f s (U.Φ s 0 z)=f 0 z)
    (hR : 0 ≤ R) (hV : 0 ≤ V) (hR' : 2*(V+3)+E ≤ R)
    (hF : 0 ≤ F) (hF₀ : 0<F₀) (hf₀ : 0<f₀) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hρ : ∀ s ∈ softTimeInterval T,∀ x,|spatialDensity f s x| ≤ F)
    (hbound : ∀ s ∈ softTimeInterval T,∀ z,f s z ≤ F)
    (hScore : ∀ s ∈ softTimeInterval T,∀ z,‖velocityScore f s z‖ ≤ B)
    (hLip : ∀ s ∈ softTimeInterval T,∀ z w,‖velocityScore f s z-velocityScore f s w‖ ≤ S*phaseDist z w)
    (hField : ∀ s ∈ softTimeInterval T,∀ x,‖rieszField 2 f s x‖ ≤ E)
    (hUpper : ∀ z ∈ closedBall (0:Phase) (2*R+5),f 0 z ≤ F₀)
    (hLower : ∀ z ∈ closedBall (0:Phase) (2*R+5),f₀ ≤ f 0 z)
    (hδ : 0<δ) (hδ₁ : δ ≤ 1) (hc₀ : 0<c₀) (hu : 0<u) (hu₀ : u ≤ 1/64)
    (hξ : 0<ξ) (hξδ : ξ ≤ δ/2) (hξ₀ : ξ ≤ 1/8)
    (hm : 2 ≤ m) (hm₀ : denseShortCrossStart (max 1 (8*M/δ)) u+(Nat.ceil (8/ξ))+1 ≤ m)
    (ht : 0<t) (htT : t ≤ T) (ht₁ : t ≤ 1) (hAux : 2*t ≤ 1/(16*max 1 (2*(L:ℝ))))
    (hFar : (m:ℝ)^(-(1/2:ℝ)) ≤ t) (hMesh : 1/(2*(m:ℝ)) ≤ ξ/4) (hVel : E*t ≤ ξ/4)
    (v w e : Pos) (hSep : 1 ≤ ‖v-w‖) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (he : ‖e‖=1)
    (hEnc : ∀ σ ∈ Icc (t/4) (3*t/4),∀ r ∈ Ioc 0 (u*t),∀ z z' : Phase,
      (U.Φ σ 0 z,U.Φ σ 0 z') ∈ tbStates 0 v w e δ r →
        c₀/r ≤ J_kernel (pulledBackKernel 2 f U.Φ) t z z' ∧
        (∀ s ∈ Icc 0 t,(r+|s-σ|)/4 ≤ ‖(U.Φ s 0 z).1-(U.Φ s 0 z').1‖) ∧
        ‖(U.Φ σ 0 z).1-(U.Φ σ 0 z').1‖ ≤ 2*r)
    (hDen : ∀ a ∈ tbCentres R m,0<tbDen (vlasovMeasure f 0) m a ∧ tbDen (vlasovMeasure f 0) m a ≤ D) :
    let c := denseShortCrossCoefficient (f₀^2*tbW^4*(δ/2)^6/32) f₀ F₀ (64*c₀)
    let d := denseShortDiagonalCoeff (4*R+10+E) F S D
    let err := denseShortDiagonalRemainder R F B (F*(4*Real.pi)+1) D ξ
    let C := denseVelocityGroup (tbCentres R m) v ξ ∪ denseVelocityGroup (tbCentres R m) w ξ
    let side := denseVelocitySide v ξ
    C⊆tbCentres R m ∧
      c*ξ^6*(t*Real.log m) ≤ ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1≠side p.2),
        (tbEntry U m t q.1 q.2)^2 ∧
      (∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1=side p.2),
        (infoGramShortTbEntry f U.Φ m t q.1 q.2)^2) ≤ d*ξ^7*(t*Real.log m)+err := by
  intro c d err C side
  letI := U.finiteMeasure
  have h₀ : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl,hT.le⟩
  have htime : t ∈ softTimeInterval T := ⟨ht.le,htT⟩
  have hms : 1 ≤ m := by omega
  have hsT {s : ℝ} (hs : s ∈ Ioc (0:ℝ) t) : s ∈ softTimeInterval T := ⟨hs.1.le,hs.2.trans htT⟩
  have htime' : profileTimeInterval (T-1)=softTimeInterval T := by
    simp [profileTimeInterval,softTimeInterval]
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  have hConv := dense_short_frame_clamped_convolution hT (by positivity : 0<2*t) L hL hAux hFlow
  have hGen (s : ℝ) (hs : s ∈ softTimeInterval T) :=
    infoGram_short_uniform_generator_with_rows hf H hT hs hF hB hE
      (hρ s hs) (hScore s hs) (hField s hs) _ (U.propagator.represents s (htime'.symm ▸ hs))
  refine ⟨?_,?_,?_⟩
  · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · have h := dense_short_cross_from_compact_caps U hf H hT hB hE hScore hField hV hR'
      hF₀ hf₀ hM hδ hδ₁ hc₀ hu hu₀ hUpper hLower hFrame hTrans
      ξ hξ hξδ hξ₀ m hm₀ t ht htT ht₁ hFar hVel v w e hSep hv hw he hEnc
    convert h using 1
    dsimp only [c]; ring
  · exact dense_short_retained_diagonal_explicit hf hT (⟨H.identity,H.composition,H.contDiffOn,H.contDiffOn_backward,H.deriv,H.pushes_measure,H.pushes_measure_backward⟩ : IsSoftVlasovFrameOn T f U.Φ)
      hComp hConv hχ (by positivity : 0 ≤ 4*R+10+E) hR hF hB (by positivity : 0 ≤ F*(4*Real.pi)+1) hS hD
      hρ hbound hScore hLip
      (fun l hl s hs=>dense_short_uniform_regularised_field hf H hT hs hF (hρ s hs) hχ hl)
      hΦc.measurable ENNReal.ofReal_lt_top (fun s hs=>(hGen s hs).2.1)
      ξ hξ hξ₀ m hm t htime ht₁ le_rfl hMesh
      (fun s hs z=>by
        have hh := dense_short_frame_velocity_move H hField h₀ (hsT hs) z
        rw [sub_zero,abs_of_nonneg hs.1.le] at hh
        exact hh.trans ((mul_le_mul_of_nonneg_left hs.2 hE).trans hVel))
      (fun s hs a ha p hp=>dense_short_frame_grid_compact H hT hE hField hR hms (hsT hs) (hs.2.trans ht₁) ha hp)
      hDen v w hSep

end RieszChaos.ProofsB
