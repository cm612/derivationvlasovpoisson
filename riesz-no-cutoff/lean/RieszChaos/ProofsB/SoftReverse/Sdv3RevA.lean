module

public import RieszChaos.ProofsB.SoftReverse.Sdv3Flip
public import RieszChaos.ProofsB.SoftReverse.Sdv3Hs
public import RieszChaos.ProofsB.SoftReverse.SdvaConj

/-! # The reversed operators on `L²(μR)`: identities and Hilbert--Schmidt bounds (prefix `sdv3_`, G3/G4)

Notation: `μ = vlasovMeasure g 0`, `μR = vlasovMeasure (sdyRevG t₀ g) 0` (reversed data at time `0`),
`Ot` the reversed propagator data on `[0,t₀]`, `O` the forward data on `[0,T]`.
`Y = Ot.U 0 t₀` is the inverse of `Ũ = Ot.U t₀ 0`; `Uo = O.U t₀ 0`, `Vo = O.U 0 t₀`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The isometries `J` (`L²(μR) → L²(μ)`) and `I` (inverse) of `sdva_conj`, with the isometry
property and the generator identity at `s = t₀`: `J Ũ I = Vo`. -/
lemma sdv3_JI {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    ∃ (J : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0))
      (I : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0)),
      (∀ F, J (I F) = F) ∧ (∀ G, I (J G) = G) ∧ (∀ F, ‖J F‖ = ‖F‖) ∧
      J ∘L Ot.U t₀ 0 ∘L I = O.U 0 t₀ := by
  obtain ⟨J, I, hJc, hJI, hIJ, -, hU⟩ := sdva_conj hD h0 ht O Ot
  have hP := hD.frame.pushes_measure t₀ ⟨h0.le, ht⟩
  have hθm : Measurable (fun z => sdyFlip (Φ t₀ 0 z)) := sdyFlip_measurable.comp hP.measurable
  have hθ : MeasurePreserving (fun z => sdyFlip (Φ t₀ 0 z)) (vlasovMeasure g 0)
      (vlasovMeasure (sdyRevG t₀ g) 0) := ⟨hθm, (sdva_kernel hD h0 ht).1⟩
  refine ⟨J, I, hJI, hIJ, sdv3_norm_of_mp _ hθ J hJc, ?_⟩
  have h := hU t₀ ⟨h0.le, le_rfl⟩
  rw [sub_self] at h
  exact h

/-- `Ũ = I ∘ Vo ∘ J` pointwise, and `Y = Ot.U 0 t₀ = I ∘ Uo ∘ J`. -/
lemma sdv3_Y_eq {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (J : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0))
    (I : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0))
    (hJI : ∀ F, J (I F) = F) (hIJ : ∀ G, I (J G) = G)
    (hgen : J ∘L Ot.U t₀ 0 ∘L I = O.U 0 t₀) :
    Ot.U 0 t₀ = I ∘L O.U t₀ 0 ∘L J := by
  have m0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have mtT : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  have m0t : (0 : ℝ) ∈ softTimeInterval t₀ := ⟨le_rfl, h0.le⟩
  have mtt : t₀ ∈ softTimeInterval t₀ := ⟨h0.le, le_rfl⟩
  have hO := O.prop.inverse m0T mtT
  have hOt := Ot.prop.inverse m0t mtt
  have hVU : ∀ z, O.U 0 t₀ (O.U t₀ 0 z) = z := fun z => by
    have h := congrArg (fun L => L z) hO.2
    simpa using h
  have hUt : ∀ w, Ot.U t₀ 0 w = I (O.U 0 t₀ (J w)) := by
    intro w
    have h := congrArg (fun L : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0) =>
      L (J w)) hgen
    simp only [ContinuousLinearMap.comp_apply, hIJ] at h
    calc Ot.U t₀ 0 w = I (J (Ot.U t₀ 0 w)) := (hIJ _).symm
      _ = I (O.U 0 t₀ (J w)) := by rw [h]
  have hX : Ot.U t₀ 0 ∘L (I ∘L O.U t₀ 0 ∘L J) = 1 := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
    rw [hUt, hJI, hVU, hIJ]
  calc Ot.U 0 t₀ = Ot.U 0 t₀ ∘L (Ot.U t₀ 0 ∘L (I ∘L O.U t₀ 0 ∘L J)) := by
        rw [hX, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    _ = (Ot.U 0 t₀ ∘L Ot.U t₀ 0) ∘L (I ∘L O.U t₀ 0 ∘L J) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = I ∘L O.U t₀ 0 ∘L J := by
        rw [hOt.2, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

end RieszChaos.ProofsB
