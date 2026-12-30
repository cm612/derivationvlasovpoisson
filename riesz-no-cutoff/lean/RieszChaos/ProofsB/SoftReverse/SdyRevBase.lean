module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftUniform.T1aFrame

/-! # Elementary facts for the time reversal (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_flip_flip (z : Phase) : sdyFlip (sdyFlip z) = z := by
  simp [sdyFlip]

lemma sdyFlip_position (z : Phase) : position (sdyFlip z) = position z := rfl

lemma sdyFlip_velocity (z : Phase) : velocity (sdyFlip z) = -velocity z := rfl

lemma sdyFlip_dist (z z' : Phase) : dist (sdyFlip z) (sdyFlip z') = dist z z' := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp [sdyFlip, dist_neg_neg]

lemma sdyFlip_japanese (z : Phase) : japaneseBracket (sdyFlip z) = japaneseBracket z := by
  simp [japaneseBracket, phaseNormSq, sdyFlip]

/-- The reversal of the velocity as a linear isometry of phase space. -/
noncomputable def sdyFlipE : Phase ≃ₗᵢ[ℝ] Phase where
  toFun := sdyFlip
  invFun := sdyFlip
  map_add' := by
    intro a b
    simp [sdyFlip, add_comm]
  map_smul' := by
    intro c a
    simp [sdyFlip, smul_neg]
  left_inv := sdy_flip_flip
  right_inv := sdy_flip_flip
  norm_map' := by
    intro a
    simp [sdyFlip, Prod.norm_def]

lemma sdyFlipE_apply (z : Phase) : sdyFlipE z = sdyFlip z := rfl

lemma sdyFlip_contDiff : ContDiff ℝ 1 sdyFlip :=
  sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

lemma sdyFlip_measurable : Measurable sdyFlip :=
  measurable_fst.prodMk measurable_snd.neg

/-- The reversal of the velocity is a measurable equivalence. -/
noncomputable def sdyFlipME : Phase ≃ᵐ Phase where
  toFun := sdyFlip
  invFun := sdyFlip
  left_inv := sdy_flip_flip
  right_inv := sdy_flip_flip
  measurable_toFun := sdyFlip_measurable
  measurable_invFun := sdyFlip_measurable

lemma sdy_flip_measurePreserving :
    MeasurePreserving sdyFlip (volume : Measure Phase) (volume : Measure Phase) := by
  have hfun : sdyFlip = Prod.map id (fun v : Pos => -v) := by
    funext z
    simp [sdyFlip, Prod.map]
  rw [hfun, Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure Pos)).prod (Measure.measurePreserving_neg _)

/-- The spatial density of the reversed profile. -/
lemma sdy_spatialDensity_rev (t₀ : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (y : Pos) :
    spatialDensity (sdyRevG t₀ g) t y = spatialDensity g (t₀ - t) y := by
  unfold spatialDensity sdyRevG
  exact integral_neg_eq_self (fun v : Pos => g (t₀ - t) (y, v)) volume

/-- The Vlasov measure of the reversed profile is the image of the Vlasov measure. -/
lemma sdy_vlasovMeasure_rev (t₀ : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) :
    vlasovMeasure (sdyRevG t₀ g) s = (vlasovMeasure g (t₀ - s)).map sdyFlip := by
  ext A hA
  rw [Measure.map_apply sdyFlip_measurable hA]
  unfold vlasovMeasure
  rw [withDensity_apply _ hA, withDensity_apply _ (sdyFlip_measurable hA)]
  have key := sdy_flip_measurePreserving.setLIntegral_comp_preimage_emb
    (show MeasurableEmbedding sdyFlip from sdyFlipME.measurableEmbedding)
    (fun b => ENNReal.ofReal (g (t₀ - s) (sdyFlip b))) A
  simp only [sdy_flip_flip] at key
  exact key.symm

/-- Gradient under the reflection `w ↦ -w`. -/
lemma sdy_gradient_comp_neg (F : Pos → ℝ) (x : Pos) :
    gradient (fun w : Pos => F (-w)) x = -gradient F (-x) := by
  have h := (ContinuousLinearEquiv.neg ℝ : Pos ≃L[ℝ] Pos).comp_right_fderiv (f := F) (x := x)
  have h2 : fderiv ℝ (fun w : Pos => F (-w)) x = -fderiv ℝ F (-x) := by
    rw [show (fun w : Pos => F (-w)) = F ∘ (ContinuousLinearEquiv.neg ℝ : Pos ≃L[ℝ] Pos) from rfl, h]
    ext v
    simp
  unfold gradient
  rw [h2, map_neg]

lemma sdy_velocityScore_rev (t₀ : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) :
    velocityScore (sdyRevG t₀ g) s z = -velocityScore g (t₀ - s) (sdyFlip z) := by
  unfold velocityScore
  by_cases h0 : g (t₀ - s) (sdyFlip z) = 0
  · have h1 : sdyRevG t₀ g s z = 0 := h0
    simp [h1, h0]
  · have h1 : ¬ sdyRevG t₀ g s z = 0 := h0
    rw [if_neg h1, if_neg h0]
    have hgc := sdy_gradient_comp_neg (fun v : Pos => Real.log (g (t₀ - s) (z.1, v))) z.2
    have e1 : (fun w : Pos => Real.log (sdyRevG t₀ g s (z.1, w))) =
        fun w : Pos => Real.log (g (t₀ - s) (z.1, -w)) := rfl
    rw [e1, hgc]
    rfl

end RieszChaos.ProofsB
