module

public import RieszChaos.ProofsB.SoftReverse.SdyReverse

/-! # The reversed particle flow (prefix `sdv4_`, H1 and the law identity of H4)

`sdv4_F Z = fun i => sdyFlip (Z i)` is the componentwise velocity reversal and
`sdv4_Sr S s Z = sdv4_F (S (-s) (sdv4_F Z))`.  `sdv4_flow` shows that this is again a regularised
particle flow; `sdv4_productLaw_map` is the image identity of the product laws. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The componentwise velocity reversal of a configuration. -/
def sdv4_F {N : ℕ} (Z : Config N) : Config N := fun i => sdyFlip (Z i)

/-- The reversed particle flow `S̃ s Z = F (S (-s) (F Z))`. -/
noncomputable def sdv4_Sr {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) (Z : Config N) : Config N :=
  sdv4_F (S (-s) (sdv4_F Z))

lemma sdv4_F_F {N : ℕ} (Z : Config N) : sdv4_F (sdv4_F Z) = Z :=
  funext fun i => sdy_flip_flip (Z i)

lemma sdv4_F_measurable {N : ℕ} : Measurable (sdv4_F (N := N)) :=
  measurable_pi_iff.2 fun i => sdyFlip_measurable.comp (measurable_pi_apply i)

/-- `F` as a continuous linear map on configurations. -/
noncomputable def sdv4_L (N : ℕ) : Config N →L[ℝ] Config N :=
  ContinuousLinearMap.pi fun i =>
    (sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap).comp (ContinuousLinearMap.proj i)

lemma sdv4_L_apply {N : ℕ} (Z : Config N) : sdv4_L N Z = sdv4_F Z := rfl

/-- `F` preserves the Lebesgue measure on configurations. -/
lemma sdv4_F_mp {N : ℕ} : MeasurePreserving (sdv4_F (N := N)) volume volume := by
  show MeasurePreserving (sdv4_F (N := N)) (Measure.pi fun _ : Fin N => (volume : Measure Phase))
    (Measure.pi fun _ : Fin N => (volume : Measure Phase))
  exact measurePreserving_pi (fun _ : Fin N => (volume : Measure Phase))
    (fun _ : Fin N => (volume : Measure Phase)) (f := fun _ => sdyFlip)
    (fun _ => sdy_flip_measurePreserving)

/-- The force of a reversed configuration: the acceleration depends on positions only. -/
lemma sdv4_acc_flip {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (Y : Config N) (i : Fin N) :
    regularisedAcceleration χ d (sdv4_F Y) i = regularisedAcceleration χ d Y i := by
  unfold regularisedAcceleration configPosition
  simp only [sdv4_F, sdyFlip_position]

/-- The vector field intertwines the flip with the sign change of the velocity. -/
lemma sdv4_regField_flip {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (Y : Config N) :
    regularisedParticleField χ d (sdv4_F Y) = sdv4_F ((-1 : ℝ) • regularisedParticleField χ d Y) := by
  funext i
  unfold regularisedParticleField
  rw [sdv4_acc_flip]
  simp [sdv4_F, sdyFlip, configVelocity, velocity]

lemma sdv4_deriv {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) (t : ℝ) (Z : Config N) :
    HasDerivAt (fun s : ℝ => sdv4_Sr S s Z) (regularisedParticleField χ d (sdv4_Sr S t Z)) t := by
  have h1 : HasDerivAt (fun s : ℝ => S (-s) (sdv4_F Z))
      ((-1 : ℝ) • regularisedParticleField χ d (S (-t) (sdv4_F Z))) t := by
    exact (hS.deriv (-t) (sdv4_F Z)).scomp t (hasDerivAt_neg t)
  have h2 := (sdv4_L N).hasFDerivAt.comp_hasDerivAt t h1
  have e : regularisedParticleField χ d (sdv4_Sr S t Z)
      = sdv4_L N ((-1 : ℝ) • regularisedParticleField χ d (S (-t) (sdv4_F Z))) := by
    rw [sdv4_L_apply]
    unfold sdv4_Sr
    exact sdv4_regField_flip χ d _
  rw [e]
  exact h2

/-- **H1.**  The reversed flow `S̃ s Z = F (S (-s) (F Z))` is a regularised particle flow with the
same `χ` and `d`. -/
theorem sdv4_flow {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) :
    IsRegularisedParticleFlow χ d (sdv4_Sr S) where
  zero := fun Z => by
    unfold sdv4_Sr
    rw [neg_zero, hS.zero, sdv4_F_F]
  measurable := fun t => sdv4_F_measurable.comp ((hS.measurable (-t)).comp sdv4_F_measurable)
  deriv := fun t Z => sdv4_deriv hS t Z
  flow_add := fun s t Z => by
    unfold sdv4_Sr
    rw [show -(s + t) = -s + -t by ring, hS.flow_add, sdv4_F_F]
  volume_preserving := fun t =>
    (sdv4_F_mp.comp (hS.volume_preserving (-t))).comp sdv4_F_mp

/-- The image of the product law of the reversed profile: `F` maps `productLaw g (t₀ - s) N` onto
`productLaw (sdyRevG t₀ g) s N`. -/
lemma sdv4_productLaw_map {N : ℕ} (g : ℝ → Phase → ℝ) (t₀ s : ℝ) :
    Measure.map (sdv4_F (N := N)) (productLaw g (t₀ - s) N)
      = productLaw (sdyRevG t₀ g) s N := by
  have hv : ∀ (f : ℝ → Phase → ℝ) (t : ℝ), oneParticleMeasure (f t) = vlasovMeasure f t :=
    fun _ _ => rfl
  unfold productLaw productMeasure
  simp only [hv]
  have hsf : ∀ i : Fin N, SigmaFinite ((vlasovMeasure g (t₀ - s)).map sdyFlip) := fun _ => by
    rw [← sdy_vlasovMeasure_rev]
    infer_instance
  simp only [sdy_vlasovMeasure_rev]
  exact (Measure.pi_map_pi (f := fun _ : Fin N => sdyFlip) (hμ := hsf)
    (fun _ => sdyFlip_measurable.aemeasurable))

end RieszChaos.ProofsB
