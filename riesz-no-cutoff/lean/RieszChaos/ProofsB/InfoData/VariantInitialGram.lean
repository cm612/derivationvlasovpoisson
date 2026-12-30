module
public import RieszChaos.ProofsB.InfoData.VariantCentring
public import RieszChaos.ProofsB.InfoGram.ActiveInitialScore
public import RieszChaos.ProofsB.InfoGram.CenteredGap

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

theorem w1_variant_active_initial_gram {R a : ℝ} {m : ℕ} {f : ℝ→Phase→ℝ}
    (hp : ∀ z,0≤f 0 z) (hm : Measurable (f 0))
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (g : ParameterSpace (Fintype.card {z // z∈tbCentres R m})→Phase→ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m})) (he : g η=f 0)
    (hScore : ∀ i z,fisherScore g a η z i =
      bumpAt m (tbCen R m i) z - ∫ w,bumpAt m (tbCen R m i) w*g η w) :
    fisherMatrix g a η=infoGram_bumpMatrix (vlasovMeasure f 0) R m 1 := by
  let μ := vlasovMeasure f 0
  have hmean (i : Fin (Fintype.card {z // z∈tbCentres R m})) :
      (∫ w,bumpAt m (tbCen R m i) w*g η w) = ∫ w,bumpAt m (tbCen R m i) w ∂μ := by
    rw [w1_variant_vlasov_integral hp hm]
    congr 1
    funext w
    rw [he,smul_eq_mul,mul_comm]
  have hscore (i : Fin (Fintype.card {z // z∈tbCentres R m})) (z : Phase) :
      fisherScore g a η z i=centredBump μ m (tbCen R m i) z := by
    rw [hScore,hmean]
    rfl
  ext i j
  unfold fisherMatrix infoGram_bumpMatrix
  change (∫ z,fisherScore g a η z i*fisherScore g a η z j*g η z) =
    inner ℝ (infoGram_bumpLp μ m (tbCen R m i)) (infoGram_bumpLp μ m (tbCen R m j))
  simp_rw [hscore]
  unfold infoGram_bumpLp
  rw [smoothBoundedLp_inner]
  unfold measuredIntegralInner
  change _ = ∫ z,centredBump μ m (tbCen R m i) z*centredBump μ m (tbCen R m j) z ∂(vlasovMeasure f 0)
  rw [w1_variant_vlasov_integral hp hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>by simp only [he,smul_eq_mul]; ring


end RieszChaos.ProofsB
