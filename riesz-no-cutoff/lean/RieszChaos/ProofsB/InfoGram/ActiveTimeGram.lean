module

public import RieszChaos.ProofsB.InfoGram.ShortFramePullback
public import RieszChaos.ProofsB.InfoGram.CenteredGap

/-! # The observed score Gram is represented by the actual pullback -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The a.e. propagator representatives supplied by the pointwise
score equation suffice for the exact time-Fisher identity. -/
theorem infoGram_active_time_gram {T t R a : ℝ} {m : ℕ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hT : 0 ≤ T) (ht : t∈softTimeInterval T)
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (g : ParameterSpace (Fintype.card {z // z∈tbCentres R m})→Phase→ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m})) (he : g η=f t)
    (U : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
    (hScore : ∀ i,
      (U (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)) : Phase→ℝ)
        =ᵐ[vlasovMeasure f 0] fun z=>fisherScore g a η (Φ t 0 z) i) :
    fisherMatrix g a η=fun i j=>inner ℝ
      (U (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)))
      (U (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j))) := by
  have hg : Measurable (g η) := he.symm ▸ (hf.regularity.slice_contDiff t ht).continuous.measurable
  have hn (z : Phase) : 0 ≤ g η z := he.symm ▸ (SoftProfileCoulomb.positive_at hf ht z).le
  rw [infoGram_short_frame_fisher H hT ht g a η he hg hn]
  ext i j
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hScore i,hScore j] with z hi hj
  simp [RCLike.inner_apply,hi,hj,mul_comm]

end RieszChaos.ProofsB
