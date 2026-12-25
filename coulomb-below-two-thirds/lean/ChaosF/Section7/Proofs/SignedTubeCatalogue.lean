module

public import ChaosF.Section7.Proofs.SignedMeasurableTube
public import ChaosF.Section7.Proofs.SignedReferenceGrid

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Real-valued mass bound for the enlarged, measurable tube test used
in the finite placement catalogue. -/
theorem signed_tube_test_probability {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {s a b y u : ℝ}
    (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad)
    (hsmall : Cf*(b-a)^2 ≤ 1/4) (hy : 0 < y) (hu : 0 < u) (hyu : y ≤ (b-a)*u)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s) (z : Phase) :
    μ.real (signedTubeTest φ s a b y u z) ≤
      (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
        ((b-a)*y^2*u*min 1 (u^3)) := by
  have hhy : 3*y ≤ (b-a)*(3*u) := by linarith
  have hb : 0 ≤ b-a := by
    by_contra! hh
    exact hy.not_ge (hyu.trans (mul_nonpos_of_nonpos_of_nonneg hh.le hu.le))
  have hm : min 1 ((3*u)^3) ≤ 27*min 1 (u^3) := by
    rcases le_total (u^3) 1 with h | h
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans_eq (by ring)
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by norm_num)
  have hC : 0 ≤ coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2 :=
    add_nonneg (coarseMassK_nonneg Cf cf hf.C_pos.le) (mul_nonneg hf.C_pos.le (sq_nonneg _))
  have hM : 0 ≤ min 1 (u^3) := le_min zero_le_one (by positivity)
  have hbound := (measure_mono (signed_tube_test_subset_larger_hit (φ:=φ) (s:=s) (a:=a) (b:=b)
    hy hu z)).trans (signed_tube_mass hf hφ hs hab hsmall (by positivity) (by positivity)
      hhy μ K hK hμ z)
  refine ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hbound).trans ?_
  have hpos : 0 ≤ 216*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
    ((b-a)*(3*y)^2*(3*u)*min 1 ((3*u)^3)) := by
    have : 0 ≤ min 1 ((3*u)^3) := le_min zero_le_one (by positivity)
    positivity
  rw [ENNReal.toReal_ofReal hpos]
  calc
    _ ≤ 216*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
        ((b-a)*(3*y)^2*(3*u)*(27*min 1 (u^3))) := by gcongr
    _ = _ := by ring

/-- Every tube in the phase box is tested by a member of the phase grid,
using only a factor two in the two radii. -/
theorem signed_catalogue_covers {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {a h δ X V y u : ℝ}
    (ha : a∈paddedWindow T pad) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hcov : Icc a (a+h) ⊆ paddedWindow T pad) (hsmall : Cf*h^2 ≤ 1/4)
    (hδ : 0 < δ) (hy : 0 < y) (hu : 0 < u) (hyu : y ≤ h*u)
    (hδy : Real.exp (1+Cf)*δ ≤ y) (hδu : Real.exp (1+Cf)*δ ≤ u)
    (z : Phase) (hX : ‖z.1‖ ≤ X) (hV : ‖z.2‖ ≤ V) :
    ∃ g ∈ signedPhaseGrid δ X V,
      {w | ∃ t∈Icc a (a+h), ‖(φ t a z).1-(φ t a w).1‖ ≤ y ∧
        ‖(φ t a z).2-(φ t a w).2‖ ≤ u} ⊆ signedTubeTest φ a a (a+h) (2*y) (2*u) g := by
  obtain ⟨g,hg,hcovg⟩ := signed_reference_tube_grid hf.toRepulsive hφ ha hh hh₁ hcov hδ z hX hV
  refine ⟨g,hg,(hcovg y u).trans ?_⟩
  refine (show {w | ∃ t∈Icc a (a+h), ‖(φ t a g).1-(φ t a w).1‖ ≤ y+Real.exp (1+Cf)*δ ∧
      ‖(φ t a g).2-(φ t a w).2‖ ≤ u+Real.exp (1+Cf)*δ} ⊆
      {w | ∃ t∈Icc a (a+h), ‖(φ t a g).1-(φ t a w).1‖ ≤ 2*y ∧
        ‖(φ t a g).2-(φ t a w).2‖ ≤ 2*u} from ?_).trans ?_
  · rintro w ⟨t,ht,hx,hv⟩
    exact ⟨t,ht,by linarith,by linarith⟩
  · have he : a+h-a=h := by ring
    exact signed_tube_hit_subset_test hf.toRepulsive hφ ha hcov (by linarith) (by positivity)
      (by positivity) (by rw [he]; linarith) (by rwa [he]) g

end ChaosF.S7
