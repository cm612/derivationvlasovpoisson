module

public import ChaosF.Section7.Proofs.SignedRepeatedSuffixCost

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- The same mixed-shell price when the inverse-cube interval is
before the near impulse interval. -/
theorem signed_repeated_prefix_cost {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c d : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c) (hcd : c ≤ d)
    (hW : Icc b d ⊆ paddedWindow T pad) (hsmall : Cf*(d-b)^2 ≤ 1/4)
    (μ : Measure Phase) [SFinite μ] (K q Q : ℝ) (hK : 0 ≤ K) (hq : 0 ≤ q) (hQ : 0 ≤ Q)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a)
    (x y : Phase) {ι κ : Type*} (I : Finset ι) (J : Finset κ) (r : ι → ℝ) (R : κ → ℝ)
    (hr : ∀ i∈I, 0 < r i) (hR : ∀ j∈J, 0 < R j) :
    let X := fun i z => ENNReal.ofReal (q/(r i)^2)*signedOcc φ a c d x (r i) z
    let Y := fun j z => ENNReal.ofReal (Q/(R j)^3)*signedOcc φ a b c y (R j) z
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    (∫⁻ z, (∑ i∈I, X i z)*(∑ j∈J, Y j z) ∂μ) ≤
      (I.card:ℝ≥0∞)*J.card*ENNReal.ofReal (q*Q*C) := by
  let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let A := fun i => signedOcc φ a c d x (r i)
  let B := fun j => signedOcc φ a b c y (R j)
  let X := fun i z => ENNReal.ofReal (q/(r i)^2)*A i z
  let Y := fun j z => ENNReal.ofReal (Q/(R j)^3)*B j z
  have hC : 0 ≤ C := by
    unfold C
    have := coarseMassK_nonneg Cf cf hf.C_pos.le
    have := hf.C_pos
    positivity
  have hA (i) (hi : i∈I) : Measurable (A i) :=
    (signed_occ_lintegral hf hφ ha hcd ((Icc_subset_Icc hbc le_rfl).trans hW)
      x (r i) (hr i hi) μ K hK hμ).1
  have hB (j) (hj : j∈J) : Measurable (B j) :=
    (signed_occ_lintegral hf hφ ha hbc ((Icc_subset_Icc le_rfl hcd).trans hW)
      y (R j) (hR j hj) μ K hK hμ).1
  have hm (i) (hi : i∈I) (j) (hj : j∈J) : Measurable (fun z => X i z*Y j z) :=
    (measurable_const.mul (hA i hi)).mul (measurable_const.mul (hB j hj))
  have hp (i) (hi : i∈I) (j) (hj : j∈J) : (∫⁻ z, X i z*Y j z ∂μ) ≤ ENNReal.ofReal (q*Q*C) := by
    exact signed_repeated_suffix_leaf μ (A i) (B j) (X i) (Y j) q Q C (r i) (R j)
      hq hQ hC (hr i hi) (hR j hj)
      (by
        have hs := signed_adjacent_occupation hf hφ ha hbc hcd hW hsmall μ K hK hμ y x
          (R j) (r i) (hR j hj) (hr i hi)
        have hs' : (∫⁻ z, B j z*A i z ∂μ) ≤
            ENNReal.ofReal (C*(min (r i) (R j))^3*(max (r i) (R j))^2) := by
          simpa only [A,B,signedOcc,C,min_comm (R j) (r i),max_comm (R j) (r i)] using hs
        simpa only [mul_comm (B j _) (A i _)] using hs')
      (fun _ => le_rfl) (fun _ => le_rfl) ((hA i hi).mul (hB j hj))
  change (∫⁻ z, (∑ i∈I, X i z)*(∑ j∈J, Y j z) ∂μ) ≤ _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [lintegral_finsetSum I (f:=fun i z => ∑ j∈J, X i z*Y j z)
    (fun i hi => Finset.measurable_sum _ (fun j hj => hm i hi j hj))]
  refine (Finset.sum_le_sum (fun i hi => show
      (∫⁻ z, ∑ j∈J, X i z*Y j z ∂μ) ≤ ∑ j∈J, ENNReal.ofReal (q*Q*C) from ?_)).trans_eq ?_
  · rw [lintegral_finsetSum J (f:=fun j z => X i z*Y j z) (hm i hi)]
    exact Finset.sum_le_sum fun j hj => hp i hi j hj
  · simp [C,nsmul_eq_mul,mul_assoc]

end ChaosF.S7
