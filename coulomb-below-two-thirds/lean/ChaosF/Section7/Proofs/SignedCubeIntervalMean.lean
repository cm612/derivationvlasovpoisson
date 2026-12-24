module

public import ChaosF.Section7.Proofs.SignedCubeShellEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- The inverse-cube first moment pays the length of the actual interval,
not a uniform bound for the whole horizon. This is the overlapping
portion of the repeated-source restoration edge. -/
theorem signed_cube_interval_mean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c)
    (hW : Icc b c ⊆ paddedWindow T pad)
    (R Q : ℝ) (hQ : 0 ≤ Q) (hR : 0 < R) (hR₁ : R ≤ 1) (l : ℕ)
    (hl : 1/R ≤ (2:ℝ)^l) (x : Phase)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a) :
    (∫⁻ z, ENNReal.ofReal (Q*∫ t in Icc b c, ((R+‖(φ t a z).1-(φ t a x).1‖)^3)⁻¹) ∂μ) ≤
      ENNReal.ofReal Q * volume (Icc b c) *
        (1 + ((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8*K*coarseMassK Cf cf)) := by
  let I := Finset.range (l+1)
  let r := fun j : ℕ => 1/(2:ℝ)^j
  let v := volume (Icc b c)
  let A := fun j => signedOcc φ a b c x (r j)
  let W := fun j z => ENNReal.ofReal (8/(r j)^3)*A j z
  have hm (j) := signed_occ_lintegral hf hφ ha hbc hW x (r j) (by unfold r; positivity) μ K hK hμ
  have hWm (j) : Measurable (W j) := measurable_const.mul (hm j).1
  have hsum : Measurable (fun z => ∑ j∈I, W j z) := Finset.measurable_sum _ (fun j _ => hWm j)
  refine (lintegral_mono (fun z => signed_cube_shell_envelope hφ ha hbc hW R Q hQ hR hR₁ l hl z x)).trans ?_
  change (∫⁻ z, ENNReal.ofReal Q*(v+∑ j∈I, W j z) ∂μ) ≤ _
  have htot : Measurable (fun z => v+∑ j∈I, W j z) := measurable_const.add hsum
  rw [lintegral_const_mul _ htot,lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_finsetSum I (f:=W) (fun j _ => hWm j)]
  have hmean (j) : (∫⁻ z, W j z ∂μ) ≤ ENNReal.ofReal (8*K*coarseMassK Cf cf)*v := by
    unfold W
    rw [lintegral_const_mul _ (hm j).1]
    refine (mul_le_mul_of_nonneg_left (hm j).2 bot_le).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have hr : 0 < r j := by unfold r; positivity
    field_simp [hr.ne']
  calc
    _ ≤ ENNReal.ofReal Q*(v+ ∑ _j∈I, ENNReal.ofReal (8*K*coarseMassK Cf cf)*v) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun j _ => hmean j) _) bot_le
    _ = _ := by simp [I,nsmul_eq_mul,v,mul_add,add_mul,mul_assoc,mul_left_comm,mul_comm]

end ChaosF.S7
