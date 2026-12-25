module

public import ChaosF.Section7.Proofs.CurShiftJointLaw
public import ChaosF.Section7.Proofs.ArrHatJoin

/-! # Recover a measurable joint good set for the colour averaging -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

def w2_hat_JointGood {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (a : ℝ)
    (μ : Measure Ω) (G : Set Ω) : Prop :=
  MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))

/-- The hatted exceptional law and the conditional defects give a
joint defect of at most twice either one. This is the reverse direction
needed to average the external-source palette. -/
theorem w2_hat_joint_good_of_off {F : Pred} {N : ℕ} {s a : ℝ} (P : Prof) (hP : P.Ok)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N s z))
    (hp : 1 ≤ likelihoodScale N) {Q : Config N → (Fin N → Pos) → Prop}
    (H : F.OffGood N s (a+1) Q) :
    ∃ G : Set (Config N × (Fin N → Pos)), w2_hat_JointGood N a (curJointLaw F N s) G ∧
      ∀ p ∈ G, Q p.1 p.2 := by
  obtain ⟨G,hG,hQ,B,hB,hbad,hcond⟩ := H
  let μ := Measure.pi (fun _ : Fin N => F.hatLaw N s)
  letI : IsProbabilityMeasure (F.hatLaw N s) := hhat
  let e := ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N))
  refine ⟨G,⟨hG,?_⟩,hQ⟩
  rw [cur_joint_apply s P hP Bs T pad Cf cf hF hhat hprob _ hG.compl]
  have hstep : (∫⁻ Zh, (Measure.pi fun i => F.offLaw N s (Zh i)) {ξ | (Zh,ξ) ∈ Gᶜ} ∂μ) ≤
      ∫⁻ Zh, e + Bᶜ.indicator (fun _ => (1:ℝ≥0∞)) Zh ∂μ := by
    apply lintegral_mono
    intro Zh
    dsimp only
    by_cases hz : Zh ∈ B
    · rw [indicator_of_notMem (show Zh ∉ Bᶜ by simpa),add_zero]
      exact hcond Zh hz
    · rw [indicator_of_mem (show Zh ∈ Bᶜ from hz)]
      letI (i : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hprob _
      exact (prob_le_one : (Measure.pi fun i => F.offLaw N s (Zh i)) _ ≤ 1).trans
        (le_add_of_nonneg_left bot_le)
  refine hstep.trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator hB.compl,
    setLIntegral_const,measure_univ,mul_one,one_mul]
  change e + (Measure.pi fun _ : Fin N => F.hatLaw N s) Bᶜ ≤ _
  rw [add_comm e]
  exact (add_le_add_left hbad e).trans (confidence_two (a:=a) le_rfl hp)

end ChaosF.Proofs
