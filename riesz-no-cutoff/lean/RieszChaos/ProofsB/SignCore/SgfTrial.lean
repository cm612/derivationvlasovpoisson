module

public import RieszChaos.ProofsB.Cut.SignedScore
public import RieszChaos.ProofsB.Sign.FlowCongr
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Setting.LinearisedNodes
public import RieszChaos.Setting.ParticleFlow

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped InnerProductSpace

/-- A characteristic family which is at the same time the clamped characteristic
family of the Riesz Vlasov field and a Vlasov frame. The frame property is
transferred from `exists_vlasovFrame` through the agreement of all characteristic
families on the profile strip. -/
theorem sgf_flow_exists {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) :
    ∃ flow : IndependentVlasovFlow α T f, IsVlasovFrame α T f flow.Φ ∧
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ := by
  obtain ⟨Φc, hchar, hcont, hclamp⟩ := cut_exists_clamped_characteristic hα hf
  obtain ⟨Φf, hframe⟩ := exists_vlasovFrame hf.toBaseProfile hα
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hEq := characteristic_eq_on_profile hf.toBaseProfile hchar hframe.characteristics
  refine ⟨⟨Φc, hchar, hcont.measurable⟩, ?_, hclamp⟩
  show IsVlasovFrame α T f Φc
  refine
    { characteristics := hchar
      pushes_measure := ?_
      pushes_measure_backward := ?_ }
  · intro t ht
    have heq : Φc t 0 = Φf t 0 := funext fun z => hEq t ht 0 h0 z
    rw [heq]
    exact hframe.pushes_measure t ht
  · intro t ht
    have heq : Φc 0 t = Φf 0 t := funext fun z => hEq 0 h0 t ht z
    rw [heq]
    exact hframe.pushes_measure_backward t ht

/-- The score trial built from the hypotheses of `lemma_sign`: the law is `f`
at every particle number, the symbol is the velocity score of `f`, and the flow
is the clamped frame flow. -/
noncomputable def sgf_trial {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) : CutTrial :=
  { α := α
    T := T
    g := f
    F := fun _ => f
    a := fun _ => velocityScore f
    χ := χ
    row := row
    flow := Classical.choose (sgf_flow_exists hα hf)
    S := fun N => Classical.choose (exists_rieszParticleFlow α hα N)
    hα := hα
    hrow := hrow
    hd := hd
    hχ := hχ
    hS := fun N => Classical.choose_spec (exists_rieszParticleFlow α hα N)
    hT := hf.hT
    meas := fun _ _ s hs => (hf.toBaseProfile.schwartz.contDiff s hs).continuous.measurable
    prob := fun _ _ s hs =>
      hf.toBaseProfile.isProbabilityMeasure_vlasovMeasure
        (Classical.choose_spec (sgf_flow_exists hα hf)).1 hs
    frame := (Classical.choose_spec (sgf_flow_exists hα hf)).1
    clamped := (Classical.choose_spec (sgf_flow_exists hα hf)).2
    regime := Or.inl ⟨fun _ => rfl, hf.toBaseProfile, Or.inl ⟨hf, fun _ => rfl⟩⟩ }

/-- The score trial is a score trial in the sense of `cut_is_score`. -/
theorem sgf_trial_isScore {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    cut_is_score (sgf_trial hα hf row hrow hd χ hχ) :=
  ⟨hf, fun _ => rfl, fun _ => rfl⟩

/-- On a score trial, the signed product of the trial flow is the product of the
trial block values. -/
theorem sgf_prod_cut (D : CutTrial) (hD : cut_is_score D) (n : ℕ) {N r : ℕ}
    (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) D.T) (b : Fin r → SignBlock N)
    (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Icc (0 : ℝ) (signH D.row N)) (Z : Config N) :
    signProduct D.row D.χ D.flow n b s u Z =
      ∏ e, cut_block_value D n (b e) s (u e) Z := by
  unfold signProduct
  exact Finset.prod_congr rfl fun e _ => (cut_block_score D hD hN hs (hu e) (b e) Z).symm

end RieszChaos.ProofsB
