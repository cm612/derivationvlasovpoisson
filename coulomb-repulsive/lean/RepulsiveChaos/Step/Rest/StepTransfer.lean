module
public import RepulsiveChaos.Step.Rest.LargeComponents

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Both endpoints of the finite step family, with one extra mesh power. -/
noncomputable def stepEndpoints (steps : Finset (ℝ × ℝ)) : Finset ℝ :=
  steps.image Prod.fst ∪ steps.image Prod.snd

theorem stepEndpoints_facts {N : ℕ} (hN : 2≤N) (tuning : StepTuning) (T : ℝ) (K : ℕ)
    (steps : Finset (ℝ × ℝ)) (hcard : steps.card≤N^K) (hdata : StepData tuning T N steps) :
    (∀ t∈stepEndpoints steps,t∈Icc 0 T) ∧ (stepEndpoints steps).card≤N^(K+1) ∧
    ∀ ab∈steps, ab.1∈stepEndpoints steps ∧ ab.2∈stepEndpoints steps := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp h
      exact (hdata ab hab).1
    · obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp h
      have hp := hdata ab hab
      exact ⟨hp.1.1.trans hp.2.1.1,hp.2.1.2⟩
  · unfold stepEndpoints
    calc
      _ ≤ (steps.image Prod.fst).card+(steps.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ N^K+N^K := add_le_add (Finset.card_image_le.trans hcard) (Finset.card_image_le.trans hcard)
      _ ≤ N^(K+1) := by rw [pow_succ,← mul_two]; exact Nat.mul_le_mul_left _ hN
  · intro ab hab
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab,hab,rfl⟩)⟩

/-- Restrict a sample-good event to the full-measure entire trajectories. -/
theorem sampleGood_inter_goodInitial {N : ℕ} (hN : 1≤N) {δ σ T pad Cd cd : ℝ}
    (hσ : 0<σ) (hσ' : σ<1) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {c C : ℝ} {G : Set (Config N)} (hG : SampleGood δ c C (productLaw f 0 N) G) :
    SampleGood δ c C (productLaw f 0 N) (G∩goodInitial δ σ) := by
  have hgood := goodInitial_characterize (δ:=δ) hN hσ hσ'
  have hnull : productLaw f 0 N ((goodInitial (N:=N) δ σ)ᶜ) = 0 := by
    have hfm : Measurable (f 0) := (reference_slice_smooth hf (stop_padded hf ⟨le_rfl,hf.T_pos.le⟩)).continuous.measurable
    have hprod : productLaw f 0 N =
        (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
      CoulombCutoff.initialLaw_eq_withDensity hfm
    rw [hprod]
    exact withDensity_absolutelyContinuous _ _ hgood.2.2.1
  refine ⟨hG.1.inter hgood.2.1,?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ?_
  rw [hnull,add_zero]
  exact hG.2

end RepulsiveChaos.StepRest
