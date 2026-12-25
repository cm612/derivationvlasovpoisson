module

public import RepulsiveChaos.Long.End.Scaling
public import RepulsiveChaos.Long.Observations

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set

/-- Pointwise occupation input, definitionally the frozen exterior occupation predicate. -/
def OccupationData {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
    localCountM full.paths 1 t (full.embed i)-localCountM a 1 t i ≤ C*(logScale p.N)^4

theorem block_work_rescaled_of (delta sigma B Cocc Cscore Cbump Cext : ℝ)
    (hdelta : 0 < delta)
    (hPrefix : ∃ Ci : ℝ, 0 < Ci ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(5/12:ℝ) → ∀ full : FullStress p a, full.Valid p a →
      OccupationData p a full Cocc → prefixInput p a (delta/4) Ci)
    (hGrowing : ∀ Ci, 0 < Ci → GrowingWorkInput 5 delta sigma B (delta/4) Ci Cscore)
    (hRemovable : ∀ Ci, 0 < Ci → RemovableWorkInput 5 delta sigma B (delta/4) Ci Cbump Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → p.lam=localLambda delta p.N →
    ∀ full : FullStress p a, full.Valid p a → OccupationData p a full Cocc →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      let W := bumpW delta p.N
      let s := scatterS delta p.N
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  let Ready {n : ℕ} (p : StressParams) (a : StressPaths n) : Prop :=
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) ∧ ∃ full : FullStress p a, full.Valid p a ∧ OccupationData p a full Cocc
  have hpref :
      ∃ Ci : ℝ, 0 < Ci ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
        fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
        Ready p a → prefixInput p a (delta/4) Ci := by
    obtain ⟨Ci,hCi,N₀,h⟩ := hPrefix
    exact ⟨Ci,hCi,N₀,fun p a hp hN ha ⟨hT,full,hf,ho⟩ => h p a hp hN ha hT full hf ho⟩
  obtain ⟨C,hC,N₀,h⟩ := LongEnd.block_work_of_inputs delta sigma B Cscore Cbump Cext (@Ready) hdelta hpref
    hGrowing hRemovable
  exact ⟨C,hC,N₀,fun p a hp hN ha hT hlam full hf ho =>
    h p a hp hN ha hlam ⟨hT,full,hf,ho⟩⟩

end RepulsiveChaos.LongEnd
