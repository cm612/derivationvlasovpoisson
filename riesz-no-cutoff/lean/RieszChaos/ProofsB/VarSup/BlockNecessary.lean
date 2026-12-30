module

public import RieszChaos.ProofsB.VarSup.ShiftNecessary
public import RieszChaos.ProofsB.VarSup.LossStrict

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Asymptotics

namespace RieszChaos.ProofsB

/-- At a fixed positive time, convergence of the Gaussian comparisons on
subsequences with nonempty samples forces the sample fraction to vanish. -/
theorem varSup_block_necessary {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α ∧ α < 2) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    letI := D.finiteMeasure
    ∀ (ν : ℕ → Measure (ℕ → ℝ)) (η : Measure (ℕ → ℝ)),
      (∀ n, GaussianCoordinateLaw B.b (1 + ((k n : ℝ) / (n : ℝ)) •
        (centredSigmaOperator D t
          (mem_profileTimeInterval_of_mem_processTimeInterval ⟨ht.1.le, ht.2⟩) - 1)) (ν n)) →
      GaussianCoordinateLaw B.b 1 η →
      (∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, 1 ≤ k (φ n)) →
        Tendsto (fun n => tvDistPaper (ν (φ n)) η) atTop (𝓝 0)) →
      (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  letI := D.finiteMeasure
  intro ν η hν hη htv
  by_contra hbad
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
  have htime : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  obtain ⟨φ, _, _, d, hφ, hkφ, _, _, _, hd, _, _, hdlim⟩ :=
    varSup_shift_compact (T := T) (δ := t) (fun _ => 0) (fun _ => t)
      (fun _ => hzero) (fun _ => htime) (fun _ => by simp) k hk hbad
  let C := centredSigmaOperator D t (mem_profileTimeInterval_of_mem_processTimeInterval htime)
  have hnontriv : C ≠ 1 := varSup_loss_subcritical ha hf D ht
  apply hnontriv
  exact varSup_shift_fraction B (fun _ => C) C _ d hd (ν ∘ φ) η
    (fun n => hν (φ n)) hη tendsto_const_nhds hdlim (htv φ hφ hkφ)

end RieszChaos.ProofsB
