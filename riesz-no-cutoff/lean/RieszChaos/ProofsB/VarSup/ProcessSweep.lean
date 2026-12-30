module

public import RieszChaos.ProofsB.VarSup.OverlapVersion
public import RieszChaos.ProofsB.VarSup.ProcessData

/-! # A countable family of terminal times for the stopped estimate (TeX 605–640) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- For each terminal time, only the earlier segment needs a derivative. -/
structure VarSupSweep (T : ℝ) (n : ℕ) where
  F : processTimeInterval T → ℝ → Config n → ℝ
  G : processTimeInterval T → ℝ → Config n → ℝ
  measurable : ∀ t : processTimeInterval T, ∀ s ∈ Icc (0 : ℝ) (t : ℝ), Measurable (F t s)
  continuous : ∀ (t : processTimeInterval T) z, IsCollisionFree z → ContinuousOn (fun s => F t s z) (Icc 0 (t : ℝ))
  deriv : ∀ (t : processTimeInterval T) z, IsCollisionFree z → ∀ s ∈ Ioo 0 (t : ℝ),
    HasDerivAt (fun r => F t r z) (G t s z) s

variable {n : ℕ}

/-- A measurable derivative on the relevant open interval. -/
theorem varSup_sweep_version (A : VarSupSweep T n) (t : processTimeInterval T) :
    ∃ H : ℝ → Config n → ℝ, Measurable (Function.uncurry H) ∧
      ∀ z, IsCollisionFree z → ∀ s ∈ Ioo 0 (t : ℝ), H s z = A.G t s z := by
  by_cases ht : 0 < (t : ℝ)
  · exact varSup_overlap_version ht (EcS.ecs_measurableSet_free n)
      (A.F t) (A.G t) (A.measurable t) (A.continuous t) (A.deriv t)
  refine ⟨fun _ _ => 0,measurable_const,?_⟩
  exact fun _ _ _ hs => False.elim (ht (hs.1.trans hs.2))

end RieszChaos.ProofsB
