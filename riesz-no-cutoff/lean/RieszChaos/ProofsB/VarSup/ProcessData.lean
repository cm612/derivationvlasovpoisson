module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Stopped path estimates used for the process limit (TeX 600–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {T : ℝ} {E : Type} [MetricSpace E]

/-- The prefix includes the first hitting time itself. -/
def VarSupPrefix (l : E → ℝ) (M : ℝ) (x : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) : Prop :=
  ∀ u < t, l (x u) < M

/-- A uniform modulus in probability, up to the first hit of each barrier. -/
def VarSupStoppedModulus (l : E → ℝ) (μ : (n : ℕ) → Measure (Config n))
    (X : (n : ℕ) → Config n → C(Icc (0 : ℝ) T, E)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, μ n {z | ∃ s t, s ≤ t ∧
      VarSupPrefix l M (X n z) t ∧ dist s t < r ∧ ε < dist (X n z s) (X n z t)} ≤ δ

/-- At any fixed grid, use *joint* approximations driven by the same
initial sample. Only values on the stopped prefix are tested for the
particle paths. The approximants themselves are unstopped. -/
def VarSupStoppedGrid [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type} [MeasurableSpace Ω] (l : E → ℝ)
    (μ : (n : ℕ) → Measure (Config n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : (n : ℕ) → Config n → C(Icc (0 : ℝ) T, E))
    (Y : Ω → C(Icc (0 : ℝ) T, E)) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ (d : ℕ) (g : Fin d → Icc (0 : ℝ) T),
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ (F : (n : ℕ) → Config n → Fin d → E) (G : Ω → Fin d → E),
        TendstoInDistribution F atTop G μ ν ∧
        ν {z | ∃ i, ε < dist (G z i) (Y z (g i))} ≤ δ ∧
        ∀ᶠ n in atTop, μ n {z | ∃ i, VarSupPrefix l M (X n z) (g i) ∧
          ε < dist (F n z i) (X n z (g i))} ≤ δ

theorem varSup_prefix_mono {l : E → ℝ} {M : ℝ} {x : C(Icc (0 : ℝ) T, E)}
    {s t : Icc (0 : ℝ) T} (h : VarSupPrefix l M x t) (hst : s ≤ t) :
    VarSupPrefix l M x s := fun u hu => h u (hu.trans_le hst)

end RieszChaos.ProofsB
