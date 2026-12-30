module

public import RieszChaos.ProofsB.M3.CorrectionLocal

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Admissible continuations, with the characteristic maps included. -/
abbrev mthree_continuation (α T : ℝ) :=
  {q : (ℝ → Phase → ℝ) × (ℝ → ℝ → Phase → Phase) //
    BaseProfile α T q.1 ∧ IsVlasovCharacteristicFamily α T q.1 q.2}

/-- Extend the truncated correction by observing the profile only up to the
longer of the two terminal times. The input may be arbitrary. -/
noncomputable def mthree_observed {N : ℕ} (N₀ : ℕ) (δ α T : ℝ)
    (χ : ℝ → ℝ) (sc : MidScales) (g : ℝ → Phase → ℝ) : ConfigObservable N :=
  mthree_history (max (sc.h N) (sc.L N)) (fun q : mthree_continuation α T => q.val.1)
    (fun q => mthree_correction N₀ δ α T q.val.1 q.val.2 χ sc) g

theorem mthree_observed_eq {N N₀ : ℕ} {δ α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {sc : MidScales}
    (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hsc : N₀ ≤ N → MidPhysicalScales sc N) :
    EqOn (mthree_observed (N := N) N₀ δ α T χ sc f)
      (mthree_correction N₀ δ α T f Φ χ sc) (profileTimeInterval T) := by
  let q : mthree_continuation α T := ⟨(f,Φ),hf,hΦ.characteristics⟩
  refine mthree_history_recovers
    (data := fun i : mthree_continuation α T => i.val.1)
    (P := fun i => mthree_correction (N := N) N₀ δ α T i.val.1 i.val.2 χ sc)
    (L := max (sc.h N) (sc.L N)) ?_ q
  intro i j r hr he
  exact mthree_correction_local δ i.property.1 i.property.2 j.property.2 hsc hr
    (he.mono (Icc_subset_Icc hr.1 le_rfl))

/-- The strict margin gives equality of the transported derivatives at the
right endpoint even for a non-admissible second input. -/
theorem mthree_observed_local {N N₀ : ℕ} {δ α T H r s : ℝ}
    {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {sc : MidScales}
    (hl : max (sc.h N) (sc.L N) < H) (hrs : r ≤ s) (hr : r ∈ profileTimeInterval T)
    (he : EqOn f g (Icc 0 (s+H))) (S : ℝ → Config N → Config N) (Z : Config N) :
    let P := mthree_observed (N := N) N₀ δ α T χ sc
    P f r = P g r ∧ particleTransportDerivative T S (P f) r Z =
      particleTransportDerivative T S (P g) r Z :=
  mthree_history_transport
    (data := fun i : mthree_continuation α T => i.val.1)
    (P := fun i => mthree_correction (N := N) N₀ δ α T i.val.1 i.val.2 χ sc)
    hl hrs hr he S Z

end RieszChaos.ProofsB
