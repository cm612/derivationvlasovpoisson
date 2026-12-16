module

public import CoulombCutoff.Short.S2Log.Defs

/-!
# Transfer from independent points to the particles (`eq:transfer`)

Realises `eq:transfer` (rev4 (2.5), R4.2.7, R4.1.8), node A.S2.7: for a deterministic time `t`
and a set `S`, `P(Z(t) ∈ S, λ(t) ≤ Bp) ≤ e^{Bp} μ_t^{⊗N}(S)`.

Differs from the paper (D10, Q5): stated for every real `B` (the paper applies it with `2B`).
The law of `Z(t)` having density `F_N(t, ·)` (Liouville, A.I2.5) is a hypothesis `hlaw`, to be
discharged from `law_eq_withDensity_jointDensity`; the proof is then the one-line argument
`F_N ≤ e^{Bp} f_t^{⊗N}` on the event.  The probability is the `initialLaw`-measure (outer
measure, D3) of the event in the initial variable `Z₀`; `S` need not be measurable (the proof
uses `Measure.le_map_apply` and `withDensity_apply'`), which is what the stopping argument needs.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:transfer` (R4.2.7; A.S2.7):
`P(Z(t) ∈ S, λ(t) ≤ B p) ≤ e^{B p} μ_t^{⊗N}(S)`, `p = N^{7/50}`. -/
theorem transfer_bound {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N} {t : ℝ}
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)))
    (S : Set (Config N)) (b : ℝ) :
    initialLaw fin N {Z₀ | Φ t Z₀ ∈ S ∧ logRatio Φ f fin t Z₀ ≤ b * pScale N} ≤
      ENNReal.ofReal (Real.exp (b * pScale N)) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) S := by
  sorry

end CoulombCutoff
