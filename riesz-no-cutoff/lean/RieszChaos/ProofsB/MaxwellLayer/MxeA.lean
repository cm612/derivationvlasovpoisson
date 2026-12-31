module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # The energy step: the clamped-time repair and the reduction to the time interval

`StepEnergy` quantifies over all time-slices `f t`, including `t ∉ [0, T+1]`, where a profile is
unconstrained; the measurability claim on all of `ℝ × Config N` can then fail. The repair clamps
the time to `[0, T+1]`. On the interval the clamped observable is `W`, so the transport
derivative is unchanged. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The energy correction with the time clamped to the interval `[0, T+1]`. -/
noncomputable def Wclamp (T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (τ r : ℝ) (N : ℕ) :
    ConfigObservable N :=
  fun s => W f χ τ r N (min (max s 0) (T + 1))

/-- The repaired energy step: the clamped energy is measurable, transported, and its transport
derivative is `B_s(velocity, ∇Y)`. -/
def StepEnergy' : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
    ∀ τ r : ℝ, 0 < r → r ≤ τ →
      Measurable (Function.uncurry (Wclamp T f χ τ r N)) ∧
      TransportDifferentiable T S (Wclamp T f χ τ r N) ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ Z : Config N, IsCollisionFree Z →
        particleTransportDerivative T S (Wclamp T f χ τ r N) s Z =
          B f s velocity (gradient (Y χ τ r)) Z

/-- On the time interval the clamped energy is the energy. -/
theorem mxe_clamp_eq (T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (τ r : ℝ) (N : ℕ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    Wclamp T f χ τ r N s Z = W f χ τ r N s Z := by
  obtain ⟨h0, h1⟩ := hs
  unfold Wclamp
  rw [max_eq_left h0, min_eq_left h1]

/-- The transport derivative of the clamped energy equals that of the energy at every time of the
interval, since both observables agree on `profileTimeInterval T`. -/
theorem mxe_clamp_derivWithin (T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (τ r : ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (s : ℝ) (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    particleTransportDerivative T S (Wclamp T f χ τ r N) s Z =
      particleTransportDerivative T S (W f χ τ r N) s Z := by
  unfold particleTransportDerivative
  apply derivWithin_congr
  · intro t ht
    exact mxe_clamp_eq T f χ τ r N ht _
  · exact mxe_clamp_eq T f χ τ r N hs _

end ProofsB.Mxw
end RieszChaos
