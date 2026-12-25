module

public import RieszChaos.ProofsB.Mid.MidResidence

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A bounded shell contribution supported on active approaches costs the
shell duration, including the endpoints of the time window. No bound on
the absolute velocities is needed. -/
theorem mid_active_shell_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ r ν M : ℝ,0<r→0<ν→0≤M→
      ∀ b : ℝ→ℝ≥0∞,
      (∀ u, b u ≤ ({u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun _=>ENNReal.ofReal M) u) →
      ∫⁻ u, b u ≤ ENNReal.ofReal (M*(10*r/ν)) := by
  obtain ⟨L₀,hL₀,H⟩ := mid_active_residence hbase hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' r ν M hr hν hM b hb
  let E : Set ℝ := {u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖}
  have hE : volume E≤ENNReal.ofReal (10*r/ν) :=
    H s hs L hL hLL₀ htime z z' r ν hr hν
  calc
    ∫⁻ u, b u ≤ ∫⁻ u, E.indicator (fun _=>ENNReal.ofReal M) u := lintegral_mono hb
    _ ≤ ENNReal.ofReal M * volume E := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (10*r/ν) := mul_le_mul_of_nonneg_left hE bot_le
    _ = ENNReal.ofReal (M*(10*r/ν)) := (ENNReal.ofReal_mul hM).symm

end RieszChaos.ProofsB
