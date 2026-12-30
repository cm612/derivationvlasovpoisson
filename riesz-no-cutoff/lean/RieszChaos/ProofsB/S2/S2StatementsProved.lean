module

public import RieszChaos.Estimates.SignDefsPart1
public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.ProofsB.S2.S2CapF
public import RieszChaos.ProofsB.S2.S2CapM
public import RieszChaos.ProofsB.S2.S2CondM
public import RieszChaos.ProofsB.S2.S2QClose
public import RieszChaos.ProofsB.S2.S2QTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S2 targets, with proofs

Exact statements of `S2Statements.lean` closed by the S2 proof modules.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RieszChaos

theorem s2_conditional_Q_close_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            ‖predictionQ α χ row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              - rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t)
          ≤ C * lval ^ (1 + (row.d : ℝ)) :=
  s2_conditional_Q_close hbase hχ hrow hα hd2

theorem s2_conditional_M_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {chi : ℝ → ℝ} (hχ : SmoothCutoff chi) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
        ∫ z : Phase,
            predictionM row N lval (ξ.1 - z.1) (ξ.2 - z.2)
              ∂(vlasovMeasure f t)
          ≤ C * (N : ℝ) ^ η :=
  s2_conditional_M hbase hχ hrow hα hd2

theorem s2_conditional_Q_time_sq_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ w' : Phase,
        ∫ w : Phase,
            (∫ u in (0 : ℝ)..(signH row N),
                ‖predictionQ α χ row N lval
                  (position (Φ (s + u) 0 w) - position (Φ (s + u) 0 w'))
                  (velocity (Φ (s + u) 0 w) - velocity (Φ (s + u) 0 w'))‖
              ∂(volume : Measure ℝ)) ^ 2
          ∂(vlasovMeasure f 0)
          ≤ C * (N : ℝ) ^ η * signH row N :=
  s2_conditional_Q_time_sq hbase hframe hχ hrow hα hd2

theorem s2_caps_force_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ zi zk : Phase,
        ∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (Φ (s + u) s zi) - position (Φ (s + u) s zk))
              (velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zk))‖
          ∂(volume : Measure ℝ)
          ≤ C * lval ^ (-1 + (row.d : ℝ)) :=
  s2_caps_force hbase hframe hχ hrow hα hd2

theorem s2_caps_M_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ zi zk : Phase,
        ∫ u in (0 : ℝ)..(signH row N),
            predictionM row N lval
              (position (Φ (s + u) s zi) - position (Φ (s + u) s zk))
              (velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zk))
          ∂(volume : Measure ℝ)
          ≤ C * lval ^ (-2 + (row.d : ℝ)) :=
  s2_caps_M hbase hframe hχ hrow hα hd2

end RieszChaos
