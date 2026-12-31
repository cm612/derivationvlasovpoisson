module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointCore
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Endpoint reduction: a phase-valued family whose velocity is a boundary
value plus an interval integral of an integrable forcing and whose position is
the interval integral of its velocity is continuous on `[0,H]`.  No
differentiability of the forcing is required. -/
lemma m3_continuousOn_of_velocity_position_eq
    {H : ℝ} (hH : 0 ≤ H) {B : Pos} {G : ℝ → Pos} {V : ℝ → Phase}
    (hG : IntervalIntegrable G volume (0 : ℝ) H)
    (hvel : ∀ u ∈ Set.Icc (0 : ℝ) H,
      velocity (V u) = B + ∫ r in (0 : ℝ)..u, G r)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) H,
      position (V u) = ∫ r in (0 : ℝ)..u, velocity (V r)) :
    ContinuousOn V (Set.Icc (0 : ℝ) H) := by
  have hprimG : ContinuousOn (fun u : ℝ => ∫ r in (0 : ℝ)..u, G r)
      (Set.Icc (0 : ℝ) H) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hG
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := H))
    simpa [Set.uIcc_of_le hH] using h
  have hvelExplicit : ContinuousOn (fun u : ℝ =>
      B + ∫ r in (0 : ℝ)..u, G r) (Set.Icc (0 : ℝ) H) :=
    continuousOn_const.add hprimG
  have hvelCont : ContinuousOn (fun u : ℝ => velocity (V u))
      (Set.Icc (0 : ℝ) H) :=
    hvelExplicit.congr (fun u hu => hvel u hu)
  have hvelInt : IntervalIntegrable (fun u : ℝ => velocity (V u)) volume
      (0 : ℝ) H := hvelCont.intervalIntegrable_of_Icc hH
  have hprimV : ContinuousOn (fun u : ℝ =>
      ∫ r in (0 : ℝ)..u, velocity (V r)) (Set.Icc (0 : ℝ) H) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hvelInt
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := H))
    simpa [Set.uIcc_of_le hH] using h
  have hposCont : ContinuousOn (fun u : ℝ => position (V u))
      (Set.Icc (0 : ℝ) H) :=
    hprimV.congr (fun u hu => hpos u hu)
  simpa [position, velocity] using hposCont.prodMk hvelCont

/-- On the clamped flow, the successor `continuous_variation` field of the
background step identity follows from the velocity/position identity fields
once the derivative forcing is interval integrable.  Thus the only genuinely
new endpoint continuity input is the base layer `t = 0`, supplied by
`m3_clamped_base_backgroundVariation_continuousOn`. -/
theorem m3_clamped_backgroundVariation_succ_continuousOn_of_eqs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (_hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N) (Z : Config N)
    (hvel : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
        m7BackgroundStepBoundary α χ row N i j k
            (m7BackgroundStepLval row n t N) Z +
          ∫ r in (0 : ℝ)..u,
            m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
        ∫ r in (0 : ℝ)..u,
          velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z))
    (hG : IntervalIntegrable
      (fun r : ℝ => m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
      volume (0 : ℝ) (signH row N)) :
    ContinuousOn (fun u : ℝ =>
      backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hH : 0 ≤ signH row N := (signH_pos'' row (by omega)).le
  exact m3_continuousOn_of_velocity_position_eq hH hG hvel hpos

end RieszChaos.ProofsB.S11Migrate.M7
