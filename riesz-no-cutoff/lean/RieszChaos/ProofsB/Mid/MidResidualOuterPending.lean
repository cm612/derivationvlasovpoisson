module
public import RieszChaos.ProofsB.Mid.MidM3PartialClosure
public import RieszChaos.ProofsB.Mid.MidComplementL1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- Narrow the remaining complementary parts to their exact outer
second norms. Inner force, measurability and L2-to-L1 are proved. -/
theorem mid_physical_density_of_M3_and_outer_DA_mutual {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hM3 : MidResidualM3Data (K:=K) sc α T f Φ χ)
    (hLast : ∀ m : Fin 11,m=3 ∨ m=8 → ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|))
    (hOuter : ∀ sourceJ : Bool,∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      midRawL2 f s (midPhysicalComplementOuter (N:=N) α T f Φ χ (sc z) s sourceJ) ≤
        C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have h4 := mid_uniform_E2_complement hsc hα hb.toBaseProfile hframe hχ false (hM3.outer false)
    (mid_uniform_E2_N6 hsc hα hα2 hdα hb.toBaseProfile hframe hχ false (hM3.inner false)) (hOuter false)
  have h5 := mid_uniform_E2_complement hsc hα hb.toBaseProfile hframe hχ true (hM3.outer true)
    (mid_uniform_E2_N6 hsc hα hα2 hdα hb.toBaseProfile hframe hχ true (hM3.inner true)) (hOuter true)
  apply mid_physical_density_of_M3_and_last_parts hsc hα hα2 hdα hb hframe hχ hM3
  intro m hm
  rcases hm with hm|hm|hm|hm
  · subst m
    exact hLast 3 (by simp)
  · subst m
    exact h4
  · subst m
    exact h5
  · subst m
    exact hLast 8 (by simp)
end RieszChaos.ProofsB
