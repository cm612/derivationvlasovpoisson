module
public import RieszChaos.ProofsB.Mid.MidResidualM3Data
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- The exact remaining physical parts after seven of the eleven
shifted-density contributions have been proved. Conditional only;
no assertion of the four remaining estimates. -/
theorem mid_physical_density_of_M3_and_last_parts {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hM3 : MidResidualM3Data (K:=K) sc α T f Φ χ)
    (hLast : ∀ m : Fin 11,m=3 ∨ m=4 ∨ m=5 ∨ m=8 → ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s m
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have h0 := mid_uniform_E2_drift hsc hα hα2 hdα hb hframe hχ hM3.drift
  have h1 := mid_uniform_E2_spatial hsc hα hα2 hdα hb hframe hχ hM3.spatial
  have hN4 := mid_uniform_N4_actual hsc hα hα2 hdα hb hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      refine ⟨C,hC,H.mono (fun N h z hz s hs=>?_ )⟩
      obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := h z hz s hs
      exact ⟨h1,h2,h3,h4,h5,h6⟩)
  have h2 := mid_uniform_E2_U hsc hα hb.toBaseProfile hframe hχ hN4
  have h3 := hLast 3 (by simp)
  have h4 := hLast 4 (by simp)
  have h5 := hLast 5 (by simp)
  have h6 := mid_uniform_E2_marked hsc hα hα2 hdα hb.toBaseProfile hframe hχ false (hM3.marked false)
  have h7 := mid_uniform_E2_marked hsc hα hα2 hdα hb.toBaseProfile hframe hχ true (hM3.marked true)
  have h8 := hLast 8 (by simp)
  have hsmall := mid_uniform_E2_small hsc hα hα2 hdα hb.toBaseProfile hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      exact ⟨C,hC,H.mono (fun N h z hz s hs=>(h z hz s hs).2.2.2.2.2.2.1)⟩)
  apply mid_physical_E2_parts_bound hsc hα hb.toBaseProfile hframe hχ
  intro m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact hsmall false
  · exact hsmall true
end RieszChaos.ProofsB
