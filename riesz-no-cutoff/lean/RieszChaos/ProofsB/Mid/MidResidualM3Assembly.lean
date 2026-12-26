module
public import RieszChaos.ProofsB.Mid.MidResidualOuterPending
public import RieszChaos.ProofsB.Mid.MidUniformE2DA
public import RieszChaos.ProofsB.Mid.MidUniformE2Mutual
public import RieszChaos.ProofsB.Mid.MidUniformE2N7First
public import RieszChaos.ProofsB.Mid.MidUniformE2N7Second
public import RieszChaos.ProofsB.Mid.MidComplementL1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- The actual eleven shifted-density contributions from the
explicit M3 primitive rows alone. No new N-dependent losses. -/
theorem mid_physical_density_of_M3 {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hM3 : MidResidualM3Data (K:=K) sc α T f Φ χ) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  have h3 := mid_uniform_E2_DA hsc hα hα2 hdα hb.toBaseProfile hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      refine ⟨C,hC,H.mono (fun N h z hz s hs=>?_ )⟩
      obtain ⟨_,_,_,_,_,_,hd,hw⟩ := h z hz s hs
      refine ⟨hd,fun i x=>?_⟩
      have H := hw i x
      simp_rw [show ∀ j : Phase, x-position j=-(position j-x) from fun j=>by abel,rieszKernel_neg,norm_neg]
      exact H)
  have h8 := mid_uniform_E2_mutual hsc hα hα2 hdα hb hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      refine ⟨C,hC,H.mono (fun N h z hz s hs=>?_ )⟩
      obtain ⟨h1,h2,h3,_,h5,h6,_,_⟩ := h z hz s hs
      exact ⟨h1,h2,h3,h5,h6⟩)
  apply mid_physical_density_of_M3_and_outer_DA_mutual hsc hα hα2 hdα hb hframe hχ hM3
  · intro m hm
    rcases hm with hm|hm
    · subst m
      exact h3
    · subst m
      exact h8
  · intro sourceJ
    cases sourceJ
    · exact mid_uniform_E2_N7_first hsc hα hα2 hdα hb hframe hχ (hM3.outer false)
    · exact mid_uniform_E2_N7_second hsc hα hα2 hdα hb hframe hχ (hM3.outer true)
end RieszChaos.ProofsB
