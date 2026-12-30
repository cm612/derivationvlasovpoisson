module

public import RieszChaos.ProofsB.M3.ExplicitCertificate
public import RieszChaos.ProofsB.M3.CorrectionLocal
public import RieszChaos.ProofsB.Mid.MidResidualM3Assembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 790000 in
/-- Conditional strong score version of the midpoint lemma. In addition to
all seven frozen conclusions it retains the guard, joint regularity and
the exact history needed at each time. -/
theorem mthree_mid_strong_score {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hM3 : MidResidualM3Data (K:=K) sc α T f Φ χ) :
    ∃ N₀ : ℕ, (∀ N ≥ N₀, ∀ z ∈ K, MidPhysicalScales (sc z) N) ∧
      let P := fun z N => mthree_correction (N := N) N₀ hsc.delta α T f Φ χ (sc z)
      mthree_result α T f K sc χ S P ∧
      (∀ z ∈ K, ∀ N, ContDiffOn ℝ 1 (Function.uncurry (P z N))
        (profileTimeInterval T ×ˢ (univ : Set (Config N)))) ∧
      ∀ z ∈ K, ∀ N s, s ∈ profileTimeInterval T →
        ∀ g Ψ, IsVlasovCharacteristicFamily α T g Ψ →
          EqOn f g (Icc s (s + max ((sc z).h N) ((sc z).L N))) →
            P z N s = mthree_correction N₀ hsc.delta α T g Ψ χ (sc z) s := by
  have hD := mid_physical_density_of_M3 hsc hα hα2 hdα hb hframe hχ hM3
  have hI := mid_uniform_independent_actual hsc hα hα2 hdα hb.toBaseProfile hframe hχ hS
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      exact ⟨C,hC,H.mono (fun N h z hz s hs=>⟨(h z hz s hs).2.2.2.2.2.2.1,(h z hz s hs).2.2.2.1,(h z hz s hs).2.2.2.2.2.2.2⟩)⟩)
  have hW := mid_uniform_T_actual hsc hα hα2 hdα hb.toBaseProfile hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      exact ⟨C,hC,H.mono (fun N h z hz s hs=>(h z hz s hs).2.2.2.1)⟩)
  have hZ := mid_uniform_Z_actual hsc hα hα2 hdα hb hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hM3.base η hη
      refine ⟨C,hC,H.mono (fun N h z hz s hs=>?_ )⟩
      obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := h z hz s hs
      exact ⟨h1,h2,h3,h4,h5,h6⟩)
  obtain ⟨hE₂, hR⟩ := mid_physical_residual_of_density hsc hα hb.toBaseProfile hframe hχ hS hI hD
  obtain ⟨N₀, hN, hres⟩ :=
    mthree_explicit_certificate hsc hα hα2 hdα hb hframe hχ S hS hZ hW hE₂ hR
  refine ⟨N₀, hN, hres, ?_, ?_⟩
  · intro z hz N
    exact mthree_correction_smooth hsc.delta hα hb.toBaseProfile hframe hχ
      (fun hn => hN N hn z hz)
  · intro z hz N s hs g Ψ hΨ he
    exact mthree_correction_local hsc.delta hb.toBaseProfile hframe.characteristics hΨ
      (fun hn => hN N hn z hz) hs he

end RieszChaos.ProofsB
