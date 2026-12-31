module
public import RieszChaos.ProofsB.Cut.SymRegDefs
public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Cut.PathFlat
public import RieszChaos.ProofsB.Mid.MidCenteredAnnulusReg

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Interval

set_option maxHeartbeats 620000 in
theorem cut_sym_A_smooth (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (L : ℝ) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase × Phase =>
      midAClamped 2 D.T D.χ c B ν L D.g D.flow.Φ p.1 p.2.1 p.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase×Phase))) := by
  let β (t : ℝ) (p : Phase×Phase) := midAnnulusClamped 2 D.T D.χ c B ν D.g t p.1 p.2
  obtain ⟨hβc,hβd,hβg⟩ := mid_centered_annulus_reg (by norm_num : (1:ℝ)<2) h.base h.frame D.hχ hc hcB hν
  have hβ : CutParam β := ⟨hβc,fun t p => hβd t p,hβg⟩
  refine (cut_sub_triangular_smooth D (cut_path_flow_all D) β hβ L).contDiffOn.congr ?_
  intro p hp
  unfold midAClamped β
  rw [micClamp_of_mem hp.1]

end RieszChaos.ProofsB
