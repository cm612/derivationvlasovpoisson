module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Proofs.BackwardErrorFlow

@[expose] public section

open Set

namespace RieszChaos.ProofsB

/-- Backward characteristics are continuously differentiable in phase space,
with a derivative bound uniform on the process interval. -/
theorem varSup_inverse_frame {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ processTimeInterval T,
      ContDiff ℝ 1 (D.Φ 0 s) ∧ ∀ z, ‖fderiv ℝ (D.Φ 0 s) z‖ ≤ C := by
  obtain ⟨C, hC, hdist⟩ := Proofs.bf_back_dist_le hf D.frame
  refine ⟨C, hC, fun s hs => ⟨?_, ?_⟩⟩
  · have hsp := mem_profileTimeInterval_of_mem_processTimeInterval hs
    have hslice : ContDiffOn ℝ 1 (fun z : Phase => (s, z)) (univ : Set Phase) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact contDiffOn_univ.mp
      (D.frame.characteristics.contDiffOn_backward.comp hslice
        (fun z _ => ⟨hsp, mem_univ z⟩))
  · have hLip : LipschitzWith C.toNNReal (D.Φ 0 s) := by
      refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
      rw [Real.coe_toNNReal _ hC]
      exact hdist s hs x y
    intro z
    calc
      _ ≤ (C.toNNReal : ℝ) := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
      _ = C := Real.coe_toNNReal _ hC

end RieszChaos.ProofsB
