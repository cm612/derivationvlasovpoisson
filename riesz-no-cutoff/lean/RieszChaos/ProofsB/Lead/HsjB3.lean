module

public import RieszChaos.ProofsB.Lead.HsjB2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.HsjB

lemma hsj_clamp_mem {T0 T : ℝ} (hT0 : 0 < T0) (hTT0 : T ≤ T0) (x : ℝ) :
    max 0 (min x T) ∈ softTimeInterval T0 :=
  ⟨le_max_left _ _, max_le hT0.le ((min_le_right _ _).trans hTT0)⟩

set_option maxHeartbeats 800000 in
lemma hsj_Bt_cont {T0 T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hTT0 : T ≤ T0) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      bSourceKernel χ d f Φ (max 0 (min q.1 T)) q.2.1 q.2.2) := by
  have hK := regPulled_continuousOn_joint hb hΦ hT0 hχ hd
  have hπc : Continuous (fun x : ℝ => max 0 (min x T)) := by fun_prop
  have hmap1 : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((max 0 (min q.1 T), (q.2.1, q.2.2)) : ℝ × (Phase × Phase))) := by
    fun_prop
  have hmap2 : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((max 0 (min q.1 T), (q.2.2, q.2.1)) : ℝ × (Phase × Phase))) := by
    fun_prop
  have hA := hK.comp_continuous hmap1 (fun q => ⟨hsj_clamp_mem hT0 hTT0 q.1, mem_univ _⟩)
  have hB := hK.comp_continuous hmap2 (fun q => ⟨hsj_clamp_mem hT0 hTT0 q.1, mem_univ _⟩)
  exact hA.add hB

lemma hsj_Bt_bound {T0 T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (hTT0 : T ≤ T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ∀ p : Phase × Phase,
      |bSourceKernel χ d f Φ (max 0 (min r T)) p.1 p.2| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hsj_B_kernel_bound hb hΦ hT0 hχ hd hd1
  exact ⟨M, hM0, fun r p => hM _ (hsj_clamp_mem hT0 hTT0 r) p⟩

end RieszChaos.ProofsB.HsjB
