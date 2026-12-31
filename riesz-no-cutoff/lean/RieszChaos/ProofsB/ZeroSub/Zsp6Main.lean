module

public import RieszChaos.ProofsB.ZeroSub.Zsp6G
public import RieszChaos.ProofsB.ZeroSub.Zsp6A

/-! # zsp_6: the residual of the backward pair observable along the particle flow. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp_6_residual (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) (hz : ZspBack D P) :
    ZspResidual D P S := by
  have hT : 0 < T := H.hT
  have hα0 : 0 < α := by linarith
  have hα3 : α < 3 := lt_of_le_of_lt hα2 (by norm_num [maxSubcriticalAlpha])
  intro R hR N hN s hs t ht y hy
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
  have ht' : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have hd := zsp6_pair_deriv hT hP hz hR hN (hS N) hs ht' hy
  have hv := zsp6_value hα0 hα3 hχ H D hb P hP hz hR hN hs' ht' y
  convert hd using 1
  exact hv.symm

end RieszChaos.ProofsB
