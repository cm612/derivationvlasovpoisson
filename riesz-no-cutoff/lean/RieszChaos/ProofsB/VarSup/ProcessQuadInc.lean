module

public import RieszChaos.ProofsB.VarSup.ProcessCompCenter
public import RieszChaos.ProofsB.VarSup.ProcessCompSub
public import RieszChaos.ProofsB.VarSup.ProcessPhysData
public import RieszChaos.ProofsB.VarSup.ProcessPhysL2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A terminal increment of the backward quadratic kernel remains centred,
with a squared norm controlled by the Schur and Hilbert–Schmidt bounds. -/
theorem varSup_process_quad_inc {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} {R : ℝ}
    (D : RegularisedBackwardData α T f χ R) {s t u B M : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hu : u ∈ profileTimeInterval T) (hM : 0 ≤ M)
    (hq : let Q := fun x y => regularisedLinearisedKernel α χ R f s x y - linearisedKernel α f s x y
      VarSupUniform (vlasovMeasure f s) Q (ENNReal.ofReal M) ∧ IsSeparatelyCentred (vlasovMeasure f s) Q)
    (hop : ∃ h : IsHilbertSchmidt (P_R D.UR s t - P_R D.UR s u), hsNorm _ h ≤ B) :
    let μ := vlasovMeasure f s
    let H := fun x y => backwardQuadraticKernel D s t x y - backwardQuadraticKernel D s u x y
    MemLp (Function.uncurry H) 2 (μ.prod μ) ∧ IsSeparatelyCentred μ H ∧
      (∫ p, (H p.1 p.2)^2 ∂μ.prod μ) ≤ (2 * M * B)^2 := by
  intro μ H
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure D.base.frame hs
  let Q (x y : Phase) := regularisedLinearisedKernel α χ R f s x y - linearisedKernel α f s x y
  let P := backwardPhysicalKernel D s t
  let P' := backwardPhysicalKernel D s u
  let K (x y : Phase) := P x y - P' x y
  have hQu : VarSupUniform μ Q (ENNReal.ofReal M) := hq.1
  have hQc : IsSeparatelyCentred μ Q := hq.2
  have hp : Measurable (Function.uncurry P) := varSup_process_p_meas D hs ht
  have hp' : Measurable (Function.uncurry P') := varSup_process_p_meas D hs hu
  obtain ⟨C, hC, hb⟩ := D.bounded
  have hbP (x y : Phase) : |P x y| ≤ C := hb s hs t ht _ _
  have hbP' (x y : Phase) : |P' x y| ≤ C := hb s hs u hu _ _
  have he : H = fun x y =>
      kernelComposition μ K Q x y + kernelComposition μ (transposedKernel Q) K x y :=
    varSup_process_comp_sub hQu hp hp' hbP hbP'
  have hKm : Measurable (Function.uncurry K) := hp.sub hp'
  have hKb : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x y, |K x y| ≤ C' :=
    ⟨C + C, add_nonneg hC hC, fun x y =>
      (abs_sub (P x y) (P' x y)).trans (add_le_add (hbP x y) (hbP' x y))⟩
  have hsym (x y : Phase) : K x y = K y x :=
    congrArg₂ Sub.sub (D.symmetric s hs t ht _ _) (D.symmetric s hs u hu _ _)
  have hKc : IsSeparatelyCentred μ K := varSup_process_p_diff_center D hs ht hu
  have hK2 : (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) ≤ B^2 :=
    varSup_process_phys_l2 hf D hs ht hu hop
  obtain ⟨hLp, hbound⟩ := varSup_process_comp_l2 hM hKm hKb hsym hQu hK2
  rw [he]
  exact ⟨hLp, varSup_process_comp_center hKm hKb hsym hQu hKc hQc, hbound⟩

end RieszChaos.ProofsB
