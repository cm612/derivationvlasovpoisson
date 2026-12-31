module

public import RieszChaos.ProofsB.Cut.OuterMixTriple
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixForce
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixForceData
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixSliceReg

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 780000 in
theorem cut_outer_mix_triple_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 2 ≤ N) {a r h b s K : ℝ} (hp₀ : 0 < a) (har : a ≤ r)
    (hb : 0 < b) (L : cut_nine_slice (D.F N) s K)
    {P₀ P R J B : ℝ} (hP₀ : 0 ≤ P₀) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hJ : 0 ≤ J) (hB : 0 ≤ B) :
    let μ := vlasovMeasure (D.F N) s
    let p := micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s
    let U := ind_kout D.α (D.F N) b s
    let G := cut_outer_soft_g D N a r h s
    (∀ i j, |p i j| ≤ P₀) → (∀ i j, ‖G i j‖ ≤ P₀) → IsSeparatelyCentred μ p →
    (∀ i, (∫ j, p i j^2 ∂μ) ≤ P^2) →
    (∀ k, (∫ i, |midVelocityTransfer (D.F N) s (fun z => U z k) i| ∂μ) ≤ R) →
    (∀ i, (∫⁻ j, ENNReal.ofReal (‖G i j‖^2) ∂μ) ≤ ENNReal.ofReal (J^2)) →
    (∀ i, (∫⁻ k, ENNReal.ofReal (‖U i k‖^2) ∂μ) ≤ ENNReal.ofReal (B^2)) →
    Integrable (midForceTriple (N:=N) G U) (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s (midForceTriple (N:=N) G U) ≤ 2*R*P+3*(N:ℝ)^(-(1/2:ℝ))*J*B := by
  intro μ p U G hpB hGB hc hProw hRrow hJrow hBrow
  let _ : IsProbabilityMeasure μ := L.prob
  let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
  have hN₁ : 1 ≤ N := by omega
  obtain ⟨hp,hpm,hgm,heg⟩ := cut_outer_mix_slice_reg D (h := h) (s := s) hm ha hN₁ hp₀ har
  change g = G at heg
  obtain ⟨hU,hUm,hDU,hUb,hUc⟩ := cut_outer_mix_kout_fixed (f := D.F N) (s := s) D.hα hb
  let M := b^(-D.α)+b^(-D.α)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hDUm : Measurable (fun q : Phase × Phase =>
      fderiv ℝ (fun v : Pos => U (q.1.1,v) q.2) q.1.2) := by
    have he : (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => U (q.1.1,v) q.2) q.1.2) =
        fun _ => 0 := funext hDU
    rw [he]
    exact measurable_const
  have hDUb (i k : Phase) : ‖fderiv ℝ (fun v : Pos => U (i.1,v) k) i.2‖ ≤ M := by
    rw [hDU (i,k),norm_zero]
    exact hM
  have hgB (i j : Phase) : ‖g i j‖ ≤ P₀ := by rw [heg]; exact hGB i j
  have hJc (i k : Phase) : (∫ j, g i j (U i k) ∂μ) = 0 :=
    cut_outer_mix_slice_center p hp hpm hgm hpB hgB hc.1 i (U i k)
  have hKc (i j : Phase) : (∫ k, g i j (U i k) ∂μ) = 0 := by
    rw [(g i j).integral_comp_comm (hUc i).1,(hUc i).2,map_zero]
  have hgrow (i : Phase) : (∫⁻ j, ENNReal.ofReal (‖g i j‖^2) ∂μ) ≤ ENNReal.ofReal (J^2) := by
    rw [heg]
    exact hJrow i
  have H := cut_outer_mix_force_of_rows L hN p U hp hU hpm hUm hgm hDUm
    hP₀ hM hP hR hJ hB hpB hUb hgB hDUb hProw hRrow hgrow hBrow hJc hKc
  let X := fun Z : Config N => ((N:ℝ)⁻¹)^2*∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (Z i) (Z j) (U (Z i) (Z k)) else 0
  change Integrable X _ ∧ (∫ Z, |X Z| ∂productLaw (D.F N) s N) ≤ _ at H
  have hX : X = midForceTriple G U := by
    unfold X
    rw [heg]
    exact funext fun Z => (cut_outer_triple_reorder G U Z).symm
  rw [hX] at H
  exact H

end RieszChaos.ProofsB
