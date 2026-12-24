module
public import ChaosF.Section6.Proofs.FrozenMeanModel
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ChaosF.S6
open Set Metric
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Sum corrections against the untruncated coarse row. The factor
chosen to dominate each pair is common, not selected after the marks. -/
theorem frozen_correction_sum {ι : Type*} (S : Finset ι) (U : Set Pos) (ho : IsOpen U)
    (q : ℝ) (hq : 0 ≤ q) (f g : ι → Pos → Pos) (B : ι → ℝ) (H : ℝ)
    (hg : ∀ i∈S, ContDiffOn ℝ ∞ₛ (g i) U)
    (hf : ∀ i∈S, ∀ x∈U, DifferentiableAt ℝ (f i) x)
    (hErr : ∀ i∈S, ∀ x∈U,
      ‖f i x-g i x‖ ≤ H*B i ∧ ‖fderiv ℝ (f i) x-fderiv ℝ (g i) x‖ ≤ H*B i)
    (C : ℕ → ℝ) (hJ : ∀ i∈S, ∀ x∈U, ∀ j, 1 ≤ j →
      ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C j*B i) :
    let F (x : Pos) := q • ∑ i ∈ S, f i x
    let G (x : Pos) := q • ∑ i ∈ S, g i x
    let b := q * ∑ i ∈ S, B i
    ContDiffOn ℝ ∞ₛ G U ∧
    (∀ x∈U, ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j G x‖ ≤ C j*b) ∧
    ∀ x∈U, DifferentiableAt ℝ F x ∧
      ‖F x-G x‖ ≤ H*b ∧
      ‖fderiv ℝ F x-fderiv ℝ G x‖ ≤ H*b := by
  let F (x : Pos) := q • ∑ i ∈ S, f i x
  let G (x : Pos) := q • ∑ i ∈ S, g i x
  let b := q * ∑ i ∈ S, B i
  have hG : ContDiffOn ℝ ∞ₛ G U := (ContDiffOn.sum hg).const_smul q
  have hgD (i : ι) (hi : i∈S) (x : Pos) (hx : x∈U) :
      DifferentiableAt ℝ (g i) x := ((hg i hi).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨hG,?_,?_⟩
  · intro x hx j hj
    have hc (i : ι) (hi : i∈S) : ContDiffAt ℝ j (g i) x :=
      ((hg i hi).contDiffAt (ho.mem_nhds hx)).of_le (by simp)
    change ‖iteratedFDeriv ℝ j G x‖ ≤ C j*b
    unfold G
    rw [iteratedFDeriv_const_smul_apply' (ContDiffAt.sum hc),iteratedFDeriv_fun_sum_apply hc,
      norm_smul,Real.norm_of_nonneg hq]
    have hh : ‖∑ i∈S, iteratedFDeriv ℝ j (g i) x‖ ≤ C j*∑ i∈S, B i := by
      rw [Finset.mul_sum]
      exact (norm_sum_le S _).trans (Finset.sum_le_sum (fun i hi => hJ i hi x hx j hj))
    exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold b; ring)
  · intro x hx
    have hdF : HasFDerivAt F (q • ∑ i ∈ S, fderiv ℝ (f i) x) x :=
      (HasFDerivAt.fun_sum (fun i hi => (hf i hi x hx).hasFDerivAt)).const_smul q
    have hdG : HasFDerivAt G (q • ∑ i ∈ S, fderiv ℝ (g i) x) x :=
      (HasFDerivAt.fun_sum (fun i hi => (hgD i hi x hx).hasFDerivAt)).const_smul q
    refine ⟨hdF.differentiableAt,?_,?_⟩
    · change ‖F x-G x‖ ≤ H*b
      unfold F G
      rw [←smul_sub,←Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg hq]
      have hh : ‖∑ i∈S, (f i x-g i x)‖ ≤ H*∑ i∈S, B i := by
        rw [Finset.mul_sum]
        exact (norm_sum_le S _).trans (Finset.sum_le_sum (fun i hi => (hErr i hi x hx).1))
      exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold b; ring)
    · change ‖fderiv ℝ F x-fderiv ℝ G x‖ ≤ H*b
      rw [hdF.fderiv,hdG.fderiv,
        ←(smul_sub q (∑ i∈S, fderiv ℝ (f i) x) (∑ i∈S, fderiv ℝ (g i) x)),
        ←Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg hq]
      have hh : ‖∑ i∈S, (fderiv ℝ (f i) x-fderiv ℝ (g i) x)‖ ≤ H*∑ i∈S, B i := by
        rw [Finset.mul_sum]
        exact (norm_sum_le S _).trans (Finset.sum_le_sum (fun i hi => (hErr i hi x hx).2))
      exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold b; ring)

end ChaosF.S6
