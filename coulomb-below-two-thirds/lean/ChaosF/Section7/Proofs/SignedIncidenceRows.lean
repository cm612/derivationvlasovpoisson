module

public import ChaosF.Section7.Proofs.SignedSuffixKernel
public import ChaosF.Section6.Proofs.CoarseKernelBounds

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- On a valid suffix the kernel is dominated by the full-interval cap.
This compares the raw occupation integrals before capping. -/
theorem signed_suffix_le_full {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hwin : Icc L.I.b L.T' ⊆ Icc F.α F.θ) (Z : Config N) (i j : Fin N) :
    Hw F L Z i j ≤ min 1 (F.Bw L.I.a Z (Icc F.α F.θ) i j) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hi := guard_B_int L.I.a Z P Bs T pad Cf cf h i j hR
  unfold Hw Pred.Bw
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ hu => hwin hu)

theorem signed_full_le_bplus {F : Pred} {N : ℕ} (s : ℝ)
    (hN : 1 ≤ N) (Z : Config N) (i j : Fin N) :
    min 1 (F.Bw s Z (Icc F.α F.θ) i j) ≤ F.bplus s Z i j := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hg : 1 ≤ gz 4 N := Real.one_le_rpow hn (by norm_num [eta])
  have hb : 0 ≤ F.Bw s Z (Icc F.α F.θ) i j := by
    rw [coarseB_eq]
    exact coarseB_nonneg _ _ _ _ _
  unfold Pred.bplus
  exact min_le_min le_rfl (by simpa using mul_le_mul_of_nonneg_right hg hb)

theorem signed_coarse_rowcol {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (A Λ : ℝ)
    (S : Finset (Fin N)) (hS : F.Coarse s Z A Λ S)
    (K : Fin N → Fin N → ℝ) (hK : ∀ i j, K i j ≤ F.bplus s Z i j) :
    (∀ i ∈ S, ∑ j ∈ Finset.univ.erase i, K i j ≤ Λ) ∧
      ∀ j, ∑ i ∈ S.erase j, K i j ≤ Λ := by
  have hb (i j : Fin N) : 0 ≤ F.Bw s Z (Icc F.α F.θ) i j := by
    rw [coarseB_eq]
    exact coarseB_nonneg _ _ _ _ _
  have hc (i j : Fin N) : 0 ≤ F.Cw s Z (Icc F.α F.θ) i j := by
    rw [coarseC_eq]
    exact coarseC_nonneg _ _ _ _ _
  have hCd (i j : Fin N) : K i j ≤ F.bplus s Z i j+F.crow s Z i j+F.drow s Z i j := by
    refine (hK i j).trans ?_
    have hcij := hc i j
    have hc' : 0 ≤ F.crow s Z i j := by unfold Pred.crow gz; positivity
    have hd' : 0 ≤ F.drow s Z i j := by
      unfold Pred.drow gz
      exact le_min zero_le_one (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hcij)
        (by unfold scRf powScale; positivity))
    linarith
  exact ⟨fun i hi => (Finset.sum_le_sum fun j _ => hCd i j).trans (hS.rows i hi),
    fun j => (Finset.sum_le_sum fun i _ => hCd i j).trans (hS.cols j)⟩

end ChaosF.S7
