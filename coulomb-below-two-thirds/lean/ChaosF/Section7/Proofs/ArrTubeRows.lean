module

public import ChaosF.Section7.Proofs.ArrCoarse
public import ChaosF.Section6.Proofs.CoarseRowsKernel

/-! # Capped tube rows and columns on a retained array -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

theorem arr_tube_rows_of_coarse {N : ℕ} (hN : 2 ≤ N) (F : Pred) (L : Restart N)
    (b : Bool) (Z : Config N) (Λ : ℝ) (S S' : Finset (Fin N)) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Z 20 Λ S') :
    (∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, Tw F L b Z (Icc F.α F.θ) i k ≤ Λ) ∧
    ∀ k, ∑ i ∈ S.erase k, Tw F L b Z (Icc F.α F.θ) i k ≤ Λ := by
  let s := L.I.from' b
  let w (i j : Fin N) := F.bplus s Z i j + F.crow s Z i j + F.drow s Z i j
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hg : 1 ≤ gz 4 N := Real.one_le_rpow hn (by norm_num [eta])
  have hw (i j : Fin N) : 0 ≤ w i j := by
    dsimp [w]
    rw [coarseRow_eq]
    exact mul_nonneg (by norm_num) (coarseRow_nonneg _ _ _ _ _)
  have hdom (i j : Fin N) : Tw F L b Z (Icc F.α F.θ) i j ≤ w i j := by
    have hb : Tw F L b Z (Icc F.α F.θ) i j ≤ F.bplus s Z i j := by
      unfold Tw Pred.bplus
      apply min_le_min le_rfl
      rw [coarseB_eq]
      simpa using mul_le_mul_of_nonneg_right hg (coarseB_nonneg F N s (Z i) (Z j))
    have hc₀ : 0 ≤ F.crow s Z i j := by
      rw [coarseCrow_eq]
      unfold coarseCrow gz
      positivity
    have hd₀ : 0 ≤ F.drow s Z i j := by
      unfold Pred.drow
      rw [coarseC_eq]
      exact le_min zero_le_one (div_nonneg
        (mul_nonneg (by unfold gz; positivity) (coarseC_nonneg _ _ _ _ _))
        (by unfold scRf powScale; positivity))
    exact hb.trans (by dsimp [w]; linarith)
  refine ⟨fun i hi => (Finset.sum_le_sum fun j _ => hdom i j).trans (hc.rows i (hs hi)),?_⟩
  intro j
  exact (Finset.sum_le_sum fun i _ => hdom i j).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase j hs)
      (fun i _ _ => hw i j)).trans (hc.cols j))

theorem arr_tube_rows (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ)
    (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ _ _ S =>
      (∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ) ∧
      ∀ k, ∑ i ∈ S.erase k, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ := by
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc,m,N₀,h⟩ := arr_coarse P hP Bs T pad Cf cf a ha Cl ml Ct mt
  refine ⟨C,c,hC,hc,m,N₀,?_⟩
  intro F N L b hN hsetup hok
  obtain ⟨G,hG,hG'⟩ := h F N L b hN hsetup hok
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hprices hrow
  obtain ⟨O,hO,hret⟩ := hG' Z hZ S₀ hprices hrow
  refine ⟨O,hO,?_⟩
  intro S hS
  obtain ⟨S',hs,hco⟩ := hret S hS
  exact arr_tube_rows_of_coarse hsetup.two F L b Z _ S S' hs hco

end ChaosF.Proofs
