module

public import RieszChaos.ProofsB.SignCore.SgeCollapseSum
public import RieszChaos.ProofsB.SignCore.SgeWeightBlocks
public import RieszChaos.ProofsB.SignCore.Sgw1

/-! # Label-to-block contraction with an extra exponent on external derivatives -/

@[expose] public section

open Finset

namespace RieszChaos.ProofsB

/-- A nontrivial required set forces at least one edge and therefore pays
at least one copy of the common edge scaling factor. -/
theorem sge_an_scale {V : Type*} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ}
    (hω : ∀ e, 0 ≤ ω e) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {A : Finset V} (hA : 2 ≤ A.card) (m : ℕ) :
    sgwAn (fun e => τ * ω e) m A ≤ τ * sgwAn ω m A := by
  classical
  rw [sgwAn_big hA, sgwAn_big hA, mul_sum]
  refine sum_le_sum fun G _ => ?_
  split_ifs with h
  · obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < A.card)
    obtain ⟨e, he, _⟩ := sgw_mem_verts.1 (h.2.2 ha)
    rw [prod_mul_distrib, prod_const]
    have hc : 1 ≤ G.card := card_pos.2 ⟨e, he⟩
    have hp : τ ^ G.card ≤ τ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hτ hτ1 hc
    exact mul_le_mul_of_nonneg_right hp (prod_nonneg fun e _ => hω e)
  · simp

/-- An edge at exponent (kappa/2) has the same value as the edge at
exponent (kappa) multiplied by (N^{-kappa/2}). -/
theorem sge_labelWeight_half (κ : ℝ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) :
    sgeLabelWeight (κ/2) row N Φ s Z =
      fun e => (N : ℝ)^(-(κ/2)) * sgeLabelWeight κ row N Φ s Z e := by
  funext e
  induction e using Sym2.ind with
  | _ i j =>
    simp only [sge_labelWeight_apply]
    split_ifs with h
    · rw [mul_zero]
    · have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [← mul_assoc, ← Real.rpow_add hpos, show -(κ/2) + κ = κ/2 by ring]

/-- Bounds for derivatives on the original particle labels pass to the
contracted blocks. An external label yields the extra edge gain. -/
theorem sge_labelAn_le_block (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N r : ℕ} (hN : 1 ≤ N) (blocks : Fin r → SignBlock N)
      {κ : ℝ} (hκ : 0 ≤ κ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
      (s : ℝ) (Z : Config N) {ρ : ℝ} (hρ : ρ ≤ 1)
      (hlow : SgwEdge (sgeLabelWeight (κ/2) row N Φ s Z) ρ)
      (hhigh : ∀ e, sgeLabelWeight κ row N Φ s Z e ≤ 1)
      (A : Finset (Fin N)) (E : Finset (Fin r))
      (hAE : A.image (sgeVertexOf blocks) = E.map Function.Embedding.inl),
      sgwAn (sgeLabelWeight (κ/2) row N Φ s Z) m A ≤
        C * (if E.card ≤ 1 then 1 else (N : ℝ)^(-(κ/2))) *
          sgwBlock (sgeBlockWeight κ row N Φ s Z blocks) m E := by
  classical
  obtain ⟨C₀, hC₀, hsmall⟩ := sgw_small m
  let C₁ : ℝ := (2 : ℝ)^((6*m)^2)
  let C := max 1 (max C₀ C₁)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro N r hN blocks κ hκ row Φ s Z ρ hρ hlow hhigh A E hAE
  have hEcard : (A.image (sgeVertexOf blocks)).card = E.card := by rw [hAE, card_map]
  by_cases hE : E.card ≤ 1
  · rw [if_pos hE, mul_one]
    unfold sgwBlock
    have hmap : (E.map (Function.Embedding.inl : Fin r ↪ Fin r ⊕ SgeOther blocks)).card ≤ 1 :=
      by simpa only [card_map] using hE
    rw [sgwAn_small (A := E.map Function.Embedding.inl) hmap, mul_one]
    by_cases hA : A.card ≤ 1
    · rw [sgwAn_small hA]
      exact le_max_left _ _
    · have hA' : 2 ≤ A.card := by omega
      exact (hsmall hlow hρ A hA').trans
        ((mul_le_of_le_one_right hC₀ hρ).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hA : 2 ≤ (A.image (sgeVertexOf blocks)).card := by omega
    have hA' : 2 ≤ A.card := hA.trans card_image_le
    let ω := sgeLabelWeight κ row N Φ s Z
    let τ : ℝ := (N : ℝ)^(-(κ/2))
    have hτ : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN)
      (neg_nonpos.mpr (div_nonneg hκ (by norm_num)))
    have hω := sge_labelWeight_nonneg κ row hN Φ s Z
    have hc := sge_collapse_an (sgeVertexOf blocks) (sgeVertexMarks blocks)
      (sge_mem_vertexOf blocks) (sge_vertexMarks_card_le blocks)
      (fun e => ⟨hω e, hhigh e⟩) (sge_collapse_nonneg blocks hω)
      (fun e => by
        induction e using Sym2.ind with
        | _ i j =>
          intro hd
          exact sge_label_le_collapse hω (fun h => hd (Sym2.mk_isDiag_iff.2 h))
            (sge_mem_vertexOf blocks i) (sge_mem_vertexOf blocks j)) (m := m) hA
    rw [hAE] at hc
    rw [if_neg hE, sge_labelWeight_half κ row hN]
    change sgwAn (fun e => τ * ω e) m A ≤ C * τ *
      sgwAn (sgeCollapseWeight blocks ω) m (E.map Function.Embedding.inl)
    refine (sge_an_scale hω hτ hτ1 hA' m).trans
      ((mul_le_mul_of_nonneg_left hc hτ).trans ?_)
    have hc' : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    rw [← mul_assoc, mul_comm τ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hτ)
      (sgwAn_nonneg (sge_collapse_nonneg blocks hω) _ _)

/-- Mapping the chosen marks and either root mark gives exactly the required
blocks in the contracted graph. -/
theorem sge_marked_image_eq {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hd : SignBlocksDisjoint blocks) (mark : Fin r → Fin N)
    (hmark : ∀ e, mark e ∈ (blocks e).indices) (e : Fin r) (k : Fin N)
    (hk : k ∈ (blocks e).indices) (A : Finset (Fin r)) :
    (insert k (A.image mark)).image (sgeVertexOf blocks) =
      (insert e A).map Function.Embedding.inl := by
  classical
  have hk' : sgeVertexOf blocks k = Sum.inl e := sge_vertexOf_eq hd hk
  have hm' : sgeVertexOf blocks ∘ mark = (Sum.inl : Fin r → Fin r ⊕ SgeOther blocks) :=
    funext fun j => sge_vertexOf_eq hd (hmark j)
  rw [image_insert, image_image, hk', hm', Finset.map_insert, Finset.map_eq_image]
  rfl

#print axioms sge_an_scale
#print axioms sge_labelWeight_half
#print axioms sge_labelAn_le_block
#print axioms sge_marked_image_eq

end RieszChaos.ProofsB
