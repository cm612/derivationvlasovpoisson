module

public import RieszChaos.ProofsB.SignCore.SgmC3Seed
public import RieszChaos.ProofsB.SignCore.SgmC3Defs
public import RieszChaos.ProofsB.SignCore.SgmM1
public import RieszChaos.ProofsB.SignCore.SgmM2
public import RieszChaos.ProofsB.SignCore.SgmC1
public import RieszChaos.ProofsB.SignCore.Sgt3
public import RieszChaos.ProofsB.SignCore.Sgw7

/-! # Helpers for the price `sgmc3_price` (prefix `sgmc3p_`) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

variable {N : ℕ}

theorem sgmc3p_beta_nonneg (D : CutTrial) (hN : 1 ≤ N) (κ : ℝ) :
    0 ≤ (N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N) :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (div_nonneg (lengthScale_pos _ hN).le (lengthScale_pos _ hN).le)

theorem sgmc3p_card_le (B : SignBlock N) : B.indices.card ≤ 3 := by
  cases B with
  | pair i j _ => exact (Finset.card_le_two).trans (by norm_num)
  | triple i j k _ _ _ _ => exact Finset.card_le_three

theorem sgmc3p_lam_disj {r : ℕ} {blocks : Fin r → SignBlock N} (hd : SignBlocksDisjoint blocks) :
    ∀ e e' : Fin r, e ≠ e' → Disjoint ((blocks e).indices) ((blocks e').indices) :=
  fun _ _ h => hd h

theorem sgmc3p_seed_prop {r : ℕ} (blocks : Fin r → SignBlock N) :
    ∀ x ∈ sgmc3_seed blocks, ¬ x.IsDiag ∧ ∃ e, ∀ p ∈ x, p ∈ (blocks e).indices := by
  intro x hx
  obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.1 hx
  exact ⟨sgmc3_blockEdges_nondiag _ x hxe, e, fun p hp => sgmc3_blockEdges_mem _ x hxe p hp⟩

theorem sgmc3p_W0_nonneg (D : CutTrial) (hN : 1 ≤ N) {r : ℕ} (κ s : ℝ)
    (blocks : Fin r → SignBlock N) (Z : Config N)
    (e : Sym2 (Fin r ⊕ SgtOut fun f => (blocks f).indices)) : 0 ≤ sgmcW₀ D κ blocks s Z e :=
  sgmc_sgtW_nonneg (fun f => (blocks f).indices) (w := sgmLink D N s κ Z)
    (fun f => sgmc_link_nonneg (D := D) hN s κ Z f) e

theorem sgmc3p_TV_nonneg (D : CutTrial) {r : ℕ} (n : ℕ) (s : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) :
    0 ≤ sgmcT blocks Z * sgmcV D n blocks s u Z := by
  unfold sgmcT sgmcV
  exact mul_nonneg (Finset.prod_nonneg fun e _ => abs_nonneg _)
    (Finset.prod_nonneg fun e _ => abs_nonneg _)

open scoped Classical in
/-- The forest sum of one partition, at the point `Z`: the value of `sgw_price` for `sgmcW₀`. -/
noncomputable def sgmc3p_I (D : CutTrial) {r : ℕ} (K : ℕ)
    (Q : Finpartition (Finset.univ : Finset (Fin r))) (blocks : Fin r → SignBlock N) (κ s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ T : Finset (Sym2 (Fin r ⊕ SgtOut fun e => (blocks e).indices)),
    if SgwForest Q K T then ∏ e ∈ T, sgmcW₀ D κ blocks s Z e else 0

open scoped Classical in
theorem sgmc3p_I_nonneg (D : CutTrial) (hN : 1 ≤ N) {r : ℕ} (K : ℕ)
    (Q : Finpartition (Finset.univ : Finset (Fin r))) (blocks : Fin r → SignBlock N) (κ s : ℝ)
    (Z : Config N) : 0 ≤ sgmc3p_I D K Q blocks κ s Z := by
  unfold sgmc3p_I
  refine Finset.sum_nonneg fun T _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun e _ => sgmc3p_W0_nonneg D hN κ s blocks Z e
  · exact le_rfl

open scoped Classical in
theorem sgmc3p_I_meas (D : CutTrial) {r : ℕ} (K : ℕ)
    (Q : Finpartition (Finset.univ : Finset (Fin r))) (blocks : Fin r → SignBlock N) (κ s : ℝ) :
    Measurable (sgmc3p_I D K Q blocks κ s) := by
  unfold sgmc3p_I
  refine Finset.measurable_sum _ fun T _ => ?_
  by_cases h : SgwForest Q K T
  · simp only [h, ite_true]
    exact Finset.measurable_prod _ fun e _ => sgmm_cutW D κ blocks s e
  · simp only [h, ite_false]
    exact measurable_const

end RieszChaos.ProofsB
