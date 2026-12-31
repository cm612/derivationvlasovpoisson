module

public import RieszChaos.ProofsB.SignCore.SgeDataDirect

/-! # Positive-order jets of a sum of blockwise logarithms -/
@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

theorem sge_density_block_jets {P ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ}
    {J : ℕ} {l : P → V → ℝ} {a q : P → ℝ} {C : ℝ}
    (A : P → ι → (ι × κ → ℝ) →L[ℝ] V)
    (hsm : ∀ p, ContDiff ℝ ∞ (l p))
    (hzero : ∀ p e (d : ι × κ), d.1 ≠ e → A p e (Pi.single d 1) = 0)
    (ha : ∀ p, 0 ≤ a p ∧ a p ≤ 1) (hq : ∀ p, 0 ≤ q p) (hC : 0 ≤ C)
    (hcol : ∀ p e (d : ι × κ), ‖A p e (Pi.single d 1)‖ ≤ a p)
    (hjet : ∀ p e x, x ∈ U p → ∀ j, 1 ≤ j → j ≤ J →
      ‖iteratedFDeriv ℝ j (l p) (A p e x)‖ ≤ C * q p)
    (hW : ∀ p e x, W p {e} x = 1) (k : P → ℝ) :
    SgePositiveJets U W (fun p => q p * a p) J ∅
      (fun p x => ∑ e, (l p (A p e x) + k p)) := by
  classical
  have hs (p : P) (e : ι) : ContDiff ℝ ∞ (fun x => l p (A p e x) + k p) :=
    ((hsm p).comp (A p e).contDiff).add contDiff_const
  constructor
  · intro p
    exact (ContDiff.sum fun e _ => hs p e).contDiffOn
  · intro j hj hj₀ c
    have hcomp (p : P) (e : ι) (x : ι × κ → ℝ) :
        iteratedFDeriv ℝ j (fun y => l p (A p e y) + k p) x =
          (iteratedFDeriv ℝ j (l p) (A p e x)).compContinuousLinearMap
            (fun _ => A p e) := by
      rw [iteratedFDeriv_add_const hj₀]
      exact (A p e).iteratedFDeriv_comp_right (hsm p) x (by simp)
    by_cases h : ∃ e : ι, ∀ i, (c i).1 = e
    · obtain ⟨e, he⟩ := h
      refine ⟨C, hC, fun p x hx => ?_⟩
      have hset : Finset.univ.image (fun i => (c i).1) = {e} := by
        have hi : 0 < j := by omega
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, he]
        exact ⟨fun ⟨_, hz⟩ => hz.symm, fun hz => ⟨⟨0, hi⟩, hz.symm⟩⟩
      simp only [Finset.empty_union, hset, hW, mul_one]
      rw [iteratedFDeriv_fun_sum_apply (fun i _ => (hs p i).contDiffAt.of_le (by simp))]
      rw [ContinuousMultilinearMap.sum_apply]
      rw [Finset.sum_eq_single e]
      · rw [hcomp p e x]
        rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, ← Real.norm_eq_abs]
        have hb := (iteratedFDeriv ℝ j (l p) (A p e x)).le_opNorm_mul_prod_of_le
          (fun i => hcol p e (c i))
        refine hb.trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc C]
        apply mul_le_mul (hjet p e x hx j hj₀ hj) _ (pow_nonneg (ha p).1 _) (mul_nonneg hC (hq p))
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ]
        exact mul_le_of_le_one_left (ha p).1 (by
          simpa using pow_le_pow_left₀ (ha p).1 (ha p).2 j')
      · intro e' _ hne
        have i₀ : Fin j := ⟨0, by omega⟩
        rw [hcomp p e' x,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        exact ContinuousMultilinearMap.map_coord_zero _ i₀
          (hzero p e' _ ((he i₀).trans_ne hne.symm))
      · simp
    · refine ⟨0, le_rfl, fun p x hx => ?_⟩
      rw [zero_mul, zero_mul, iteratedFDeriv_fun_sum_apply
        (fun i _ => (hs p i).contDiffAt.of_le (by simp)), ContinuousMultilinearMap.sum_apply]
      have hz : ∀ e : ι, iteratedFDeriv ℝ j (fun x => l p (A p e x) + k p) x
          (fun i => Pi.single (c i) 1) = 0 := by
        intro e
        obtain ⟨i, hi⟩ := not_forall.mp (fun he => h ⟨e, he⟩)
        rw [hcomp p e x,
          ContinuousMultilinearMap.compContinuousLinearMap_apply]
        exact ContinuousMultilinearMap.map_coord_zero _ i (hzero p e _ hi)
      simp [hz]

#print axioms sge_density_block_jets

end RieszChaos.ProofsB
