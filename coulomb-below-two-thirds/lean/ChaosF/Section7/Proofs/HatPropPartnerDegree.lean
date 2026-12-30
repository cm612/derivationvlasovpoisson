module

public import ChaosF.Section7.Proofs.MktTupDeg
public import ChaosF.Section7.Proofs.HatStrongPairDegree
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # Incidence degree for tuples with a heavy matrix entry -/

@[expose] public section
namespace ChaosF.Proofs

open Finset S6 S7 Classical

private theorem w2_hat_part_degree_backward {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (R : ι → ι → Prop) [DecidableRel R] (d : ℕ)
    (hs : ∀ i j, R i j → R j i) (h : ∀ i, (mkt_nf R S i).card ≤ d) :
    ∀ i, (mkt_nb R S i).card ≤ d := by
  intro i
  apply (Finset.card_le_card (t := mkt_nf R S i) ?_).trans (h i)
  intro j hj
  obtain ⟨hjS,hji⟩ := mkt_mem_nb.mp hj
  exact mkt_mem_nf.mpr ⟨hjS, hs _ _ hji⟩

private theorem w2_hat_part_card {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    {a B : ℝ} (ha : 0 < a) (hw : ∀ i, 0 ≤ w i)
    (hB : ∑ i ∈ S, min 1 (w i / a) ≤ B) :
    ((S.filter fun i => a ≤ w i).card : ℝ) ≤ B := by
  let H := S.filter fun i => a ≤ w i
  calc
    (H.card : ℝ) = ∑ _i ∈ H, (1 : ℝ) := by simp
    _ = ∑ i ∈ H, min 1 (w i / a) := by
      apply sum_congr rfl
      intro i hi
      exact (min_eq_left ((le_div_iff₀ ha).mpr
        (by simpa only [one_mul] using (mem_filter.mp hi).2))).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
      le_min zero_le_one (div_nonneg (hw i) ha.le))).trans hB

theorem w2_hat_part_degree {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S : Finset (Fin N)) (κ A B z : ℝ) (hz : z ∈ Set.Icc (F.E.ε N) (scRho N))
    (ht : 0 < scTau N)
    (Zc : Config N) (S' : Finset (Fin N)) (hSS : S ⊆ S')
    (hC : F.Coarse (L.I.from' b) Zc 20 A S')
    (hadj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z y κ z (Set.Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Zc 20).Adj i j)
    (hB : ∀ i ∈ S, ∑ k ∈ S.erase i,
      min 1 (Tw F L b Z (Set.Icc F.α F.θ) i k / scTau N ^ 2) ≤ B)
    (U : Finset (Fin 3 → Fin N))
    (hu : ∀ e ∈ U, (∀ i, e i ∈ S) ∧
      Fine F L b Z y κ z (Set.Icc L.I.b L.T') (e 0) (e 1) ∧
      e 0 ≠ e 2 ∧ scTau N^2 ≤ Tw F L b Z (Set.Icc F.α F.θ) (e 0) (e 2)) (v : Fin N) :
    (U.filter fun e => ∃ i, e i = v).card ≤ 3*(⌈A⌉₊+⌈B⌉₊)^2 := by
  classical
  let R₁ (i j : Fin N) := i ∈ S ∧ j ∈ S ∧ (F.cgraph (L.I.from' b) Zc 20).Adj i j
  let W := Tw F L b Z (Set.Icc F.α F.θ)
  let R₂ (i j : Fin N) := i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ scTau N^2 ≤ W i j
  have hW (i j : Fin N) :
      W i j = min 1 (coarseB F N (L.I.from' b) (Z i) (Z j)) := rfl
  let R₃ := fun (_ _ : Fin N) => False
  let d := ⌈A⌉₊ + ⌈B⌉₊
  have h₁ (i : Fin N) : (mkt_nf R₁ S i).card ≤ d := by
    by_cases hi : i ∈ S
    · have hsub : mkt_nf R₁ S i ⊆ F.ccomp (L.I.from' b) Zc 20 i := by
        intro j hj
        obtain ⟨_, _, _, hadj⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_univ _, hadj.reachable⟩
      exact (card_le_card hsub).trans ((Nat.le_floor (hC.comp i (hSS hi))).trans
        ((Nat.floor_le_ceil A).trans (Nat.le_add_right _ _)))
    · have he : mkt_nf R₁ S i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have h₂ (i : Fin N) : (mkt_nf R₂ S i).card ≤ d := by
    by_cases hi : i ∈ S
    · have hsub : mkt_nf R₂ S i ⊆ (S.erase i).filter (fun k => scTau N^2 ≤ W i k) := by
        intro j hj
        obtain ⟨_, _, hjS, hij, hnear⟩ := mkt_mem_nf.mp hj
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm, hjS⟩, hnear⟩
      have hnon (k : Fin N) : 0 ≤ W i k := by
        rw [hW]
        exact le_min zero_le_one (coarseB_nonneg F N (L.I.from' b) (Z i) (Z k))
      have hcard := w2_hat_part_card (S.erase i) (W i) (pow_pos ht _) hnon (hB i hi)
      exact (card_le_card hsub).trans ((Nat.le_floor hcard).trans
        ((Nat.floor_le_ceil B).trans (Nat.le_add_left _ _)))
    · have he : mkt_nf R₂ S i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (mkt_mem_nf.mp hj).2.1
      simp [he]
  have hsym₁ : ∀ i j, R₁ i j → R₁ j i :=
    fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have hsym₂ : ∀ i j, R₂ i j → R₂ j i := by
    intro i j h
    have hsym : W j i = W i j := by
      rw [hW j i, hW i j, coarseB_symm F N (L.I.from' b) (Z j) (Z i)]
    exact ⟨h.2.1,h.1,h.2.2.1.symm,hsym.symm ▸ h.2.2.2⟩
  have hdeg : MktBd S R₁ R₂ R₃ d :=
    ⟨h₁, w2_hat_part_degree_backward S R₁ d hsym₁ h₁,
      h₂, w2_hat_part_degree_backward S R₂ d hsym₂ h₂,
      fun _ => by simp [mkt_nf, R₃], fun _ => by simp [mkt_nb, R₃]⟩
  apply mkt_tuple_degree3 hdeg 0 (Or.inl rfl) U ?_ v
  intro e he
  obtain ⟨hS, hf, hn⟩ := hu e he
  exact ⟨hS, ⟨hS 0, hS 1, hadj _ (hS 0) _ (hS 1) hf⟩, ⟨hS 0, hS 2, hn⟩⟩

end ChaosF.Proofs
