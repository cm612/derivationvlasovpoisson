module

public import ChaosF.Section7.Proofs.ArrVisitIncidence
public import ChaosF.Section7.Proofs.TupleTrim

/-! A matching bound controls the number of fine-visit targets in a ball. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_visit_ball_det {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S' S : Finset (Fin N)) (κ Λ z K : ℝ) (x : Pos) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Z 20 Λ S') (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hk : ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧
        Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
        ‖(Z (M e 0)).1 - x‖ ≤ logScale N ^ 3 * L.I.h) → (k : ℝ) ≤ K) :
    ((S.filter fun i => ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧
      ∃ j ∈ S, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j).card : ℝ) ≤ 4 * K * Λ := by
  classical
  let P (i j : Fin N) := Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j
  let B (i : Fin N) := ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * L.I.h
  let T : Finset (Fin 2 → Fin N) := Finset.univ.filter fun t =>
    t 0 ∈ S ∧ t 1 ∈ S ∧ P (t 0) (t 1) ∧ B (t 0)
  have hcap (A : Finset (Fin 2 → Fin N)) (hA : A ⊆ T)
      (hdis : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → ∀ i j, t i ≠ u j) : A.card ≤ ⌊K⌋₊ := by
    let M (i : Fin A.card) := (A.equivFin.symm i).val
    have hM (e : Fin A.card) : M e ∈ A := (A.equivFin.symm e).property
    have ht (e : Fin A.card) := (Finset.mem_filter.mp (hA (hM e))).2
    have hi : Function.Injective M := fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)
    apply Nat.le_floor
    refine hk A.card M ?_ ht
    rintro ⟨e, i⟩ ⟨f, j⟩ heq
    have hef : e = f := by
      by_contra hne
      exact hdis _ (hM e) _ (hM f) (fun h => hne (hi h)) i j heq
    subst f
    have hij : i = j := by
      have hn := (ht e).2.2.1.1
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hn heq).elim
      · exact (hn heq.symm).elim
      · rfl
    subst j
    rfl
  obtain ⟨⟨O, hO, hcover⟩, _⟩ := tuple_trim_proof 2 ⌊K⌋₊ T (by decide) hcap
  let A := S.filter fun i => B i ∧ ∃ j ∈ S, P i j
  let C := F.ccomp (L.I.from' b) Z 20
  have hsub : A ⊆ (O ∩ S).biUnion C := by
    intro i hi
    obtain ⟨hiS, hiB, j, hjS, hjP⟩ := Finset.mem_filter.mp hi
    let t : Fin 2 → Fin N := ![i, j]
    have ht : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS, hjS, hjP, hiB⟩
    obtain ⟨k, hk⟩ := hcover t ht
    fin_cases k
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_inter.mpr ⟨hk, hiS⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i⟩
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_inter.mpr ⟨hk, hjS⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf i hiS j hjS hjP).symm.reachable⟩
  have hOR : (O.card : ℝ) ≤ 2 * K := by
    have h := Nat.floor_le hK
    exact (by exact_mod_cast hO : (O.card : ℝ) ≤ 2 * (⌊K⌋₊ : ℝ)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
  change (A.card : ℝ) ≤ _
  calc
    _ ≤ ∑ i ∈ O ∩ S, ((C i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ O ∩ S, Λ := Finset.sum_le_sum fun i hi => hc.comp i (hs (Finset.mem_inter.mp hi).2)
    _ = ((O ∩ S).card : ℝ) * Λ := by simp [nsmul_eq_mul]
    _ ≤ (2 * K) * Λ := mul_le_mul_of_nonneg_right
      ((by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : ((O ∩ S).card : ℝ) ≤ O.card).trans hOR) hΛ
    _ ≤ 4 * K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ

end ChaosF.Proofs
