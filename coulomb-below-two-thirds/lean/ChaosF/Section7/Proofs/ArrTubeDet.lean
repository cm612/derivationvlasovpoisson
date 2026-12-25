module

public import ChaosF.Section6.PredDefs
public import ChaosF.Section7.Proofs.TupleTrim

/-! # Coarse component bounds for receivers and their partners -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 Classical

theorem arr_tube_det {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (S' S : Finset (Fin N)) (Λ K : ℝ) (P : Fin N → Fin N → Prop) (B : Fin N → Prop)
    (hs : S ⊆ S') (hc : F.Coarse s Z 20 Λ S') (hΛ : 0 ≤ Λ) (hK : 0 ≤ K)
    (hf : ∀ i ∈ S, ∀ j ∈ S, P i j → (F.cgraph s Z 20).Adj i j)
    (hk : ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ P (M e 0) (M e 1) ∧ B (M e 0)) →
        (k : ℝ) ≤ K) :
    ((S.filter fun i => B i ∧ ∃ j ∈ S, P i j).card : ℝ) ≤ 4*K*Λ ∧
      ((((S.filter B) ×ˢ S).filter fun e => P e.1 e.2).card : ℝ) ≤ 4*K*Λ^2 := by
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
      have hn := (hf _ (ht e).1 _ (ht e).2.1 (ht e).2.2.1).ne
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hn heq).elim
      · exact (hn heq.symm).elim
      · rfl
    subst j
    rfl
  obtain ⟨⟨O, hO, hcover⟩, _⟩ := tuple_trim_proof 2 ⌊K⌋₊ T (by decide) hcap
  let A := S.filter fun i => B i ∧ ∃ j ∈ S, P i j
  let C := F.ccomp s Z 20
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
  have hAc : (A.card:ℝ) ≤ 4*K*Λ := by
    calc
      _ ≤ ∑ i ∈ O ∩ S, ((C i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ O ∩ S, Λ := Finset.sum_le_sum fun i hi => hc.comp i (hs (Finset.mem_inter.mp hi).2)
      _ = ((O ∩ S).card : ℝ) * Λ := by simp [nsmul_eq_mul]
      _ ≤ (2 * K) * Λ := mul_le_mul_of_nonneg_right
        ((by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : ((O ∩ S).card : ℝ) ≤ O.card).trans hOR) hΛ
      _ ≤ 4 * K * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ
  refine ⟨hAc,?_⟩
  let D (i : Fin N) := S.filter (P i)
  have hD (i : Fin N) (hi : i ∈ A) : ((D i).card:ℝ) ≤ Λ := by
    have hiS := (Finset.mem_filter.mp hi).1
    refine le_trans ?_ (hc.comp i (hs hiS))
    exact_mod_cast Finset.card_le_card (fun j hj => by
      obtain ⟨hjS,hjP⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf i hiS j hjS hjP).reachable⟩ :
      D i ⊆ C i)
  let R := (A ×ˢ S).filter fun e => P e.1 e.2
  have hR : ((S.filter B) ×ˢ S).filter (fun e => P e.1 e.2) = R := by
    ext e
    simp only [R,A,Finset.mem_filter,Finset.mem_product]
    exact ⟨fun ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ => ⟨⟨⟨h₁,h₂,e.2,h₃,h₄⟩,h₃⟩,h₄⟩,
      fun ⟨⟨⟨h₁,h₂,_⟩,h₃⟩,h₄⟩ => ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩⟩
  have hcount : R.card = ∑ i ∈ A, (D i).card := by
    rw [Finset.card_eq_sum_ones R]
    unfold R
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    exact (Finset.card_eq_sum_ones (D i)).symm
  rw [hR,hcount,Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ A, Λ := Finset.sum_le_sum hD
    _ = (A.card:ℝ)*Λ := by simp [nsmul_eq_mul]
    _ ≤ (4*K*Λ)*Λ := mul_le_mul_of_nonneg_right hAc hΛ
    _ = _ := by ring

end ChaosF.Proofs
