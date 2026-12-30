module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.CurShiftTripleIndex

/-! # Tuple indexing of repeated-source weights -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

noncomputable def out_o_hat_rep_set {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ z : ℝ) : Finset (Fin 3 → Fin N) :=
  Finset.univ.filter fun e : Fin 3 → Fin N =>
    Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L false Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L false Z S₀ (e 0) (e 2)

private theorem arr_rep_vec_injective {α : Type*} (i j k : α) :
    Function.Injective (![i,j,k] : Fin 3 → α) ↔ j ≠ i ∧ k ≠ i ∧ k ≠ j := by
  constructor
  · intro h
    exact ⟨fun hji => (by decide : (1:Fin 3) ≠ 0) (h hji),
      fun hki => (by decide : (2:Fin 3) ≠ 0) (h hki),
      fun hkj => (by decide : (2:Fin 3) ≠ 1) (h hkj)⟩
  · rintro ⟨hji,hki,hkj⟩ a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hji h.symm).elim
    · exact (hki h.symm).elim
    · exact (hji h).elim
    · rfl
    · exact (hkj h.symm).elim
    · exact (hki h).elim
    · exact (hkj h).elim
    · rfl

private theorem arr_rep_sum_univ {α : Type*} [Fintype α] (S : Finset α) (f : α → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem out_o_hat_rep_index {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (S₀ S : Finset (Fin N)) (κ z : ℝ) (X : Fin N → Fin N → Fin N → ℝ) :
    ∑ i∈S, ∑ j∈S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j *
        (∑ k∈(S.erase i).erase j, X i j k * bn F L false Z S₀ i k) =
      (charge N/z^2) * (∑ e ∈ out_o_hat_rep_set F L Z y S₀ S κ z,
        L.I.pb F.E false (Z (e 0)) (Z (e 2)) * X (e 0) (e 1) (e 2)) := by
  let W := charge N/z^2
  let F₀ := Fine F L false Z y κ z (Icc L.I.b L.T')
  let p (i k : Fin N) := L.I.pb F.E false (Z i) (Z k)
  let E (e : Fin 3 → Fin N) := Function.Injective e ∧ (∀ d, e d ∈ S) ∧
    F₀ (e 0) (e 1) ∧ S7.Ne F L false Z S₀ (e 0) (e 2)
  have he (i j k : Fin N) : E ![i,j,k] ↔
      i ∈ S ∧ j ∈ S.erase i ∧ k ∈ (S.erase i).erase j ∧ F₀ i j ∧ S7.Ne F L false Z S₀ i k := by
    have hall : (∀ e : Fin 3, (![i,j,k] : Fin 3 → Fin N) e ∈ S) ↔ i ∈ S ∧ j ∈ S ∧ k ∈ S := by
      refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
      rintro ⟨h₁,h₂,h₃⟩ e
      fin_cases e
      · exact h₁
      · exact h₂
      · exact h₃
    change (Function.Injective (![i,j,k] : Fin 3 → Fin N) ∧
      (∀ e : Fin 3, (![i,j,k] : Fin 3 → Fin N) e ∈ S) ∧ F₀ i j ∧ S7.Ne F L false Z S₀ i k) ↔ _
    simp only [arr_rep_vec_injective,hall,Finset.mem_erase]
    tauto
  change (∑ i∈S, ∑ j∈S.erase i,
    (if F₀ i j then W else 0) *
      (∑ k∈(S.erase i).erase j, X i j k * (if S7.Ne F L false Z S₀ i k then p i k else 0))) =
      W * ∑ e ∈ Finset.univ.filter E, p (e 0) (e 2)*X (e 0) (e 1) (e 2)
  rw [Finset.sum_filter,cur_triple_sum,arr_rep_sum_univ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    rw [arr_rep_sum_univ]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S.erase i
    · simp only [ite_eq_left hj]
      rw [arr_rep_sum_univ]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hE : E ![i,j,k]
      · obtain ⟨_,_,hk,hf,hn⟩ := (he i j k).mp hE
        rw [ite_eq_left hE,ite_eq_left hk,ite_eq_left hf,ite_eq_left hn]
        change W*(X i j k*p i k) = W*(p i k*X i j k)
        ring
      · rw [ite_eq_right hE,mul_zero]
        by_cases hk : k ∈ (S.erase i).erase j
        swap
        · rw [ite_eq_right hk]
        rw [ite_eq_left hk]
        by_cases hf : F₀ i j
        swap
        · rw [ite_eq_right hf,zero_mul]
        have hn : ¬ S7.Ne F L false Z S₀ i k := fun h => hE ((he i j k).mpr ⟨hi,hj,hk,hf,h⟩)
        rw [ite_eq_right hn,mul_zero,mul_zero]
    · simp only [ite_eq_right hj]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      change W * (if E ![i,j,k] then p i k * X i j k else 0) = 0
      rw [ite_eq_right (fun h => hj ((he i j k).mp h).2.1),mul_zero]
  · simp only [ite_eq_right hi]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_).symm
    change W * (if E ![i,j,k] then p i k * X i j k else 0) = 0
    rw [ite_eq_right (fun h => hi ((he i j k).mp h).1),mul_zero]

end ChaosF.Proofs
