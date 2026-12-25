module

public import ChaosF.Section7.RestartDefs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Ordered-pair indexing of the direct-visit price -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

noncomputable def w2_hat_part_pair_set {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ z : ℝ) : Finset (Fin 2 → Fin N) :=
  Finset.univ.filter fun e : Fin 2 → Fin N =>
    Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L b Z S₀ (e 0) (e 1) ∧ scRdir N ≤ L.I.pr F.E b (Z (e 0)) (Z (e 1))

private theorem w2_hat_part_pair_sum {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ e, f e = ∑ i : α, ∑ j : α, f ![i,j] := by
  calc
    _ = ∑ t : α × α, f ((finTwoArrowEquiv α).symm t) :=
      (Equiv.sum_comp (finTwoArrowEquiv α).symm f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

private theorem w2_hat_part_pair_sum_univ {α : Type*} [Fintype α] (S : Finset α) (f : α → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem w2_hat_part_pair_index {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ z : ℝ) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z y κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j) =
      (charge N/z^2) * (∑ e ∈ w2_hat_part_pair_set F L b Z y S₀ S κ z,
        L.I.pb F.E b (Z (e 0)) (Z (e 1))) := by
  let W := charge N/z^2
  let P := Fine F L b Z y κ z (Icc L.I.b L.T')
  let p (i j : Fin N) := L.I.pb F.E b (Z i) (Z j)
  let R (i j : Fin N) := scRdir N ≤ L.I.pr F.E b (Z i) (Z j)
  let J (i : Fin N) := (S.erase i).filter (R i)
  let E (e : Fin 2 → Fin N) := Function.Injective e ∧ (∀ d, e d ∈ S) ∧
    P (e 0) (e 1) ∧ S7.Ne F L b Z S₀ (e 0) (e 1) ∧ R (e 0) (e 1)
  have he (i j : Fin N) : E ![i,j] ↔
      i ∈ S ∧ j ∈ J i ∧ P i j ∧ S7.Ne F L b Z S₀ i j := by
    have hinj : Function.Injective (![i,j] : Fin 2 → Fin N) ↔ j ≠ i := by
      refine ⟨fun h hji => (by decide : (1:Fin 2) ≠ 0) (h hji),?_⟩
      intro hji x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hji h.symm).elim
      · exact (hji h).elim
      · rfl
    have hall : (∀ e : Fin 2, (![i,j] : Fin 2 → Fin N) e ∈ S) ↔ i ∈ S ∧ j ∈ S := by
      refine ⟨fun h => ⟨h 0,h 1⟩,?_⟩
      rintro ⟨hi,hj⟩ e
      fin_cases e
      · exact hi
      · exact hj
    change (Function.Injective (![i,j] : Fin 2 → Fin N) ∧
      (∀ e : Fin 2, (![i,j] : Fin 2 → Fin N) e ∈ S) ∧ P i j ∧
        S7.Ne F L b Z S₀ i j ∧ R i j) ↔ _
    simp only [hinj,hall,J,Finset.mem_filter,Finset.mem_erase]
    tauto
  change (∑ i∈S, ∑ j∈J i, (if P i j then W else 0) *
    (if S7.Ne F L b Z S₀ i j then p i j else 0)) =
      W * ∑ e∈Finset.univ.filter E, p (e 0) (e 1)
  rw [Finset.sum_filter,w2_hat_part_pair_sum,w2_hat_part_pair_sum_univ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    rw [w2_hat_part_pair_sum_univ]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hE : E ![i,j]
    · obtain ⟨_,hj,hf,hn⟩ := (he i j).mp hE
      rw [ite_eq_left hE,ite_eq_left hj,ite_eq_left hf,ite_eq_left hn]
      rfl
    · rw [ite_eq_right hE,mul_zero]
      by_cases hj : j ∈ J i
      swap
      · rw [ite_eq_right hj]
      rw [ite_eq_left hj]
      by_cases hf : P i j
      swap
      · rw [ite_eq_right hf,zero_mul]
      have hn : ¬ S7.Ne F L b Z S₀ i j := fun h => hE ((he i j).mpr ⟨hi,hj,hf,h⟩)
      rw [ite_eq_right hn,mul_zero]
  · simp only [ite_eq_right hi]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    change W * (if E ![i,j] then p i j else 0) = 0
    rw [ite_eq_right (fun h => hi ((he i j).mp h).1),mul_zero]

end ChaosF.Proofs
