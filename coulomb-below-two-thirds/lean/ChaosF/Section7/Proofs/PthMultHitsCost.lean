module

public import ChaosF.Section7.Proofs.PthOmitCover
public import ChaosF.Section7.Proofs.PthCompareCard

/-! # Fine-visit costs for targets counted by a coarse tube test -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

private theorem pth_mult_hits_shell {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (h : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (z : ℝ) (hz : F.E.ε N ≤ z)
    (hε : 0 < F.E.ε N)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Fine F L b X y κ z (Icc L.I.b L.T') i j →
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)
    (H : Fin N → Prop) (B : ℝ)
    (hb : ((S.filter (fun i => H i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)).card : ℝ) ≤ B) :
    pth_total S (fun i _ => H i) (Uw F L b X y κ z (Icc L.I.b L.T')) ≤
      B * (Λ * sStar2 F.E N) := by
  let P := fun i j => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N
  let J := fun i => ∃ j ∈ S, j ≠ i ∧ P i j
  let U := Uw F L b X y κ z (Icc L.I.b L.T')
  let q := charge N / z
  let C := Λ * sStar2 F.E N
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hq : 0 ≤ q := div_nonneg hc (hε.le.trans hz)
  have hq' : q ≤ sStar2 F.E N := div_le_div_of_nonneg_left hc hε hz
  have hC : 0 ≤ C := mul_nonneg hΛ (hq.trans hq')
  have hrow (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S.erase i, U i j) ≤ C := by
    let A := (S.erase i).filter fun j => Fine F L b X y κ z (Icc L.I.b L.T') i j
    have hsub : A ⊆ (S.erase i).filter (P i) := by
      intro j hj
      obtain ⟨he, hF⟩ := Finset.mem_filter.mp hj
      obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp he
      exact Finset.mem_filter.mpr ⟨he, hd i hi j hjS hne.symm hF⟩
    have hcard : (A.card : ℝ) ≤ Λ :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h.degree i hi)
    have he : (∑ j ∈ S.erase i, U i j) = ∑ _j ∈ A, q := by
      simp only [A, Finset.sum_filter]
      rfl
    rw [he, Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard hq).trans (mul_le_mul_of_nonneg_left hq' hΛ)
  rw [pth_omit_target S U H]
  calc
    _ ≤ ∑ i ∈ S.filter H, if J i then C else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiS := (Finset.mem_filter.mp hi).1
      by_cases hJ : J i
      · simpa only [ite_eq_left hJ] using hrow i hiS
      · rw [ite_eq_right hJ]
        refine (Finset.sum_eq_zero fun j hj => ?_).le
        obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
        exact ite_eq_right (fun hF => hJ ⟨j, hjS, hne, hd i hiS j hjS hne.symm hF⟩)
    _ = (((S.filter H).filter J).card : ℝ) * C := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [Finset.filter_filter]; exact hb) hC

theorem pth_mult_hits_cost {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ Λ A : ℝ) (S : Finset (Fin N))
    (hN : 2 ≤ N) (hβ : BetaRange F.E.β) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (h : Visits F L b X y κ Λ S)
    (hd : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Fine F L b X y κ z (Icc L.I.b L.T') i j →
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)
    (f : Fin N → Fin N → ℝ)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      f i j ≤ A * ∑ z ∈ shells F.E N, Uw F L b X y κ z (Icc L.I.b L.T') i j)
    (H : Fin N → Prop) (Q : Fin N → Fin N → Prop) (hq : ∀ i ∈ S, ∀ j ∈ S, Q i j → H i)
    (B : ℝ)
    (hb : ((S.filter (fun i => H i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)).card : ℝ) ≤ B) :
    pth_total S Q f ≤ A * (8 * logScale N) * (B * (Λ * sStar2 F.E N)) := by
  let U := fun z => Uw F L b X y κ z (Icc L.I.b L.T')
  let G := fun i j => A * ∑ z ∈ shells F.E N, U z i j
  let C := B * (Λ * sStar2 F.E N)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hC : 0 ≤ C := mul_nonneg ((Nat.cast_nonneg _).trans hb) (mul_nonneg hΛ (div_nonneg hc hε.le))
  have hU z (hz : z ∈ shells F.E N) i j : 0 ≤ U z i j := by
    have hz₀ := hε.trans_le (pth_work_shell_range F hN hβ z hz).1
    dsimp only [U, Uw]
    split
    · exact div_nonneg hc hz₀.le
    · exact le_rfl
  calc
    _ ≤ pth_total S Q G := pth_total_mono S Q _ _ fun i hi j hj hij _ => hw i hi j hj hij
    _ ≤ pth_total S (fun i _ => H i) G := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun j _ _ => mul_nonneg hA (Finset.sum_nonneg fun z hz => hU z hz i j))
      intro j hj
      obtain ⟨he, hQ⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨he, hq i hi j (Finset.mem_of_mem_erase he) hQ⟩
    _ = A * ∑ z ∈ shells F.E N, pth_total S (fun i _ => H i) (U z) := by
      unfold G
      rw [pth_total_mul, pth_total_sum]
    _ ≤ A * ∑ _z ∈ shells F.E N, C := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) hA
      have hzr := pth_work_shell_range F hN hβ z hz
      exact pth_mult_hits_shell F L b X y κ Λ S h hΛ z hzr.1 hε (hd z hzr) H B hb
    _ = A * ((shells F.E N).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pth_compare_card F hN hβ) hA) hC

end ChaosF.Proofs
