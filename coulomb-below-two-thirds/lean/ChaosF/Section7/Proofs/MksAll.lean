module

public import ChaosF.Section7.Proofs.StgAnd
public import ChaosF.Section7.Proofs.MksCount
public import ChaosF.Section7.Proofs.MksSlow
public import ChaosF.Section7.Proofs.MksEdge
public import ChaosF.Section7.Proofs.MktThird
public import ChaosF.Section7.Proofs.MktFourth
public import ChaosF.Section7.Proofs.MktPartner

/-! # `MarkSums` on one array, from its six clauses (the statement of `ChaosF.S7.mark_sums_test`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- The signs of the quantities of a restart which occur in the targets of `MarkSums`. -/
theorem mks_target_signs {N : ℕ} (F : Pred) (L : Restart N) (Λl : ℝ) (hL : L.Ok F Λl) (h3 : 3 ≤ N) :
    0 ≤ L.h' ∧ 0 ≤ L.I.h ∧ 0 ≤ L.f' ∧ 0 ≤ (N : ℝ) * scTau N * scRho N * L.f' ∧ 0 ≤ charge N / scRf N ∧
      0 ≤ scum N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : ∀ j : ℤ, 0 ≤ powScale j N := fun j => Real.rpow_nonneg hN0.le _
  have hh : 0 ≤ L.I.h := by
    rcases hL.level with ⟨hh, -, -, -⟩ | ⟨hh, -, -, -⟩ <;> rw [hh] <;> exact hp _
  have hh' : 0 ≤ L.h' := by
    rcases hL.level with ⟨-, -, -, hh'⟩ | ⟨-, -, -, hh'⟩
    · rw [hh']
      exact mul_nonneg (hp _) (hp _)
    · rw [hh']
      exact hp _
  have hf : 0 ≤ L.f' := mul_nonneg (mul_nonneg hN0.le hh') (sq_nonneg _)
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  refine ⟨hh', hh, hf, mul_nonneg (mul_nonneg (mul_nonneg hN0.le (hp _)) (hp _)) hf,
    div_nonneg (by rw [hq]; positivity) (hp _), mul_nonneg (hp _) (hp _)⟩

theorem mks_count_mono (κ : ℝ) : stg_Mono fun F L back Z _ Λ₁ _ _ S =>
    mks_CountP F L back Z (ypos F L back Z) κ Λ₁ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h z hz
  obtain ⟨-, -, -, hA, -, -⟩ := mks_target_signs F L Λl hL h3
  exact (h z hz).trans (mul_le_mul_of_nonneg_right hΛ hA)

theorem mks_slow_mono (κ : ℝ) : stg_Mono fun F L back Z _ Λ₁ _ S₀ S =>
    mks_SlowP F L back Z (ypos F L back Z) κ Λ₁ S₀ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h hO z hz
  obtain ⟨-, hh, -, hA, -, hu⟩ := mks_target_signs F L Λl hL h3
  refine (h hO z hz).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hA (add_nonneg (pow_nonneg hu _) ?_)))
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) (sq_nonneg _)) (pow_nonneg hu _)

theorem mks_edge_mono (κ : ℝ) : stg_Mono fun F L back Z _ Λ₁ _ _ S =>
    mks_EdgeP F L back Z (ypos F L back Z) κ Λ₁ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h z hz
  obtain ⟨-, -, -, hA, hB, -⟩ := mks_target_signs F L Λl hL h3
  exact (h z hz).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hA hB))

/-- **The marker sums** on one array. -/
theorem mks_mark_sums (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => MarkSums F L back Z (ypos F L back Z) κ Λ₁ S₀ S := by
  have h1 := mks_count_marks P hP Bs T pad Cf cf κ (a + 1 + 1 + 1) hκ (by linarith)
  have h2 := mks_slow P hP Bs T pad Cf cf κ (a + 1 + 1 + 1) hκ (by linarith)
  have h3 := mks_edge P hP Bs T pad Cf cf κ (a + 1 + 1 + 1) hκ (by linarith)
  have h4 := mkt_third P hP Bs T pad Cf cf κ (a + 1 + 1 + 1) hκ (by linarith)
  have h5 := mkt_fourth P hP Bs T pad Cf cf κ (a + 1 + 1) hκ (by linarith)
  have h6 := mkt_partner P hP Bs T pad Cf cf κ (a + 1 + 1) hκ (by linarith)
  have m4 : stg_Mono fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L back Z i k ∧ scRf L.nn ≤ L.I.pr F.E back (Z j) (Z k)),
          bn F L back Z S₀ j k ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * (charge L.nn / scRf L.nn * (L.h' / scTau L.nn))) := by
    intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h z hz
    obtain ⟨hh', -, -, hA, hB, -⟩ := mks_target_signs F L Λl hL h3
    have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (h z hz).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hA (mul_nonneg hB (div_nonneg hh' hτ))))
  have m5 : stg_Mono fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L back Z i),
          ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L back Z S₀ i l + bn F L back Z S₀ k l) ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * L.sq) := by
    intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h z hz
    obtain ⟨-, -, -, hA, -, -⟩ := mks_target_signs F L Λl hL h3
    exact (h z hz).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hA (Real.sqrt_nonneg _)))
  have m6 : stg_Mono fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E back (Z i) (Z j)),
        Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j ≤
          Λ₁ * (L.nn * scRho L.nn * charge L.nn) := by
    intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S _ _ hΛ _ h z hz
    have hq : charge N = (N : ℝ)⁻¹ := rfl
    have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine (h z hz).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hρ) ?_))
    change 0 ≤ charge N
    rw [hq]
    positivity
  have m12 := stg_mono_and _ _ (mks_count_mono κ) (mks_slow_mono κ)
  have m34 := stg_mono_and _ _ (mks_edge_mono κ) m4
  have m56 := stg_mono_and _ _ m5 m6
  have h12 := stg_onArray_and P Bs T pad Cf cf (a + 1 + 1) _ _ (mks_count_mono κ) (mks_slow_mono κ) h1 h2
  have h34 := stg_onArray_and P Bs T pad Cf cf (a + 1 + 1) _ _ (mks_edge_mono κ) m4 h3 h4
  have h14 := stg_onArray_and P Bs T pad Cf cf (a + 1) _ _ m12 m34 h12 h34
  have h56 := stg_onArray_and P Bs T pad Cf cf (a + 1) _ _ m5 m6 h5 h6
  have h := stg_onArray_and P Bs T pad Cf cf a _ _ (stg_mono_and _ _ m12 m34) m56 h14 h56
  intro Cl ml Ct mt
  obtain ⟨C, c, hC, hc, m, N₀, g⟩ := h Cl ml Ct mt
  refine ⟨C, c, hC, hc, m, N₀, fun F N L back hN hS hL => ?_⟩
  obtain ⟨G, hG, k⟩ := g F N L back hN hS hL
  refine ⟨G, hG, fun Z hZ S₀ hpr hB => ?_⟩
  obtain ⟨O, hO, q⟩ := k Z hZ S₀ hpr hB
  refine ⟨O, hO, fun S hS' => ?_⟩
  have := q S hS'
  exact ⟨this.1.1.1, this.1.1.2, this.1.2.1, this.2.1, this.1.2.2, this.2.2⟩

end ChaosF.Proofs
