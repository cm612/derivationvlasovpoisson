module

public import ChaosF.Section7.Proofs.StgAnd
public import ChaosF.Section7.Proofs.StgThird
public import ChaosF.Section7.Proofs.StgPartner
public import ChaosF.Section7.Proofs.StgSource
public import ChaosF.Section7.Proofs.StgDirect

/-! # `StrongEdges` on one array, from its four clauses (the statement of `ChaosF.S7.strong_edges_test`).

`hTubes` is the hypothesis of `stg_source_arr` (the weighted clause of `Tubes`), at every level: the union of the bad
events costs one unit of the level at each stage. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- `tiny L c` decreases in `c`. -/
theorem stg_tiny_mono {N : ℕ} (F : Pred) (L : Restart N) (Λl : ℝ) (hL : L.Ok F Λl) (h3 : 3 ≤ N) (c c' : ℝ)
    (hc : c' ≤ c) : tiny L c ≤ tiny L c' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : 0 ≤ L.I.h := by
    rcases hL.level with ⟨hh, -, -, -⟩ | ⟨hh, -, -, -⟩ <;> rw [hh] <;> exact Real.rpow_nonneg hN0.le _
  unfold tiny
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hc))
    (mul_nonneg (Real.rpow_nonneg hN0.le _) hh)

theorem stg_third_mono (κ : ℝ) : stg_Mono fun F L back Z Λ Λ₁ c S₀ S =>
    stg_third F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ _ hc h z hz
  exact (h z hz).trans (stg_tiny_mono F L Λl hL h3 c c' hc)

theorem stg_partner_mono (κ : ℝ) : stg_Mono fun F L back Z Λ Λ₁ c S₀ S =>
    stg_partner F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ _ hc h z hz
  exact (h z hz).trans (stg_tiny_mono F L Λl hL h3 c c' hc)

theorem stg_source_mono (κ : ℝ) : stg_Mono fun F L back Z Λ Λ₁ c S₀ S =>
    stg_source F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ _ hc h z hz
  exact (h z hz).trans (stg_tiny_mono F L Λl hL h3 c c' hc)

theorem stg_direct_mono (κ : ℝ) : stg_Mono fun F L back Z Λ Λ₁ c S₀ S =>
    stg_direct F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  intro F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 ⟨Λl, hL⟩ hΛ _ h z hz
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 ≤ L.I.h := by
    rcases hL.level with ⟨hh, -, -, -⟩ | ⟨hh, -, -, -⟩ <;> rw [hh] <;> exact Real.rpow_nonneg hN0.le _
  exact (h z hz).trans (mul_le_mul_of_nonneg_right hΛ hh)

/-- **Strong edges** on one array. -/
theorem stg_strong_edges (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hTubes : ∀ a' : ℝ, 0 < a' → OnArray P Bs T pad Cf cf a' fun F L back Z _ Λ₁ _ _ S =>
      stg_tubes_weighted F L back Z (ypos F L back Z) κ Λ₁ S) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S =>
      StrongEdges F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  have ha2 : 0 < a + 2 := by linarith
  have e : a + 1 + 1 = a + 2 := by ring
  have h1 := stg_third_array P hP Bs T pad Cf cf κ (a + 1 + 1) hκ (by linarith)
  have h2 := stg_partner_array P hP Bs T pad Cf cf κ (a + 1 + 1) hκ (by linarith)
  have h3 := stg_source_arr P hP Bs T pad Cf cf κ (a + 2) hκ ha2 hTubes
  have h4 := stg_direct_array P hP Bs T pad Cf cf κ (a + 1 + 1) hκ (by linarith)
  rw [← e] at h3
  have h := stg_onArray_and P Bs T pad Cf cf a _ _ (stg_mono_and _ _ (stg_third_mono κ) (stg_partner_mono κ))
    (stg_mono_and _ _ (stg_source_mono κ) (stg_direct_mono κ))
    (stg_onArray_and P Bs T pad Cf cf (a + 1) _ _ (stg_third_mono κ) (stg_partner_mono κ) h1 h2)
    (stg_onArray_and P Bs T pad Cf cf (a + 1) _ _ (stg_source_mono κ) (stg_direct_mono κ) h3 h4)
  intro Cl ml Ct mt
  obtain ⟨C, c, hC, hc, m, N₀, g⟩ := h Cl ml Ct mt
  refine ⟨C, c, hC, hc, m, N₀, fun F N L back hN hS hL => ?_⟩
  obtain ⟨G, hG, k⟩ := g F N L back hN hS hL
  refine ⟨G, hG, fun Z hZ S₀ hpr hB => ?_⟩
  obtain ⟨O, hO, q⟩ := k Z hZ S₀ hpr hB
  refine ⟨O, hO, fun S hS' => (stg_strong_iff F L back Z _ κ _ _ _ S₀ S).2 ?_⟩
  have := q S hS'
  exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩

end ChaosF.Proofs
