module

public import ChaosF.Section7.Proofs.PdtA

/-! # Monotonicity and congruence of the outer tests in the constants and in the data of the restart -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

theorem pdo_tiny_mono {N : ℕ} (L : Restart N) {c c' : ℝ} (hc : c' ≤ c) (hN : 2 ≤ N) (hh : 0 ≤ L.I.h) :
    tiny L c ≤ tiny L c' := by
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hc)) (mul_nonneg hp hh)

theorem pdo_Ww_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (J : Set ℝ) (i j : Fin N) : 0 ≤ Ww F L back Z y κ z J i j := by
  unfold Ww
  have hq : 0 ≤ charge N := by unfold charge; positivity
  split_ifs
  · positivity
  · exact le_rfl

theorem pdo_Tw_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (J : Set ℝ) (i k : Fin N) :
    0 ≤ Tw F L back Z J i k := by
  unfold Tw Pred.Bw
  refine le_min zero_le_one (mul_nonneg (mul_nonneg ?_ ?_) (integral_nonneg fun u => ?_))
  · unfold charge; positivity
  · unfold scTau powScale; positivity
  · have : 0 ≤ scRf N := by unfold scRf powScale; positivity
    exact inv_nonneg.mpr (pow_nonneg (add_nonneg this (norm_nonneg _)) _)

theorem pdo_bn_nonneg (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (Z : Config N) (S₀ : Finset (Fin N)) (i l : Fin N) :
    0 ≤ bn F L back Z S₀ i l := by
  unfold bn
  split_ifs
  · exact pdt_pb_nonneg _ _ _ _ _
  · exact le_rfl

theorem pdo_devBound_mono {F : Pred} {N : ℕ} {L : Restart N} {back : Bool} {Z : Config N} {Λ Λ' : ℝ}
    {S₀ : Finset (Fin N)} {sl : Fin N → ℝ} (h : DevBound F L back Z Λ S₀ sl) (hΛ : Λ ≤ Λ') (hh : 0 ≤ L.I.h)
    (_hd : 0 ≤ L.I.d) : DevBound F L back Z Λ' S₀ sl := by
  refine ⟨h.nonneg, h.square.trans (mul_le_mul_of_nonneg_right hΛ hh), fun i hi =>
    (h.edges i hi).trans (mul_le_mul_of_nonneg_right hΛ (add_nonneg (mul_nonneg hh (add_nonneg hh ?_))
      (Finset.sum_nonneg fun l _ => pdo_bn_nonneg _ _ _ _ _ _ _)))⟩
  unfold a0 scD likelihoodScale charge
  positivity

/-- `OutTests` is antitone in the threshold `Λ` and in the exponent `c`. -/
theorem pdo_out_mono {F : Pred} {N : ℕ} {L : Restart N} {χ : ℝ → ℝ} {back : Bool} {Z : Config N}
    {y : Fin N → Fin N → ℝ → Pos} {κ Λ Λ' c c' : ℝ} {S₀ S : Finset (Fin N)}
    (h : OutTests F L χ back Z y κ Λ' c S₀ S) (hΛ : Λ ≤ Λ') (hc : c' ≤ c) (hN : 2 ≤ N) (hh : 0 ≤ L.I.h)
    (hd : 0 ≤ L.I.d) : OutTests F L χ back Z y κ Λ c' S₀ S := by
  have ht := pdo_tiny_mono L hc hN hh
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hr : 0 ≤ rr L := by
    unfold rr dPlus scLam powScale
    exact div_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨fun z hz => (h.tail z hz).trans ht, fun z hz => (h.const z hz).trans ht, fun z hz => ?_,
    fun z hz sl hsl => (h.mat z hz sl (pdo_devBound_mono hsl hΛ hh hd)).trans ht⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hτ) ((h.near z hz).trans ht)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pdo_Tw_nonneg _ _ _ _ _ _ _)) (pdo_Ww_nonneg _ _ _ _ _ _ _ _ _ _)
  all_goals
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => pdo_bn_nonneg _ _ _ _ _ _ _
    have h' := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨h'.1, h'.2.trans (mul_le_mul_of_nonneg_right hΛ hr)⟩

section Congr
variable {F : Pred} {N : ℕ} {L L' : Restart N} {χ : ℝ → ℝ} {back : Bool} {Z : Config N}
  {y : Fin N → Fin N → ℝ → Pos} {κ Λ c : ℝ} {S₀ S : Finset (Fin N)}

theorem pdo_out_congr (ha : L'.I.a = L.I.a) (hb : L'.I.b = L.I.b) (hh : L'.I.h = L.I.h)
    (hd : L'.I.d = L.I.d) (hT : L'.T' = L.T') (h : OutTests F L χ back Z y κ Λ c S₀ S) :
    OutTests F L' χ back Z y κ Λ c S₀ S := by
  obtain ⟨⟨a, b, h₁, d, J, Pa⟩, T₁, ℓ, h₂, Em⟩ := L
  obtain ⟨⟨a', b', h₁', d', J', Pa'⟩, T₁', ℓ', h₂', Em'⟩ := L'
  simp only at ha hb hh hd hT
  subst ha hb hh hd hT
  exact ⟨h.tail, h.const, h.near, fun z hz sl hsl => h.mat z hz sl ⟨hsl.nonneg, hsl.square, hsl.edges⟩⟩

theorem pdo_rlist_congr (ha : L'.I.a = L.I.a) (hb : L'.I.b = L.I.b) (hh : L'.I.h = L.I.h)
    (h : RList F L back Z Λ S₀) : RList F L' back Z Λ S₀ := by
  obtain ⟨⟨a, b, h₁, d, J, Pa⟩, T₁, ℓ, h₂, Em⟩ := L
  obtain ⟨⟨a', b', h₁', d', J', Pa'⟩, T₁', ℓ', h₂', Em'⟩ := L'
  simp only at ha hb hh
  subst ha hb hh
  exact ⟨h.gap, h.capped⟩

end Congr

end ChaosF.Proofs
