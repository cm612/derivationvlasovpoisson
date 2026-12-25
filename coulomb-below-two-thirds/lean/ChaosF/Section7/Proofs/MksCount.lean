module

public import ChaosF.Section7.Proofs.MksClauses
public import ChaosF.Section7.Proofs.TasmBase

/-! # Point D: the count clause `mks_count_marks` of `MarkSums` (Job MKa, TeX L8060-8140)

Statement as in `MksClauses.lean` (the definitions `mks_CountP` and `OnArray` are used unchanged).
One class of triples: fine pair `(i,j)`, and `k` within `5R` of `i` in the marker window of length `8h'`, speeds `≤ L²`.
The assembly lemmas are in `TasmBase.lean`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- **Count** (L8060-8140): the weighted number of marked pairs `(i,k)` for a fine pair `(i,j)`. -/
theorem mks_count_marks (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _S₀ S => mks_CountP F L back Z (ypos F L back Z) κ Λ₁ S := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray P hP Bs T pad Cf cf a ha _ fun Cl ml C₀ m₀ hC₀ => ?_
  obtain ⟨C, hC, m, N₁, hcl⟩ := tasm_triple_class P hP Bs T pad Cf cf κ (a + 1) hκ0 (by linarith) 0 1 0
  obtain ⟨N₂, hlev⟩ := tasm_level 0
  obtain ⟨N₃, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  obtain ⟨N₄, hsm⟩ := tasm_pow_le (10 * Cf) (-602113) 0 (by norm_num)
  refine ⟨6000 * C * (C₀ + 1) ^ 2, by positivity, m + 2 + 2 * m₀, N₁ + N₂ + N₃ + N₄ + 3,
    fun F N L back hN hS hL => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- scales
  have hL1 := (tasm_logScale N h3).1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  obtain ⟨hh0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hρ : κ * scRho N ≤ scRf N := hκρ N (by omega)
  have hsmall : 10 * Cf * (scTau N * scRf N) ≤ 1 := by
    have h := hsm N (by omega)
    have e : scTau N * scRf N = powScale (-602113) N := by
      unfold scTau scRf powScale
      rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
    have e0 : powScale 0 N = 1 := by simp [powScale]
    rwa [e, ← e0]
  -- the class
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh0
  have hab : L.I.a ≤ L.I.b := hL.order
  obtain ⟨G, hG, hGp⟩ := hcl F N L back (by omega) hS ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩ hab
    hL.suffix hL.stop Unit (by simp) (by simp) (fun _ => t₁) (fun _ => t₁ + 8 * L.h') (fun _ => 5 * scRf N)
    (fun _ => 2 * logScale N ^ 2) (fun _ => 5 * logScale N ^ 2) (fun _ => by
      refine ⟨ht1, by linarith, ht2, by linarith, by linarith, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * logScale N ^ 2 by linarith)
          (show (0 : ℝ) ≤ 8 * L.h' by linarith)
        rw [add_sub_cancel_left]; linarith
      · have e : Cf * scTau N * (5 * scRf N) = (10 * Cf * (scTau N * scRf N)) / 2 := by ring
        rw [e]; linarith)
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcount⟩ := hGp Z hZ
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  intro S₀ _ _
  refine ⟨O, hO.trans ?_, fun S S' _ hSO hSS hCo Λ Λ₁ c hΛ => ?_⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (pow_le_pow_right₀ hL1 (by omega))
      (pow_nonneg hL0 _) (by positivity)) hp0
    have h1 : (1 : ℝ) ≤ (C₀ + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
  -- the sum
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  refine (tasm_sum_shell F L back Z κ hκ0.le (ypos F L back Z) z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ((((S.erase i).erase j).filter (Marked' F L back Z i)).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = tasm_tri S (Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T'))
      (fun i _ k => Marked' F L back Z i k) := ⟨_, rfl⟩
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j then
      ((((S.erase i).erase j).filter (Marked' F L back Z i)).card : ℝ) else 0) = (𝒮.card : ℝ) := by
    rw [h𝒮, ← tasm_card_triples]
    push_cast
    rfl
  rw [hsum]
  obtain ⟨hdeg, hDb⟩ : (∀ v, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2) ∧
      ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
    have h := fun v => tasm_tri_degree F L back Z P Bs T pad Cf cf κ z' C₀ _ m₀ hS hL hκ0.le hρ hz'ρ hC₀.le hL1
      S' hCo S hSS (fun i _ k => Marked' F L back Z i k) (fun i j k ⟨t, ht, _, _, hx⟩ =>
        ⟨t, ht, hx.trans (by linarith)⟩) v
    refine ⟨fun v => ?_, (h ⟨0, by omega⟩).2⟩
    rw [h𝒮]; exact (h v).1
  have hc := hcount () z' hz' 𝒮 (fun τ hτ i => by
      rw [h𝒮] at hτ
      exact hSO _ ((tasm_mem_tri.1 hτ).2.1 i))
    (fun τ hτ => by
      rw [h𝒮] at hτ
      obtain ⟨hinj, hmem, hfine, t, ht, hta, htb, hx⟩ := tasm_mem_tri.1 hτ
      have hsp : ∀ k, ‖(Z (τ k)).2‖ ≤ logScale N ^ 2 := fun k => hCo.speed _ (hSS (hmem k))
      refine ⟨hinj, hfine, hsp, ?_, t, hwin t ht hta htb, hx⟩
      exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 2]))
    _ hdeg
  -- arithmetic
  have hU : (1 : ℝ) ≤ 5 * logScale N ^ 2 := by linarith
  rw [min_eq_left (one_le_pow₀ hU), mul_one, add_sub_cancel_left] at hc
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 2 * scTau N * z' * L.h' * scRf N ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have e1 : 2 * (charge N / z') * (C * logScale N ^ m * (z' / scRf N) ^ 2 *
      ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * (8 * L.h' * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2))) *
        ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ))
      = (2000 * C * logScale N ^ (m + 2) * Y) * ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) := by
    rw [hq, hY]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hc hq0).trans (e1.le.trans ?_)
  have hA : 0 ≤ 2000 * C * logScale N ^ (m + 2) * Y :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _)) hY0
  refine (mul_le_mul_of_nonneg_left hDb hA).trans ?_
  have hYρ : Y ≤ N * scTau N * scRho N * L.f' := by
    have : (N : ℝ) * scTau N * scRho N * L.f' = (N : ℝ) ^ 2 * scTau N * scRho N * L.h' * scRf N ^ 2 := by
      unfold Restart.f'; ring
    rw [this, hY]
    gcongr
  have hΛ0 : 0 ≤ 6000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 2 + 2 * m₀) :=
    mul_nonneg (by positivity) (pow_nonneg hL0 _)
  calc 2000 * C * logScale N ^ (m + 2) * Y * (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀))
      = (6000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 2 + 2 * m₀)) * Y := by
        rw [pow_add _ (m + 2)]; ring
    _ ≤ Λ₁ * (N * scTau N * scRho N * L.f') := mul_le_mul hΛ hYρ hY0 (hΛ0.trans hΛ)

end ChaosF.Proofs
