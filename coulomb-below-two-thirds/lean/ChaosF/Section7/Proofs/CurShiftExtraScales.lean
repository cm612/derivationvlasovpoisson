module
public import ChaosF.Section7.Proofs.CurScaledExponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace ChaosF.Proofs
open Filter
open scoped Topology

private theorem cur_power_compare (C x y : ℝ) (hxy : x<y) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→C*(N:ℝ)^x≤(N:ℝ)^y := by
  let δ := 1/(max 1 C)
  have hδ : 0<δ := by unfold δ; positivity
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hxy)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (ht.eventually (eventually_le_nhds hδ))
  refine ⟨N₀,?_⟩
  intro N hN hN₂
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : (N:ℝ)^x=(N:ℝ)^(-(y-x))*(N:ℝ)^y := by rw [←Real.rpow_add hn]; congr 1; ring
  rw [hr,←mul_assoc]
  have H := hN₀ N hN
  have hC : 0<max 1 C := by positivity
  have h := mul_le_mul_of_nonneg_left H hC.le
  unfold δ at h
  rw [mul_one_div_cancel hC.ne'] at h
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn.le _)).trans h)
    (Real.rpow_nonneg hn.le _)).trans_eq (one_mul _)

/-- Additional eventual inequalities for the current window.
These are all strict exponent comparisons, including room for the
transition radius and the two frozen displacements. -/
theorem cur_shift_extra_scales (Cf pad : ℝ) (hp : 0<pad) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ β,BetaRange β→
    let r := (N:ℝ)^(-381060*eta)
    32*scRf N≤r ∧ coreRadius β N≤r/16 ∧
    scRf N≤scH N ∧ scRf N≤scH N*powScale (-90000) N/8 ∧
    2*scRho N≤scRf N ∧ 2*scTau N≤1/2 ∧ scTau N≤pad/2 ∧ Cf*scTau N^2≤1/16 := by
  obtain ⟨N₁,h₁⟩ := cur_power_compare 32 (-501919*eta) (-381060*eta) (by norm_num [eta])
  obtain ⟨N₂,h₂⟩ := cur_power_compare 16 (-665000*eta) (-381060*eta) (by norm_num [eta])
  obtain ⟨N₃,h₃⟩ := cur_power_compare 8 (-501919*eta) (-350880*eta) (by norm_num [eta])
  obtain ⟨N₄,h₄⟩ := cur_power_compare 2 (-565751*eta) (-501919*eta) (by norm_num [eta])
  obtain ⟨N₅,h₅⟩ := cur_power_compare 4 (-100194*eta) 0 (by norm_num [eta])
  obtain ⟨N₆,h₆⟩ := cur_power_compare (2/pad) (-100194*eta) 0 (by norm_num [eta])
  obtain ⟨N₇,h₇⟩ := cur_power_compare (16*Cf) (-200388*eta) 0 (by norm_num [eta])
  refine ⟨N₁+N₂+N₃+N₄+N₅+N₆+N₇,?_⟩
  intro N hN hN₂ β hβ r
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hb : coreRadius β N≤(N:ℝ)^(-665000*eta) := by
    unfold coreRadius
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
    linarith [hβ.1]
  have hR : scRf N=(N:ℝ)^(-501919*eta) := by simp [scRf,powScale]
  have hH : scH N=(N:ℝ)^(-260880*eta) := by simp [scH,powScale]
  have hτ : scTau N=(N:ℝ)^(-100194*eta) := by simp [scTau,powScale]
  have hρ : scRho N=(N:ℝ)^(-565751*eta) := by simp [scRho,powScale]
  have hv : scH N*powScale (-90000) N=(N:ℝ)^(-350880*eta) := by
    unfold scH powScale; rw [←Real.rpow_add hn]; congr 1; push_cast; ring
  have hτ2 : scTau N^2=(N:ℝ)^(-200388*eta) := by
    rw [hτ,←Real.rpow_natCast,←Real.rpow_mul hn.le]; congr 1; ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hR]; exact h₁ N (by omega) hN₂
  · have H := h₂ N (by omega) hN₂
    change 16*(N:ℝ)^(-665000*eta)≤r at H
    linarith
  · rw [hR,hH]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · rw [hR,hv]; linarith [h₃ N (by omega) hN₂]
  · rw [hρ,hR]; exact h₄ N (by omega) hN₂
  · rw [hτ]; have H := h₅ N (by omega) hN₂; rw [Real.rpow_zero] at H; linarith
  · rw [hτ]; have H := h₆ N (by omega) hN₂; rw [Real.rpow_zero] at H
    have H' := (div_le_iff₀ hp).mp (show 2*(N:ℝ)^(-100194*eta)/pad≤1 by simpa only [div_mul_eq_mul_div] using H)
    linarith
  · rw [hτ2]; have H := h₇ N (by omega) hN₂; rw [Real.rpow_zero] at H; linarith

end ChaosF.Proofs
