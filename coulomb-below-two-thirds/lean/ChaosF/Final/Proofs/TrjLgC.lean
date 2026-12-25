module

public import ChaosF.Final.Proofs.TrjLgB

/-! # Part F, `trj_large`: from the grid times to all times (brief item (3); prefix `lgc_`)

Between two grid times at distance `δ = N^{-10}` the velocities move by at most `2 N²δ ≤ 1`
(the force is bounded by `2 ε^{-2} ≤ 2N²`), and the positions by `B δ` where `B` bounds the
velocities. Hence a grid bound at radius `3ρ` gives the bound at radius `2ρ` at every time. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma lgc_vel_step {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {Z : ℝ → Config N} (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t)
    (i : Fin N) (t s : ℝ) : ‖(Z s i).2 - (Z t i).2‖ ≤ 2 * (N : ℝ) ^ 2 * |s - t| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < ChaosF.coreRadius β N := by
    unfold ChaosF.coreRadius; exact Real.rpow_pos_of_pos hN0 _
  have hbd : ∀ u : ℝ, ‖(ChaosF.newtonField ζ β (Z u) i).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro u
    have h1 := lgb_force_le hζ hε (Z u) i
    have h2 := lgb_eps_sq hβ0 hβ1 hN
    exact h1.trans (by linarith)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (Z u i).2) (f' := fun u => (ChaosF.newtonField ζ β (Z u) i).2)
    (s := univ) (x := t) (y := s) (C := 2 * (N : ℝ) ^ 2)
    (fun x _ => (lgb_snd_hasDeriv hZ i x).hasDerivWithinAt) (fun x _ => hbd x) convex_univ
    (mem_univ t) (mem_univ s)
  rw [Real.norm_eq_abs] at key
  simpa [Real.norm_eq_abs] using key

lemma lgc_pos_step {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} {Z : ℝ → Config N}
    (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) (i : Fin N) {t s B : ℝ} (hts : t ≤ s)
    (hB : ∀ u ∈ Icc t s, ‖(Z u i).2‖ ≤ B) : ‖(Z s i).1 - (Z t i).1‖ ≤ B * (s - t) := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (Z u i).1) (f' := fun u => (Z u i).2) (s := Icc t s) (x := t) (y := s) (C := B)
    (fun x _ => (lgb_fst_hasDeriv hZ i x).hasDerivWithinAt) hB (convex_Icc t s)
    (left_mem_Icc.2 hts) (right_mem_Icc.2 hts)
  rw [Real.norm_of_nonneg (sub_nonneg.2 hts)] at key
  exact key

/-- Grid-to-all-times: a bound at the grid time `t` (radius `3ρ`) gives the bound at radius `2ρ` at
every `s ∈ [t, t + δ]`, `δ = N^{-10}`, provided the velocities at `t` are bounded by `B - 1` and
`B δ ≤ ρ/2`, `2N²δ ≤ 1`. -/
lemma lgc_pointwise {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {Z : ℝ → Config N} (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t)
    {t s ρ B δ : ℝ} (hts : t ≤ s) (hsδ : s - t ≤ δ) (hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1)
    (hB : ∀ i : Fin N, 1 + ‖(Z t i).2‖ ≤ B) (hBδ : B * δ ≤ ρ / 2) :
    (∑ i, ∑ j ∈ univ.erase i, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0)) ≤
      2 * ∑ i, ∑ j ∈ univ.erase i, (if ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ then (1 + ‖(Z t j).2‖) else 0) := by
  -- velocities stay within `B` on `[t, s]`, and move by at most `1`
  have hvel : ∀ i : Fin N, ∀ u ∈ Icc t s, ‖(Z u i).2‖ ≤ B := by
    intro i u hu
    have h1 := lgc_vel_step hζ hβ0 hβ1 hN hZ i t u
    have h2 : |u - t| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
      linarith [hu.2]
    have h3 : 2 * (N : ℝ) ^ 2 * |u - t| ≤ 1 := by
      have : 0 ≤ (N : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 := norm_sub_norm_le (Z u i).2 (Z t i).2
    linarith [hB i]
  have hdisp : ∀ i : Fin N, ∀ u ∈ Icc t s, ‖(Z u i).1 - (Z t i).1‖ ≤ B * δ := by
    intro i u hu
    have h1 := lgc_pos_step hZ i hu.1 (fun v hv => hvel i v ⟨hv.1, hv.2.trans hu.2⟩)
    have h2 : B * (u - t) ≤ B * δ := by
      have hB0 : 0 ≤ B := le_trans (by positivity) (hB i)
      have : u - t ≤ δ := by linarith [hu.2]
      exact mul_le_mul_of_nonneg_left this hB0
    linarith
  have hvel_step : ∀ i : Fin N, ‖(Z s i).2 - (Z t i).2‖ ≤ 1 := by
    intro i
    have h1 := lgc_vel_step hζ hβ0 hβ1 hN hZ i t s
    have h2 : |s - t| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.2 hts)]; exact hsδ
    have : 0 ≤ (N : ℝ) ^ 2 := by positivity
    nlinarith
  have hpair : ∀ i j : Fin N, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0) ≤
      2 * (if ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ then (1 + ‖(Z t j).2‖) else 0) := by
    intro i j
    by_cases h1 : ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ
    · have hx : ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ := by
        have hi := hdisp i s (right_mem_Icc.2 hts)
        have hj := hdisp j s (right_mem_Icc.2 hts)
        have t3 := norm_add₃_le (a := (Z t i).1 - (Z s i).1) (b := (Z s i).1 - (Z s j).1)
          (c := (Z s j).1 - (Z t j).1)
        have e : (Z t i).1 - (Z s i).1 + ((Z s i).1 - (Z s j).1) + ((Z s j).1 - (Z t j).1) =
            (Z t i).1 - (Z t j).1 := by abel
        rw [e] at t3
        have hi' := norm_sub_rev (Z t i).1 (Z s i).1
        have hj' := norm_sub_rev (Z t j).1 (Z s j).1
        linarith
      have hv : ‖(Z s j).2‖ ≤ ‖(Z t j).2‖ + 1 := by
        have := norm_sub_norm_le (Z s j).2 (Z t j).2
        linarith [hvel_step j]
      rw [if_pos h1, if_pos hx]
      linarith [norm_nonneg (Z t j).2]
    · rw [if_neg h1]
      have : (0 : ℝ) ≤ (if ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ then (1 + ‖(Z t j).2‖) else 0) := by
        split_ifs
        · positivity
        · exact le_refl _
      linarith
  calc (∑ i, ∑ j ∈ univ.erase i, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0))
      ≤ ∑ i, ∑ j ∈ univ.erase i, 2 * (if ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ then (1 + ‖(Z t j).2‖) else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = 2 * ∑ i, ∑ j ∈ univ.erase i, (if ‖(Z t i).1 - (Z t j).1‖ ≤ 3 * ρ then (1 + ‖(Z t j).2‖) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- The floor of `s / δ`: a grid index `l` with `l δ ≤ s < (l+1) δ` and `l ≤ T/δ`. -/
lemma lgc_floor (δ : ℝ) (hδ : 0 < δ) (s T : ℝ) (hs : s ∈ Icc 0 T) :
    ∃ l : ℕ, (l : ℝ) * δ ≤ s ∧ s < ((l : ℝ) + 1) * δ ∧ (l : ℝ) ≤ T / δ := by
  refine ⟨⌊s / δ⌋₊, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hs.1 hδ.le))
  · exact (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (s / δ))
  · exact (Nat.floor_le (div_nonneg hs.1 hδ.le)).trans (div_le_div_of_nonneg_right hs.2 hδ.le)

end ChaosF.Proofs
