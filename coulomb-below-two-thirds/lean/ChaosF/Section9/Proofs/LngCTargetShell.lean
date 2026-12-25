module

public import ChaosF.Section9.Proofs.LngCTargetCross

/-! # Extracting a shell with large impulse on an unentered target -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

theorem lngC_target_shell {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) (hpad : 0 < pad)
    (hend : D.t₀ + D.tf < T + pad) {H : Entries N} (hh : IsHistory D H)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H i)
    (S : Finset ℝ)
    (hs : ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U)
    (hbox : ∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ))
    (hvel : ∀ u ∈ Icc 0 t, ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ sc xr N / 4)
    {A : ℝ} (h : crossP D H D.tf i + S.card * A < imp D H t i) :
    ∃ U ∈ S, A < shellB D H U 0 t i := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₁ : (1 : ℝ) ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn₁
  have hxr : sc xb N ≤ sc (xT + xr) N :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [xb, xT, xr, eta])
  have hr₀ : 0 ≤ sc xr N := Real.rpow_nonneg hp.le _
  have hr₁ : sc xr N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [xr, eta])
  have hcube : (1 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have hpow : 3 * (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (5 : ℝ) := by
    have hsq : (3 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hp.le _)
  have hc : ∀ u ∈ Ico 0 t, ∀ l ∈ cur D H u, D.r u i l ≤ sc xb N →
      ∃ U ∈ S, lngC_ShellContact D U u l i := by
    intro u hu l hl hr
    have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.le.trans ht.2⟩
    have hfree := lngB_pre_entry D H hh hD.range.1 hu.1 (hu.2.trans_le he)
    have hr' : D.r u l i ≤ sc xb N := by rwa [rbv_r_symm D u l i]
    have hw : sc xr N < ‖(D.γ u l).2 - (D.γ u i).2‖ := by
      apply lt_of_not_ge
      intro hbad
      exact (hh.complete u huD i hfree).2.1 ⟨l, hl, hr'.trans hxr, hbad⟩
    let v := ‖(D.γ u l).2 - (D.bar u i).2‖
    have hd := hvel u ⟨hu.1, hu.2.le⟩
    have hlo : sc xr N / 4 ≤ v := by
      have he' := norm_sub_le_norm_sub_add_norm_sub (D.γ u l).2 (D.bar u i).2 (D.γ u i).2
      rw [norm_sub_rev (D.bar u i).2 (D.γ u i).2] at he'
      change ‖(D.γ u l).2 - (D.γ u i).2‖ ≤ v + ‖(D.γ u i).2 - (D.bar u i).2‖ at he'
      linarith only [he', hw, hd, hr₀]
    have hhi : v ≤ (N : ℝ) ^ (5 : ℝ) := by
      have hli := norm_sub_le_norm_sub_add_norm_sub (D.γ u l).2 (D.γ u i).2 (D.bar u i).2
      have hl' := (norm_snd_le (D.γ u l)).trans (hbox l u huD)
      have hi' := (norm_snd_le (D.γ u i)).trans (hbox i u huD)
      change v ≤ _ at hli
      exact (show v ≤ 3 * (N : ℝ) ^ (3 : ℝ) by
        linarith only [hli, hd, hr₁, hcube, hl', hi', norm_sub_le (D.γ u l).2 (D.γ u i).2]).trans hpow
    obtain ⟨U, hU, hlo', hhi'⟩ := hs v ⟨hlo, hhi⟩
    exact ⟨U, hU, hr', hlo', hhi'⟩
  have hsplit := lngC_target_cross hN hD hpad hend hh i ht he S hc
  by_contra! hnone
  have hsum : (∑ U ∈ S, shellB D H U 0 t i) ≤ (S.card : ℝ) * A := by
    calc
      _ ≤ ∑ _U ∈ S, A := Finset.sum_le_sum hnone
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact h.not_ge (hsplit.trans (add_le_add le_rfl hsum))

end ChaosF.Proofs
