module

public import ChaosF.Section3.Proofs.RegRestart

/-! # Restart marks with room for spatial translations -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set

theorem omi_regular_restart (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ,
      N₀ ≤ N → ∀ D : Block N, D.Physical T pad f → D.tf < pad → ∀ H : Entries N,
      H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O →
      ‖D.γ 0 i‖ ≤ N → t ≤ H.entry D i → ∀ s ∈ Icc 0 t, ∃ z : Phase,
        ref D.φ D.t₀ s z = D.γ s i ∧ ‖z.1‖ + ‖z.2‖ + 10 ≤ (N : ℝ)^7 ∧
        ∀ u ∈ Icc s t, ‖(D.γ u i).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t i ∧
          ‖(D.γ u i).1 - (ref D.φ D.t₀ u z).1‖ ≤ 3 * H.eHat D t i * (u - s) := by
  have hM : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨Nr, hr⟩ := rr_restart T pad Cf cf
  obtain ⟨Ns, hsmall⟩ := vp_sc_small (1 / (42 * max 1 Cf)) (by positivity)
  obtain ⟨Ne, he⟩ := rr_eHat_le (T := T) (pad := pad)
  refine ⟨Nr+Ns+Ne+2, ?_⟩
  intro f hf N hn D hD hpad H hh t hyp ht i hiO hγ hi s hs
  have hN₂ : 2 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
  obtain ⟨z, href, _, htrack⟩ := hr f hf N (by omega) D hD hpad H hh t hyp ht i hiO hγ hi s hs
  have hH := (le_div_iff₀ (mul_pos (by norm_num) hM)).mp (hsmall N (by omega))
  have hH' : 2 * sc eH N ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_right (le_max_left 1 Cf)
      (show 0 ≤ sc eH N from Real.rpow_nonneg (Nat.cast_nonneg N) _)
    nlinarith only [hH, hx]
  have ht₀ : 0 ≤ t := hs.1.trans hs.2
  have hePos := rh_eHat_pos D hD H hh (by omega) ht₀ i
  have heLe : H.eHat D t i ≤ 1 := (he f N (by omega) D H hD hpad hh ⟨ht₀, ht⟩ i hi).trans
    (ro_sc_le_one eds (by norm_num [eds, eta]) N (by omega))
  have hclose : ‖D.γ s i - D.bar s i‖ ≤ H.eHat D t i := by
    apply rr_norm_sub_le
    · exact (rh_target_pos D hD hpad hN₂ H hh hyp ht hs (hs.2.trans hi)).trans
        (mul_le_of_le_one_left hePos.le hH')
    · exact rh_target_vel D hD hpad hN₂ H hh hyp ht hs (hs.2.trans hi)
  have hwin (v : ℝ) (hv : v ∈ Icc 0 s) : D.t₀ + v ∈ paddedWindow T pad :=
    rg_shift_mem D hD hpad ⟨hv.1, hv.2.trans (hs.2.trans ht)⟩
  have hK : max 1 Cf * s ≤ 1 / 21 := by
    have hx := mul_le_mul_of_nonneg_left (hs.2.trans (ht.trans hD.range.2)) hM.le
    nlinarith only [hH, hx]
  have hback : ‖z - D.γ 0 i‖ ≤ 21/20 * H.eHat D t i :=
    rr_back D.φ hf hD.flow hs.1 (rg_t0_mem D hD hpad) hwin hK z (D.γ 0 i)
      (δ := H.eHat D t i) (by rw [href]; exact hclose)
  have hz : ‖z‖ ≤ N + 21/20 := by
    linarith only [norm_sub_norm_le z (D.γ 0 i), hback, heLe, hγ]
  have hpow : 64 * (N : ℝ) ≤ (N : ℝ)^7 := by
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr 6)
      (Nat.cast_nonneg (α := ℝ) N)
    rw [show (2 : ℝ)^6 = 64 by norm_num, show (N : ℝ)^6 * N = (N : ℝ)^7 by ring] at hp
    exact hp
  exact ⟨z, href, by linarith only [norm_fst_le z, norm_snd_le z, hz, hNr, hpow], htrack⟩

lemma omi_regular_speed_limit : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    4*logScale N^2 ≤ (N:ℝ)^5 := by
  refine ⟨3, ?_⟩
  intro N hn hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hL : 0 ≤ logScale N := zero_le_one.trans (ro_logScale_ge hN)
  have hlog : logScale N ≤ 2 * N := by
    have hx := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (N : ℝ))
    change Real.log (2 * (N : ℝ)) ≤ 2 * N
    linarith only [hx]
  have hsq := pow_le_pow_left₀ hL hlog 2
  have hcube : (16 : ℝ) ≤ (N : ℝ)^3 :=
    (by norm_num : (16 : ℝ) ≤ 3^3).trans (pow_le_pow_left₀ (by norm_num) hNr 3)
  nlinarith only [hsq, mul_le_mul_of_nonneg_right hcube (sq_nonneg (N : ℝ))]

end ChaosF.Proofs
