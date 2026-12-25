module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Scale inequalities for large marks on long intervals -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9

private lemma lngB_mark_R1 {N : ℕ} (hn : 0 < (N : ℝ)) (β k : ℝ) :
    (lp_prm β N k).R1 N = sc (6 * eta + eW) N := by
  change (N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW = _
  exact (Real.rpow_add hn _ _).symm

private lemma lngB_mark_height {N : ℕ} (hn : (1 : ℝ) ≤ N) {β k C : ℝ}
    (hβ : β ≤ 739 / 1000) (hC : C ≤ (N : ℝ) ^ (1 / 1000 : ℝ)) :
    C * (sc xT N * (lp_prm β N k).R1 N) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) := by
  have hp := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right hC ?_).trans ?_
  · rw [lngB_mark_R1 hp]
    exact mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  rw [lngB_mark_R1 hp]
  unfold sc
  simp only [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xT, eW, eta]; linarith)

theorem lngB_inh_mark_scales {CR : ℝ} (hCR : 1 ≤ CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
      7 / 10 ≤ β → β ≤ 739 / 1000 → likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      sc xT N ≤ 1 / 2 ∧
      (∀ V : ℝ, sc eW N ≤ V → k * (N : ℝ) ^ (-β) ≤ 4 * sc xT N * V) ∧
      (∀ V : ℝ, 0 < V → V ≤ (lp_prm β N k).R1 N →
        4 * sc xT N * V ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β)) ∧
      2 * (lp_prm β N k).R1 N ≤ 1 := by
  obtain ⟨N₁, h₁⟩ := lp_absorb 4 (1 / 1000) (by norm_num)
  obtain ⟨N₂, h₂⟩ := lp_absorb CR (1 / 1000) (by norm_num)
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN₀ hN β k hβ₁ hβ₂ _ hk
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have h4 : 4 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := h₁ N (by omega)
  have h2 : 2 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := (by norm_num : (2 : ℝ) ≤ 4).trans h4
  have hxT : 0 < sc xT N := Real.rpow_pos_of_pos hp _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ sc xT N * (N : ℝ) ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left h2 hxT.le
      _ ≤ _ := by
        unfold sc
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [xT, eta])
  · intro V hV
    have hpow : (CR * likelihoodScale N) * (N : ℝ) ^ (-β) ≤ sc xT N * sc eW N := by
      calc
        _ ≤ (((N : ℝ) ^ (1 / 1000 : ℝ)) * likelihoodScale N) * (N : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h₂ N (by omega)) (Real.rpow_nonneg hp.le _))
            (Real.rpow_nonneg hp.le _)
        _ ≤ _ := by
          unfold likelihoodScale sc
          simp only [← Real.rpow_add hp]
          exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xT, eW, eta]; linarith)
    refine ((mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hp.le _)).trans hpow).trans ?_
    have hV₀ : 0 ≤ V := (Real.rpow_nonneg hp.le _ : 0 ≤ sc eW N).trans hV
    exact (mul_le_mul_of_nonneg_left hV hxT.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hxT.le (by norm_num)) hV₀)
  · intro V _ hV
    refine (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 4 * sc xT N)).trans ?_
    rw [mul_assoc]
    exact lngB_mark_height hn hβ₂ h4
  · rw [lngB_mark_R1 hp]
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp.le _)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eW, eta])

theorem lngB_inh_mark_scales2 {CR : ℝ} (hCR : 1 ≤ CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
      7 / 10 ≤ β → β ≤ 739 / 1000 → likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      20 * logScale N ^ 2 * (2 * (lp_prm β N k).Rmax N) ≤ 1 ∧
      (lp_prm β N k).Wr ≤ 2 * (lp_prm β N k).Rmax N ∧
      20 * logScale N ^ 2 * (sc xT N * (lp_prm β N k).R1 N) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) ∧
      (∀ V : ℝ, sc eW N ≤ V →
        k * (N : ℝ) ^ (-β) ≤ 20 * logScale N ^ 2 * (sc xT N * min V ((lp_prm β N k).R1 N))) ∧
      (∀ V : ℝ, (lp_prm β N k).R1 N / logScale N ^ 5 < V → sc eW N ≤ V) := by
  obtain ⟨N₁, h₁⟩ := lngB_inh_mark_scales hCR
  obtain ⟨N₂, h₂⟩ := pth_log_small (40 * CR) (1 / 1000) 2 (by norm_num)
  obtain ⟨N₃, h₃⟩ := pth_log_small 1 (6 * eta) 5 (by norm_num [eta])
  refine ⟨N₁ + N₂ + N₃, ?_⟩
  intro N hN₀ hN β k hβ₁ hβ₂ hk₁ hk₂
  have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1 : ℝ) ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn
  have hp₀ : 0 < likelihoodScale N := Real.rpow_pos_of_pos hp _
  have hk : 0 < k := hp₀.trans_le hk₁
  have hl : 1 ≤ logScale N := st_logScale_one hN
  have hL₂ : 1 ≤ logScale N ^ 2 := one_le_pow₀ hl
  have hLpow : (40 * CR) * logScale N ^ 2 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hp (1 / 1000 : ℝ))).mp (h₂ N (by omega))
    linarith [show 0 < (N : ℝ) ^ (1 / 1000 : ℝ) from Real.rpow_pos_of_pos hp _]
  have hL₅ : logScale N ^ 5 ≤ (N : ℝ) ^ (6 * eta) := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hp (6 * eta))).mp (h₃ N (by omega))
    linarith [show 0 < (N : ℝ) ^ (6 * eta) from Real.rpow_pos_of_pos hp _]
  have hRm : Real.log (2 * (lp_prm β N k).Rmax N) =
      Real.log 2 + (-(174469 / 1000000 : ℝ)) * Real.log N + Real.log k := by
    rw [lp_Rmax_log N hn₂ β k hk, lp_R0_log N hn₂ β k hk]
    ring
  have hloglow : Real.log (likelihoodScale N) ≤ Real.log k := Real.log_le_log hp₀ hk₁
  have hloghigh := Real.log_le_log hk hk₂
  rw [Real.log_mul (by linarith) hp₀.ne', lp_lik_log hn₂] at hloghigh
  rw [lp_lik_log hn₂] at hloglow
  have htwoRm : 0 < 2 * (lp_prm β N k).Rmax N :=
    mul_pos (by norm_num) (lp_Rmax_pos N hn₂ β k hk)
  have hupper : 2 * (lp_prm β N k).Rmax N ≤
      (2 * CR) * (N : ℝ) ^ (-(74154 / 1000000 : ℝ)) := by
    have hposCR : 0 < CR := by linarith
    apply lp_le_of_log htwoRm (mul_pos (by positivity) (Real.rpow_pos_of_pos hp _))
    rw [hRm, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hp _).ne',
      Real.log_mul (by norm_num) hposCR.ne', Real.log_rpow hp]
    linarith
  have hlower : (lp_prm β N k).Wr ≤ 2 * (lp_prm β N k).Rmax N := by
    change sc xr N ≤ _
    apply lp_le_of_log (lp_sc_pos hn₂ xr) htwoRm
    rw [lp_sc_log hn₂, hRm]
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hn
    norm_num [xr, eta]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hR₁ : sc eW N ≤ (lp_prm β N k).R1 N := by
    change sc eW N ≤ (N : ℝ) ^ (6 * eta) * sc eW N
    exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _)
      (Real.one_le_rpow hn (by norm_num [eta]))
  have hxT := lp_sc_pos hn₂ xT
  obtain ⟨_, hW, _, _⟩ := h₁ N (by omega) hN β k hβ₁ hβ₂ hk₁ hk₂
  refine ⟨?_, hlower, ?_, ?_, ?_⟩
  · calc
      _ ≤ (20 * logScale N ^ 2) * ((2 * CR) * (N : ℝ) ^ (-(74154 / 1000000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = (40 * CR * logScale N ^ 2) * (N : ℝ) ^ (-(74154 / 1000000 : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (-(74154 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hLpow (Real.rpow_nonneg hp.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hp]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  · apply lngB_mark_height hn hβ₂
    refine (show 20 * logScale N ^ 2 ≤ 40 * CR * logScale N ^ 2 from ?_).trans hLpow
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro V hV
    have hmin : sc eW N ≤ min V ((lp_prm β N k).R1 N) := le_min hV hR₁
    have hh := mul_le_mul_of_nonneg_left hmin hxT.le
    have hh' := mul_le_mul_of_nonneg_right (show 4 ≤ 20 * logScale N ^ 2 by linarith)
      (mul_nonneg hxT.le ((lp_sc_pos hn₂ eW).le.trans hmin))
    linarith [hW _ le_rfl]
  · intro V hV
    refine le_trans ?_ hV.le
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hl) _)).mpr
    change sc eW N * logScale N ^ 5 ≤ (N : ℝ) ^ (6 * eta) * sc eW N
    rw [mul_comm (sc eW N)]
    exact mul_le_mul_of_nonneg_right hL₅ (lp_sc_pos hn₂ eW).le

end ChaosF.Proofs
