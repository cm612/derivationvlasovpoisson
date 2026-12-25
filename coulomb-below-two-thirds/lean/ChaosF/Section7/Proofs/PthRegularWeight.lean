module

public import ChaosF.Section7.Proofs.PthInnerTw
public import ChaosF.Section7.Proofs.PthRows
public import ChaosF.Section7.Proofs.PthScales

/-! # Positive multipliers remove the cap on the third-label weights -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_regular_gz : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → 2 ≤ gz 2 N := by
  obtain ⟨N₀,hh⟩ := pth_log_small 1 (2 * (eta / 50)) 0 (by norm_num [eta])
  refine ⟨N₀,fun N hn hN => ?_⟩
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp (hh N hn)
  rw [pow_zero] at h
  unfold gz
  linarith

theorem pth_regular_weight {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N}
    {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ} (back : Bool)
    (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hP : P.Ok)
    (hR : 0 < scRf N) (hgz : 2 ≤ gz 2 N) (J : Set ℝ) (hJ : J ⊆ Icc F.α F.θ)
    {i j k : Fin N} (hm : 0 < mu F L Z back i j) (hk : k ∈ (Finset.univ.erase i).erase j) :
    Tw F L back (Z (L.I.from' back)) J i k =
      F.Bw (L.I.from' back) (Z (L.I.from' back)) J i k := by
  have hprof : F.P.Ok := h.prof ▸ hP
  have hrow := (pth_mult_row hprof hm hk).1
  unfold Tw
  refine min_eq_right ((pth_inner_bw_mono F _ _ P Bs T pad Cf cf h hR J hJ i k).trans
    ((pth_inner_bw_row F _ _ P Bs T pad Cf cf h hprof hR i k).trans ?_))
  by_contra! hbig
  exact (not_lt.mpr (hgz.trans (le_mul_of_one_le_right
    ((by norm_num : (0:ℝ) ≤ 2).trans hgz) hbig.le))) hrow

end ChaosF.Proofs
