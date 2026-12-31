module

public import RieszChaos.ProofsB.SignCore.SgmC4C

/-! C4. The assembly: `cut_signed_at` from C1-C3 and `sgm_bad`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C4. The assembly from C1-C3, the change of variables and `sgm_bad`. -/
theorem sgmc_assembly (D : CutTrial)
    (hpos : ∀ N s z, 1 ≤ N → s ∈ Icc 0 D.T → 0 < D.F N s z) (he : sgm_envelope D)
    (h1 : sgm_nbhd D) (h2 : sgm_data D) (h3 : sgm_factor D) (h4 : sgm_bad D) :
    cut_signed_at D := by
  unfold cut_signed_at
  intro r hr
  unfold cut_uniform
  have hloc := sgmc_local D h1 h2 h3 hr
  have hbad := h4 r hr
  obtain ⟨P, hP0, hPt⟩ := sgmc4_target D.row r hr
  filter_upwards [hloc, hbad, eventually_gt_atTop 0] with n hn hbn hn0
  obtain ⟨m, hm⟩ := hn
  intro η hη
  obtain ⟨κ₂, hκ₂, hF⟩ := sgmc_forest_ind D he hr (half_pos hη)
  have hκ₁pos : 0 < min κ₂ (η / 2 / ((r : ℝ) + 1)) :=
    lt_min hκ₂ (by positivity)
  obtain ⟨κ, hκ, hδloc⟩ := hm (min κ₂ (η / 2 / ((r : ℝ) + 1))) hκ₁pos
  have hκ2 : κ ∈ Ioc 0 κ₂ := ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩
  have hκr : κ * (r : ℝ) ≤ η / 2 := by
    have h := hκ.2.trans (min_le_right _ _)
    have h' : κ * ((r : ℝ) + 1) ≤ η / 2 := by
      rwa [le_div_iff₀ (by positivity)] at h
    nlinarith [hκ.1]
  obtain ⟨δ₁, hδ₁, K, hK, hFδ⟩ := hF κ hκ2 m
  obtain ⟨δ₀, hδ₀, C, hC, N₀, hlocal⟩ := hδloc δ₁ hδ₁
  obtain ⟨N₁, hbad'⟩ := hbn δ₀ hδ₀.1 (P + 1 + C) (by linarith)
  refine ⟨C * K + (C + 1), add_nonneg (mul_nonneg hC hK) (by linarith), ?_⟩
  filter_upwards [hFδ δ₀ hδ₀, eventually_ge_atTop N₀, eventually_ge_atTop N₁,
    eventually_ge_atTop 1] with N hFN hN₀ hN₁ hN1
  intro s hs blocks hdisj hvalid hmult u hu
  dsimp only
  have hSm : SgmcMult D blocks := ⟨hvalid, hmult⟩
  let p₁ : SgmPar D r N₁ :=
    { N := N, hN := ⟨hN₁, hN1⟩, s := s, hs := hs, blocks := blocks, disj := hdisj, u := u,
      hu := hu, Z := fun _ => 0 }
  obtain ⟨hint, hb1, hb2⟩ := hbad' p₁ hvalid hmult
  have hres := sgmc4_per_N D hpos hN₀ hN1 η (η / 2) κ δ₀ C K P m hC hK (by ring) hκr hη hP0 s hs
    blocks hdisj hSm u hu hlocal (hFN s hs n hn0 blocks hdisj hSm u hu) hint hb1 hb2
    (hPt N hN1 (signTripleCount blocks) (sgmc4_tc_le blocks))
  have hnn : 0 ≤ (C * K + (C + 1)) * (N : ℝ) ^ η *
      ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
        signM D.row N ^ signTripleCount blocks) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hTn : 0 ≤ (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
        signM D.row N ^ signTripleCount blocks :=
      le_trans (Real.rpow_nonneg hN0 _) (hPt N hN1 (signTripleCount blocks) (sgmc4_tc_le blocks))
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hC hK) (by linarith))
      (Real.rpow_nonneg hN0 _)) hTn
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hnn] at hres
  refine ⟨hint, ?_⟩
  calc |∫ Z, sgmcX D n blocks s u Z ∂productLaw (D.F N) s N|
      ≤ (C * K + (C + 1)) * (N : ℝ) ^ η *
          ((signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N) ^ r *
            signM D.row N ^ signTripleCount blocks) := hres
    _ = (C * K + (C + 1)) * (N : ℝ) ^ η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) /
          signH D.row N) ^ r * signM D.row N ^ signTripleCount blocks := by ring

end RieszChaos.ProofsB
