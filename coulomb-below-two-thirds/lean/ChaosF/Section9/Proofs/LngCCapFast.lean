module

public import ChaosF.Section9.Proofs.LngCCapBundle
public import ChaosF.Section9.Proofs.LngCCapData
public import ChaosF.Section9.Proofs.LngCCapHigh
public import ChaosF.Section9.Proofs.LngCCapLog
public import ChaosF.Section9.Proofs.LngCCapNum
public import ChaosF.Section9.Proofs.LngCCapQ
public import ChaosF.Section9.Proofs.LngCShellTargets

/-! Weighted coverage of the fast shells on every subinterval before entry. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

theorem lngC_cap_fast_shells (hrow : rf_rowStmt) (hS : Work.SignedUnif) (hF : Work.FixedUnif)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ Q : Pm, C * logScale N ^ m ≤ Q.Lv N → ∀ M ≥ 7,
        ∀ z ∈ Icc z₀ (261/1000 + xD), ∀ U : ℝ, sc xr N / 4 ≤ U →
          logScale N ^ 4 * sc eW N ≤ U → U ≤ (N:ℝ)^5 → lngC_Tubes Q M D H t z U := by
  obtain ⟨m₁, κ₀, hκ, hd⟩ := lngC_cap_data ζ hζ T pad Cf cf r hr
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, Cv, hC₀, hCv, N₀, hd⟩ := hd P hP Cs hCs
  obtain ⟨Cq, Cg, hCq, hCg, mg, N₁, hq⟩ := lngC_cap_q hrow hS hF ζ hζ C₀ hC₀
  obtain ⟨Cc, hCc, hcore⟩ := cp_cap_core ζ hζ
  let A := Cc * Real.exp 2 + 1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C, hC, m, N₂, hlog⟩ := lngC_cap_log z₀ Cg (3 * A * Cq) mg hz₀ hCg (by positivity)
  obtain ⟨N₃, hcut⟩ := lngC_shell_cutoff
  obtain ⟨N₄, hbar⟩ := lngC_cap_margin
  obtain ⟨N₅, hnum⟩ := lngC_cap_num Cv hCv.le
  obtain ⟨N₆, hbig⟩ := rf_logbig 4
  by_cases hp : 0 < pad
  swap
  · exact ⟨C, hC, m, 0, fun _ _ _ _ _ _ _ _ _ _ _ _ hR => absurd hR.data.pad_pos hp⟩
  obtain ⟨N₇, hsmall⟩ := lngC_cap_small Cf pad hp
  refine ⟨C, hC, m, max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max N₆ N₇)), ?_⟩
  intro E hζE hT N hn hN R Z te g D hov hR H hh n t hpre Q hL M hM z hz U hu hfast hu5
  obtain ⟨hD, hv, hvel⟩ := hd E hζE hT N (by omega) hN R Z te g D hov hR H hh n t hpre
  obtain ⟨hLv, hcost, δ, hδ, hδz, hCg', hδL⟩ := hlog N (by omega) hN _ hL
  obtain ⟨hx3, hcv, hpad0, h1, h8, hs⟩ := hsmall N (by omega)
  have hL4 := hbig N (by omega)
  obtain ⟨hwu, hLW⟩ := lngC_cap_fast hN hL4 hfast
  have hW : 0 < sc eW N := hD.pos.1
  have hU : 0 < U := by linarith
  have hx : (1:ℝ) ≤ N := by linarith
  have hz0 := hz₀.trans_le hz.1
  have hk : 1 ≤ D.k := hD.pos.2.2.1
  have hε : 0 < D.ε := hD.pos.2.1
  have hpad : D.tf < pad := hR.physical.range.2.trans_lt hpad0
  have ht : t ∈ Icc 0 D.tf := ⟨hpre.1.2.1, hpre.1.2.2.1⟩
  have ht' := ht.2.trans hR.physical.range.2
  have ht1 := ht'.trans h1
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcore' : ∀ y : Pos, ‖coreForce D.ζ D.ε y‖ ≤ Cc / (D.ε + ‖y‖) ^ 2 := by
    rw [hζD]; exact hcore _ hε hD.poly.2.2.2
  have hmk : ∀ i, ∀ u ∈ Icc 0 t, ‖D.γ u i‖ ≤ (N:ℝ)^3 := fun i u h =>
    (hD.box i u h).trans (le_of_eq (Real.rpow_natCast _ _))
  have h8' : 8 * ((|Cf|+1) * t) ≤ U :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (by positivity))
      (by norm_num)).trans (h8.trans hu)
  have hs' : 16 * (100 * logScale N) * (2 * sc xf N) ≤ U / 8 := hs.trans (by linarith)
  have hxu : 2 * sc xf N ≤ U := by
    have hxf := lp_sc_pos (by exact_mod_cast hN) xf
    nlinarith
  have hlen : lngC_slabLen N z U ≤ sc xT N :=
    (lngC_slabLen_le hN z U).trans (mul_le_of_le_one_left
      (lp_sc_pos (by exact_mod_cast hN) xT).le (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)))
  let Y := D.k * (charge N / D.ε) / U * sc z N * max 1 U
  let b := A * (Cq * logScale N ^ 2 * Y)
  have hY : 0 ≤ Y := by
    have hq0 : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg N)
    have hz' := lp_sc_pos (by exact_mod_cast hN) z
    unfold Y
    positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hwin : lngC_cap_Windows Q D H M t z U δ b := by
    intro K Jb a α β hK hK' hcube hcase ha hal hw hka hα0 hαβ hβt hcent hspan
    have hwp : 0 < sc eW N / K := div_pos hW (by linarith)
    have hwW := div_le_self hW.le hK
    obtain ⟨B,hBU,hBw,hBs,hBa,hBα,hBβ,hOK,hfam⟩ :=
      lngC_cap_bundle P Q D hR H hh hpre.1 hN hx3 hpad ht1 hcv hmk hvel z U _ a α β Jb Cc M
        hM hLv (hcut N (by omega) hN z U hz.2 hu) hU hwp hwW (hwW.trans hwu)
        ha hal hlen hw hα0 hαβ hβt hcent h8' hxu hs' hCc hcore'
    have hNum := hnum N (by omega) hN D K U hK hK' hR.physical.beta hk hD.small
      (by linarith) hLW hu5 B hBU hBw (by rw [hBa,hBU]; exact hka)
    have hnc : (B.n : ℝ) ≤ 3 * (sc z N * max 1 B.U) := by
      have hcard := hOK.n_card
      rw [hBβ,hBα,hBa] at hcard
      rw [hBU]
      exact lngC_cap_count hN hz0.le ha hspan hcard
    have hQ := hq N (by omega) hN D H n t hD ht1 δ hδ hCg' K z Cv _ _ _ B hBs hNum (hv K)
      (by
        rcases hcase with rfl | ⟨h, rfl⟩
        · exact Or.inl hOK
        · exact Or.inr ⟨h, hOK⟩)
      (hBU.trans_le hu5) (Real.one_le_rpow hx hz0.le) hcube hnc
    rw [hBU] at hQ
    exact lngC_cap_mono hfam (mul_le_mul_of_nonneg_left hQ hA.le)
  have hmain := lngC_cap_high Q D hR.physical hN hpad H M ht hδ (hδz.trans hz.1) hz.2 hδL hfast
    (fun J => hbar N (by omega) hN D hR.physical.beta z J hz.2) hb hwin
  refine lngC_cap_mono hmain ?_
  have heq : Y = D.k * (charge N / D.ε) * sc z N / min 1 U := by
    unfold Y
    rcases le_total U 1 with h|h
    · rw [min_eq_right h,max_eq_left h]; ring
    · rw [min_eq_left h,max_eq_right h]; field_simp
  rw [← heq]
  exact (show 3*b = 3 * A * Cq * logScale N ^ 2 * Y by unfold b; ring).le.trans
    (mul_le_mul_of_nonneg_right hcost hY)

end ChaosF.Proofs
