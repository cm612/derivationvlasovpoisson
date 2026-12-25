module

public import ChaosF.Section9.Proofs.LngAPartRestart
public import ChaosF.Section9.Proofs.LngAPartMark
public import ChaosF.Section9.Proofs.LngCPartTrack
public import ChaosF.Section3.Proofs.RfQC

/-! # Reference-flow preparation for the partner selection -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set

private lemma lngA_part_flow_size (P : Pm) (pad K : ℝ) (hp : 0 < pad) (hc : 0 < P.C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → K ≤ sc lngC_part_δ N ∧
      2 * sc xT N < pad ∧ 2 * sc xT N ≤ 1 ∧
      0 ≤ P.Lc N ∧ P.Lc N ≤ sc lngC_part_δ N ∧ 8 ≤ sc lngC_part_δ N := by
  have hδ : 0 < lngC_part_δ := by norm_num [lngC_part_δ, eta]
  obtain ⟨N₁, h₁⟩ := lp_absorb (max 8 K) lngC_part_δ hδ
  obtain ⟨N₂, h₂⟩ := lp_absorb (max (3/pad) 2) (-xT) (by norm_num [xT, eta])
  obtain ⟨N₃, h₃⟩ := rf_polylog P.C lngC_part_δ P.mc hδ
  refine ⟨N₁+N₂+N₃, ?_⟩
  intro N hn hN
  have htop : max 8 K ≤ sc lngC_part_δ N := h₁ N (by omega)
  have htime : max (3/pad) 2 ≤ sc (-xT) N := h₂ N (by omega)
  have hx : 0 < sc xT N := dps_sc_pos hN _
  have he : sc (-xT) N * sc xT N = 1 := by
    rw [lngC_part_mul hN, neg_add_cancel, sc, Real.rpow_zero]
  have hpad₃ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans htime) hx.le
  rw [he, div_mul_eq_mul_div, div_le_iff₀ hp, one_mul] at hpad₃
  have htf₁ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans htime) hx.le
  rw [he] at htf₁
  have hlog := rf_one_le_log hN
  refine ⟨(le_max_right _ _).trans htop, by linarith, htf₁, ?_, h₃ N (by omega),
    (le_max_left _ _).trans htop⟩
  unfold Pm.Lc
  positivity

theorem lngA_part_flow (P : Pm) (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < P.C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {f : ℝ → Phase → ℝ} (D : Block N),
      Ready P D T pad Cf cf f →
      lngC_PartFlow D ∧ 0 ≤ P.Lc N ∧ P.Lc N ≤ sc lngC_part_δ N ∧ 8 ≤ sc lngC_part_δ N := by
  obtain ⟨K, _, hrestart⟩ := lngA_part_restart T pad Cf cf
  obtain ⟨N₁, h₁⟩ := lngA_part_flow_size P pad K hp hc
  obtain ⟨N₂, h₂⟩ := lngA_part_mark T pad Cf cf
  refine ⟨N₁+N₂, ?_⟩
  intro N hn hN f D hR
  obtain ⟨hK, hpad, htime, hC⟩ := h₁ N (by omega) hN
  have htfp : D.tf < pad := hR.physical.range.2.trans_lt hpad
  have htft : D.tf ≤ 1 := hR.physical.range.2.trans htime
  refine ⟨⟨?_, ?_⟩, hC⟩
  · intro i s a hs ha htrack t ht
    have hsmall : sc (-a+lngC_part_δ) N ≤ 1 :=
      dps_sc_le_one (by omega) (by linarith)
    exact h₂ N (by omega) hN D hR.physical hR.data htfp htft i (hR.box i) s hs
      (fun v hv => (htrack v hv).trans hsmall) t ht
  · intro i u a hu htrack s hs
    have hbound : K * sc (-a+lngC_part_δ) N ≤ sc (-a+2*lngC_part_δ) N :=
      lngC_part_absorb hN hK (by linarith)
    obtain ⟨hx, hv⟩ := hrestart D hR.physical hR.data htfp htft i u hu _
      (dps_sc_pos hN _).le htrack s hs
    exact ⟨hx.trans (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hs.2)), hv.trans hbound⟩

end ChaosF.Proofs
