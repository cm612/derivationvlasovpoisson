module

public import RieszChaos.ProofsB.Cut.AsmRefFixed
public import RieszChaos.ProofsB.Cut.AsmRefIntervals
public import RieszChaos.ProofsB.Cut.AsmTripleScaled
public import RieszChaos.ProofsB.Cut.AsmRefTail
public import RieszChaos.ProofsB.Cut.AsmGateRows
public import RieszChaos.ProofsB.Cut.FinalPair
public import RieszChaos.ProofsB.Cut.PathInputs

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter

set_option maxHeartbeats 770000 in
/-- E4 and E5 bound the exact reference piece, with a relative-speed cutoff
that uses half of the available power loss. -/
theorem cut_asm_ref_rows (E4 : cut_E4) (E5 : cut_E5)
    (D : CutTrial) (hf : cut_flow_smooth D)
    (ha : ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hraw : cut_asm_raw_integrable_at D) (hEnv : cut_asm_ref_raw_envelope D) :
    cut_asm_ref_at D := by
  have hg := cut_path_trial D
  obtain ⟨C,hC,HF⟩ := cut_asm_reference_fixed D hg (cut_asm_ref_remainder_meas D hf ha)
  obtain ⟨K,hK,HK⟩ := cut_asm_visit_clip_bound D hg
  obtain ⟨A,hA,HA⟩ := cut_asm_gate_deriv_support D
  have H₄ := E4 D
  have H₅ := cut_asm_triple_scaled_l1 E5 D
  unfold cut_asm_ref_at cut_uniform
  filter_upwards [H₄,H₅,hraw,eventually_ge_atTop (1:ℕ)] with n H₄ H₅ Hraw hn
  intro η hη
  let δ := η/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C₄,hC₄,H₄⟩ := H₄ δ hδ
  obtain ⟨C₅,hC₅,H₅⟩ := H₅ δ hδ
  obtain ⟨L,hL,HL⟩ := cut_asm_ref_tail D hEnv n (by omega) δ 1 hδ
  refine ⟨(A+1)*C₅+(1+2*K)*C₅+10*C*C₄+L,by positivity,?_⟩
  filter_upwards [H₄,H₅,Hraw,HL,eventually_ge_atTop (2:ℕ),
    S11.eventually_forty_m_le_h D.row D.hrow]
      with N H₄ H₅ Hraw HL hN Hmh
  intro s hs
  let h := signH D.row N
  let m := signm D.row N
  let l := 20*m
  let R := (N:ℝ)^δ
  let G := cut_asm_gain_scale D.row N
  let β₀ := cut_asm_ref_coefficient₀ D N
  let β₁ := cut_asm_ref_beta D N
  let X := switchC D.χ D.row N
  let Y := cut_asm_visit_clip D N s R
  have h1 : 1 ≤ N := by omega
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hn₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : 0 < m := signm_pos D.row h1
  have hh : 0 < h := signH_pos D.row h1
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hlh : l ≤ h := by dsimp [l,m,h]; linarith only [hm,Hmh]
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  have hR : 1 ≤ R := Real.one_le_rpow hn₁ hδ.le
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hG : 0 ≤ G := (Real.rpow_nonneg hn₀.le _).trans (cut_asm_ref_gain_lower D.row D.hrow h1)
  have hRp : R*R = (N:ℝ)^η := by
    dsimp [R]
    rw [← Real.rpow_add hn₀,show δ+δ=η by dsimp [δ]; ring]
  have hb₀ (u : ℝ) (hu : u ∈ Ioc l h) : |β₀ u| ≤ A+1 := by
    obtain ⟨hW₀,hW₁⟩ := cut_asm_taper_bounds hh ⟨hl.trans hu.1.le,hu.2⟩
    have hb := HA N h1 u
    have hAb : |m*deriv (cut_asm_eta_smooth D N) u| ≤ A :=
      hb.trans (by split_ifs <;> simp [hA])
    unfold β₀ cut_asm_ref_coefficient₀
    rw [abs_mul,abs_of_nonneg hW₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hW₁).trans (by linarith only [hAb])
  have hb₁ (u : ℝ) (hu : u ∈ Ioc l h) : |β₁ u| ≤ 1 := by
    have hu₀ : 0 ≤ u := hl.trans hu.1.le
    obtain ⟨hW₀,hW₁⟩ := cut_asm_taper_bounds hh ⟨hu₀,hu.2⟩
    have hχ := D.hχ.mem_Icc (div_nonneg hu₀ (show 0 ≤ 20*m by positivity))
    unfold β₁ cut_asm_ref_beta
    rw [cut_asm_ref_eta_eq D h1 hu₀,abs_mul,abs_of_nonneg hW₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hW₁).trans
      (by unfold cutEta; exact abs_le.mpr ⟨by linarith [hχ.2],by linarith [hχ.1]⟩)
  have hX (z w : Phase) : |X z w| ≤ (1:ℝ)*switchS D.row N z w := by
    unfold X
    rw [abs_of_nonneg (swi_C_nonneg D.hχ D.row N z w),one_mul]
    exact swi_C_le_S D.hχ D.row N z w
  have hY (z w : Phase) : |Y z w| ≤ (1+2*K)*R*switchS D.row N z w := by
    apply (HK N hN s hs' R (zero_le_one.trans hR) z w).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold switchS; split_ifs <;> norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hR hK,hR]
  have hXY : 0 < (1+2*K)*R := by positivity
  have H₀ := H₅ s hs β₀ X (A+1) 1 (by positivity) one_pos
    (cut_asm_ref_beta_zero_cont D N).measurable (swi_C_contDiff D.hχ D.row h1).continuous.measurable hb₀ hX
  have H₁ := H₅ s hs β₁ Y 1 ((1+2*K)*R) one_pos hXY
    (cut_asm_ref_beta_cont D N).measurable (cut_asm_visit_clip_meas D hg h1 s hs' R) hb₁ hY
  rw [cut_asm_ref_beta_triple D n h1 s Y hlh] at H₁
  obtain ⟨HTi,HT⟩ := HL s hs
  have hE₄ := (H₄ s hs).trans (mul_le_mul_of_nonneg_left
    (cut_asm_two_visit_rate D.row D.hrow h1) (show 0 ≤ C₄*R by positivity))
  have hFull := HF n N s R hN hs' (zero_le_one.trans hR) hlh
    (fun Z i j => cut_asm_ref_visit_interval D hf n h1 (ha N h1) s Z i j)
    (fun Z i j e _ => cut_asm_ref_linear_intervals D hf n h1 (ha N h1) s R Z i j hlh e)
    (fun i j hij => ⟨cut_asm_two_visit_integrable D n h1 s hs' i j (Hraw s hs i j hij),HTi i j hij⟩)
    (C₄*R*(5*G)) (L*(N:ℝ)^(-(1:ℝ))) ((A+1)*1*(C₅*R*G))
    (1*((1+2*K)*R)*(C₅*R*G)) hE₄ HT H₀.1 H₁.1 H₀.2 H₁.2
  have hgain : (N:ℝ)^(-(1:ℝ)) ≤ G := cut_asm_ref_gain_lower D.row D.hrow h1
  have hRG : 0 ≤ R*G := by positivity
  have hB₀ : (A+1)*1*(C₅*R*G) ≤ ((A+1)*C₅)*(R*R)*G := by
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hRG) (show 0 ≤ (A+1)*C₅ by positivity)
    nlinarith only [hb]
  have hB₄ : C*(1+R)*(C₄*R*(5*G)) ≤ (10*C*C₄)*(R*R)*G := by
    have hb := mul_le_mul_of_nonneg_right (show 1+R ≤ 2*R by linarith only [hR])
      (show 0 ≤ C*(C₄*R*(5*G)) by positivity)
    nlinarith only [hb]
  have hRR : 1 ≤ R*R := one_le_mul_of_one_le_of_one_le hR hR
  have hBT : L*(N:ℝ)^(-(1:ℝ)) ≤ L*(R*R)*G := by
    calc
      _ ≤ L*G := mul_le_mul_of_nonneg_left hgain hL
      _ ≤ L*((R*R)*G) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hG hRR) hL
      _ = _ := by ring
  refine hFull.2.trans ?_
  change _ ≤ ((A+1)*C₅+(1+2*K)*C₅+10*C*C₄+L)*(N:ℝ)^η*G
  rw [← hRp]
  nlinarith only [hB₀,hB₄,hBT]

/-- All reference rows, with the global score input used only on the
mixture's discarded high-relative-speed edges. -/
theorem cut_asm_ref_all (hFlow : ∀ D, cut_flow_smooth D)
    (hSymbol : ∀ D, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h1 : cut_E1) (h4 : cut_E4) (h5 : cut_E5) : ∀ D, cut_asm_ref_at D := by
  have hsc : cut_forest_mixture cut_asm_ref_mix_score := by
    intro D hm ha
    obtain ⟨C,hC,H⟩ := hscore D hm ha one_pos
    exact ⟨C,hC,H.mono fun _ H t ht z => by simpa only [Real.rpow_one] using (H t ht).1 z⟩
  intro D
  exact cut_asm_ref_rows h4 h5 D (hFlow D) (hSymbol D)
    (cut_final_pair_raw h1 D) (cut_asm_ref_envelope hsc D)

end RieszChaos.ProofsB
