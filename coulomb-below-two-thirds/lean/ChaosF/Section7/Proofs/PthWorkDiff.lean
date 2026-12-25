module

public import ChaosF.Section7.Proofs.PthWorkJoin
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthWorkCoef
public import ChaosF.Section7.Proofs.PthWorkScore
public import ChaosF.Section7.Proofs.PthWorkSlow
public import ChaosF.Section7.Proofs.PthShiftSmall

/-! # Work difference on a kept pair, L8290–8380 -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_work_speed_diff {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ) (hz : F.E.Solution Z)
    (i j : Fin N) (b : Bool) :
    |pth_work_speed F L Z i j (!b) - pth_work_speed F L Z i j b| ≤
      Real.exp (max 1 Cf)*(dvv F L Z i + dvv F L Z j) := by
  have hf := pth_work_flow_rel F L Z P Bs T pad Cf cf Λ hN h hok hz i j F.α ⟨le_rfl,h.ok.order⟩
  have hn := (abs_norm_sub_norm_le _ _).trans ((norm_snd_le _).trans hf)
  cases b
  · exact hn
  · exact (abs_sub_comm _ _).le.trans hn

theorem pth_work_diff (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → |pairWork F L Z U false i j - pairWork F L Z U true i j| ≤
      Λ₂ * ∑ z ∈ shells F.E N, ∑ back : Bool, let Zs := Z (L.I.from' back); let y := yv F L Z U back; let J := Icc L.I.b L.T'
        (Ww F L back Zs y κ z J i j * sSup (insert 0 ((fun t => ‖yv F L Z U false i j t - yv F L Z U true i j t‖) '' {t ∈ J | ‖y i j t‖ ≤ κ * z})) +
          Uw F L back Zs y κ z J i j / min 1 (spd F L back Zs i j) * (dvv F L Z i + dvv F L Z j)) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,min c₂ 1,lt_min hc₂ one_pos,?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀,Ct₀,mt₀,hk⟩ := hstep K hK c' ⟨hc'.1,hc'.2.trans (min_le_left _ _)⟩
  refine ⟨max κ₀ 2,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := hk κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨A,hA,hfine⟩ := pth_work_fine hχ Bs pad Cf cf
  obtain ⟨H,hH,hcoef⟩ := pth_work_coef P hP Cf
  let C := 28*pth_work_cost A (2+max 0 (Bs 0)) H
  have hC : 0 < C := by unfold C pth_work_cost; positivity
  refine ⟨C,1,hC,one_pos,0,max 2 (max Nq (max Nr Ns)),?_⟩
  intro F N L Z U S₀ S hN hsetup hd i hi j hj hij hkeep
  have hn : 2 ≤ N := by omega
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hp _
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hp _
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hp _
  have h := hsetup false
  have heρ : F.E.ε N ≤ scRho N := by
    unfold Env.ε coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le h₁
    norm_num [eta]
    linarith [h.env.beta.1]
  have hdev (k) : 0 ≤ dvv F L Z k := (norm_nonneg _).trans
    (step_dvv_ge F L Z pad Cf cf h.env hd.sol (h.ok.start.trans hd.ok.start) hd.ok.order
      (hd.ok.suffix.trans (hd.ok.stop.trans h.ok.stop)) k false L.I.b ⟨hd.ok.order,le_rfl⟩)
  have hδ := add_nonneg (hdev i) (hdev j)
  obtain ⟨hsmall,hearly,hR⟩ := hs N (by omega) hn
  have hscale := pth_work_early_of_scale Cf hn hearly hkeep.2.2.small
    (hc'.2.trans (min_le_right _ _))
  obtain ⟨_,Q',hcont,hQ'⟩ := hQ F N L Z U S₀ S (by omega) hsetup hd i hi j hj hij (hkeep.2.1 false).1
  have hr' := hr N (by omega)
  have hv := pth_work_velocity F L Z U P Bs T pad Cf cf _ hn hsetup hd.ok i j hkeep.2.1 Q'
    hcont (fun t ht => ⟨(hQ' t ht).1,(hQ' t ht).2.2.trans (by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hr') hb.le)⟩) hsmall
  rw [pow_zero,mul_one]
  by_cases hslow : ∀ b, pth_work_speed F L Z i j b ≤ scBf N
  · have hy (b) : ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T') := by
      obtain ⟨_,_,hv'⟩ := hv b
      exact fun t ht => (hv' t ht).1.continuousWithinAt
    exact pth_work_slow F L Z U i j (h.prof.symm ▸ hP) hb hslow hy hδ
      (fun z hz => he.trans_le (pth_work_shell_range F hn h.env.beta z hz).1) (κ := κ) hC.le
  have hw := pth_work_speed_diff F L Z P Bs T pad Cf cf _ hn h hd.ok hd.sol i j
  have hfast (b : Bool) : scBf N/2 ≤ pth_work_speed F L Z i j b := by
    by_contra! hlt
    have hne := (abs_le.mp ((hw b).trans hscale)).2
    apply hslow
    intro a
    cases b <;> cases a <;> simp at hne ⊢ <;> linarith
  refine pth_work_join F L Z U i j P Bs T pad Cf cf _ hsetup hd.ok hn hij
    ((le_max_right _ _).trans hκ) hA.le hH.le he heρ hδ
    (hfine F h.env h.ok.smoothed he heρ) hv hfast ?_
  intro b t ht hy
  have hshift (u) (hu : u ∈ Icc L.I.b L.T') :=
    (hQ' u hu).2.1.trans (mul_le_of_le_one_left hρ.le (hr'.trans (by norm_num)))
  obtain ⟨hY,hXY⟩ := pth_work_score F L Z U P Bs T pad Cf cf _ hn hsetup hd.ok hd.sol i j
    hshift hsmall hR b (hfast b) t ht hy
  have hc := hcoef hb (hfast b) (hw b) ((hw b).trans hscale) hY hXY
  rw [← h.prof] at hc
  exact hc

end ChaosF.Proofs
