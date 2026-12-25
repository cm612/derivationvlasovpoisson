module

public import ChaosF.Section3.Proofs.WsRed
public import ChaosF.Section3.Proofs.CpPC

/-! # Part F, `sel:signed`: piecewise continuity along the trajectory, the member sums, and `ws_red` (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {N : ℕ}

/-- The switch is continuous (it is `Real.smoothTransition`). -/
theorem ws_smooth_cont : Continuous smoothSwitch := by
  have h : smoothSwitch = Real.smoothTransition := by
    funext r
    unfold smoothSwitch
    split_ifs with h0 h1
    · exact (Real.smoothTransition.zero_of_nonpos h0).symm
    · exact (Real.smoothTransition.one_of_one_le h1).symm
    · have hr0 : 0 < r := not_le.1 h0
      have hr1 : r < 1 := not_le.1 h1
      simp [Real.smoothTransition, expNegInvGlue, hr0, h0, h1, sub_pos.2 hr1, not_le.2 hr0,
        not_le.2 (sub_pos.2 hr1)]
  rw [h]
  exact Real.smoothTransition.continuous

/-- The charge is non-negative. -/
theorem ws_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  exact inv_nonneg.2 (Nat.cast_nonneg N)

/-- The pair force is continuous along the trajectory (own copy of `wk_force_cont`). -/
theorem ws_force_cont {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {tf : ℝ} (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (i l : Fin N)
    (hil : i ≠ l) : ContinuousOn (fun u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (Icc 0 tf) := by
  intro u hu
  have hi : ContinuousWithinAt (fun u => (γ u i).1) (Icc 0 tf) u :=
    (hd.system.position i (mem_univ _) u hu).continuousWithinAt
  have hl : ContinuousWithinAt (fun u => (γ u l).1) (Icc 0 tf) u :=
    (hd.system.position l (mem_univ _) u hu).continuousWithinAt
  have hne : (γ u i).1 - (γ u l).1 ≠ 0 :=
    sub_ne_zero.2 (hd.system.distinct u hu i (mem_univ _) l (mem_univ _) hil)
  exact (wk_coreForce_continuousAt hζ hd.pos.2.1 hne).comp_continuousWithinAt
    (f := fun u => (γ u i).1 - (γ u l).1) (hi.sub hl)

theorem ws_psi_cont : Continuous stressPsi := by
  unfold stressPsi
  exact continuous_const.sub (ws_smooth_cont.comp (continuous_norm.sub continuous_const))

/-- `A_g` evaluated along a continuous path is piecewise continuous. -/
theorem ws_cp_Ag {tf : ℝ} {g : ℝ → Pos × Pos → ℝ} {J : Finset ℝ} (hg : Work.Test tf g J) {x v F : ℝ → Pos}
    (hx : ContinuousOn x (Icc 0 tf)) (hv : ContinuousOn v (Icc 0 tf)) (hF : ContinuousOn F (Icc 0 tf)) :
    cp_PC tf (fun u => Work.Ag g u (x u) (v u) (F u)) := by
  refine ⟨J, fun a b ha hab hb hd => ?_⟩
  obtain ⟨G, hG, hEq⟩ := hg.time 1 (by norm_num) a b ha hab hb hd
  have hsub : Icc a b ⊆ Icc 0 tf := Icc_subset_Icc ha hb
  have hpath : ContinuousOn (fun u => (u, (x u, v u))) (Icc a b) :=
    continuousOn_id.prodMk ((hx.mono hsub).prodMk (hv.mono hsub))
  have hGc : ContinuousOn (fun u => G (u, (x u, v u))) (Icc a b) :=
    hG.continuousOn.comp hpath (fun u hu => ⟨hu, mem_univ _⟩)
  have hKc : ContinuousOn (fun u => continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ (G (u, (x u, v u))))
      (Icc a b) := (continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ).continuous.comp_continuousOn hGc
  have hFc : ContinuousOn (fun u => ((0 : Pos), F u)) (Icc a b) :=
    continuousOn_const.prodMk (hF.mono hsub)
  refine ⟨fun u => continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ (G (u, (x u, v u))) ((0 : Pos), F u),
    hKc.clm_apply hFc, fun u hu => ?_⟩
  have hdg : Differentiable ℝ (g u) := (hg.smooth u).differentiable (by simp)
  have hGu := hEq u hu (x u, v u)
  dsimp only
  rw [continuousMultilinearCurryFin1_apply, hGu, iteratedFDeriv_one_apply]
  unfold Work.Ag
  rw [ws_fderiv_path hdg]
  rfl

/-- `H_g` evaluated along a continuous path is piecewise continuous. -/
theorem ws_cp_Hg {tf : ℝ} {g : ℝ → Pos × Pos → ℝ} {J : Finset ℝ} (hg : Work.Test tf g J) {x v w F : ℝ → Pos}
    (hx : ContinuousOn x (Icc 0 tf)) (hv : ContinuousOn v (Icc 0 tf)) (hw : ContinuousOn w (Icc 0 tf))
    (hF : ContinuousOn F (Icc 0 tf)) :
    cp_PC tf (fun u => Work.Hg g u (x u) (v u) (w u) (F u)) := by
  refine ⟨J, fun a b ha hab hb hd => ?_⟩
  obtain ⟨G, hG, hEq⟩ := hg.time 2 (by norm_num) a b ha hab hb hd
  have hsub : Icc a b ⊆ Icc 0 tf := Icc_subset_Icc ha hb
  have hpath : ContinuousOn (fun u => (u, (x u, v u))) (Icc a b) :=
    continuousOn_id.prodMk ((hx.mono hsub).prodMk (hv.mono hsub))
  have hGc : ContinuousOn (fun u => G (u, (x u, v u))) (Icc a b) :=
    hG.continuousOn.comp hpath (fun u hu => ⟨hu, mem_univ _⟩)
  have hK2 : ContinuousOn (fun u => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos × Pos) ℝ
      (G (u, (x u, v u)))) (Icc a b) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos × Pos) ℝ).continuous.comp_continuousOn hGc
  have hK3 : ContinuousOn (fun u => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos × Pos) ℝ
      (G (u, (x u, v u))) ((0 : Pos), w u)) (Icc a b) :=
    hK2.clm_apply (continuousOn_const.prodMk (hw.mono hsub))
  have hK4 : ContinuousOn (fun u => continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos × Pos) ℝ (G (u, (x u, v u)))
        ((0 : Pos), w u))) (Icc a b) :=
    (continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ).continuous.comp_continuousOn hK3
  have hFc : ContinuousOn (fun u => ((0 : Pos), F u)) (Icc a b) :=
    continuousOn_const.prodMk (hF.mono hsub)
  refine ⟨fun u => continuousMultilinearCurryFin1 ℝ (Pos × Pos) ℝ
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Pos × Pos) ℝ (G (u, (x u, v u)))
        ((0 : Pos), w u)) ((0 : Pos), F u),
    hK4.clm_apply hFc, fun u hu => ?_⟩
  have hGu := hEq u hu (x u, v u)
  dsimp only
  rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply, hGu,
    iteratedFDeriv_two_apply]
  exact ws_Hg_eq (hg.smooth u) (x u) (v u) (w u) (F u)

/-- The sum over the members of `A` as a sum over `A` with indicators. -/
theorem ws_members_ite (A : Finset (Fin N)) (entry : Fin N → ℝ) (G : ℝ → Fin N → Fin N → ℝ) (tf : ℝ) :
    pairs (Sparse.members A entry) tf G = ∫ u in (0:ℝ)..tf, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      if max (entry i) (entry l) ≤ u then G u i l else 0 := by
  unfold pairs
  congr 1
  funext u
  unfold Sparse.members
  simp only [Finset.sum_filter, Finset.filter_filter, max_le_iff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : entry i ≤ u
  · simp only [hi, true_and, if_true]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases h2 : entry l ≤ u <;> by_cases h3 : i < l <;> simp [h2, h3]
  · simp [hi]

/-- Non-negativity of the pair force. -/
theorem ws_pairF_nonneg (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i l : Fin N) : 0 ≤ Sparse.pairF ζ ε Z i l :=
  mul_nonneg (ws_charge_nonneg N) (norm_nonneg _)

/-- Piecewise continuity of a sum over the members with indicators. -/
theorem ws_cp_sum {tf : ℝ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (H : Fin N → Fin N → ℝ → ℝ)
    (hH : ∀ i l, i < l → cp_PC tf (H i l)) :
    cp_PC tf (fun u => ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), if max (entry i) (entry l) ≤ u then H i l u else 0) := by
  refine cp_PC_sum A _ (fun i _ => cp_PC_sum _ _ (fun l hl => ?_))
  exact cp_PC_ite_le _ (hH i l (mem_filter.1 hl).2)

theorem ws_red : ws_redStmt := by
  unfold ws_redStmt
  intro N ζ P Δ C₀ D A entry γ tf hζ hd h2 g J Cg hg hbox
  have hU : 0 < P.U := hd.pos.1
  have htf : 0 ≤ tf := hd.horizon.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hDR : (N : ℝ) ^ (D : ℝ) ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hN1
    push_cast
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hR0 : 0 ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := by positivity
  have hpos : ∀ u ∈ Icc 0 tf, ∀ i, ‖(γ u i).1‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) ∧
      ‖(γ u i).2‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := by
    intro u hu i
    have h1 : ‖γ u i‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) := (hd.box i u hu).trans hDR
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
  have hHb : ∀ u ∈ Icc 0 tf, ∀ (x v : Pos), ‖x‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) →
      ‖v‖ ≤ (N : ℝ) ^ ((2 * D : ℕ) : ℝ) →
      ‖Work.Hg g u x v‖ ≤ Cg ∧ ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg / P.U := by
    intro u hu x v hx hv
    have hb := hbox u hu x v ⟨hx, hv⟩
    have h0 : 0 ≤ P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ := mul_nonneg hU.le (norm_nonneg _)
    refine ⟨by linarith [norm_nonneg (Work.Hg g u x v)], ?_⟩
    rw [le_div_iff₀ hU]
    linarith [mul_comm P.U ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖, norm_nonneg (Work.Hg g u x v)]
  have hCg : 0 ≤ Cg := by
    have h := (hHb 0 ⟨le_rfl, htf⟩ 0 0 (by rw [norm_zero]; exact hR0) (by rw [norm_zero]; exact hR0)).1
    exact le_trans (norm_nonneg (Work.Hg g 0 0 0)) h
  have hX : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 tf) := fun i u hu =>
    (hd.system.position i (mem_univ _) u hu).continuousWithinAt
  have hV : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 tf) := fun i u hu =>
    (hd.system.velocity i (mem_univ _) u hu).continuousWithinAt
  have hF : ∀ i l, i ≠ l → ContinuousOn (fun u => charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
      (Icc 0 tf) := fun i l hil => (ws_force_cont hζ hd i l hil).const_smul (charge N)
  have hpsi : ∀ i l, ContinuousOn (fun u => stressPsi (P.U⁻¹ • ((γ u i).2 - (γ u l).2))) (Icc 0 tf) :=
    fun i l => ws_psi_cont.comp_continuousOn (((hV i).sub (hV l)).const_smul (P.U⁻¹))
  have hcpV : ∀ i l, i < l → cp_PC tf (fun u => (Work.Ag g u (γ u l).1 (γ u i).2 -
      Work.Ag g u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) := by
    intro i l hil
    exact cp_PC_sub (ws_cp_Ag hg (hX l) (hV i) (hF i l hil.ne)) (ws_cp_Ag hg (hX l) (hV l) (hF i l hil.ne))
  have hcpP : ∀ i l, i < l → cp_PC tf (fun u => stressPsi (P.U⁻¹ • ((γ u i).2 - (γ u l).2)) *
      Work.Hg g u (γ u l).1 (γ u l).2 ((γ u i).2 - (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) := by
    intro i l hil
    exact cp_PC_mul (cp_PC_of_continuousOn (hpsi i l))
      (ws_cp_Hg hg (hX l) (hV l) ((hV i).sub (hV l)) (hF i l hil.ne))
  have hBc : ∀ i l, i < l → ContinuousOn (fun u => Sparse.pairF ζ P.ε (γ u) i l *
      ‖(γ u i).2 - (γ u l).2‖ * min 1 (‖(γ u i).2 - (γ u l).2‖ / P.U)) (Icc 0 tf) := by
    intro i l hil
    exact ((continuousOn_const.mul (ws_force_cont hζ hd i l hil.ne).norm).mul
      ((hV i).sub (hV l)).norm).mul ((continuous_const.min continuous_id : Continuous fun y : ℝ => min 1 y).comp_continuousOn
        (((hV i).sub (hV l)).norm.div_const P.U))
  have hIv := (ws_cp_sum A entry (fun i l u => (Work.Ag g u (γ u l).1 (γ u i).2 -
      Work.Ag g u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) hcpV).intervalIntegrable_of
    le_rfl htf le_rfl
  have hIp := (ws_cp_sum A entry (fun i l u => stressPsi (P.U⁻¹ • ((γ u i).2 - (γ u l).2)) *
      Work.Hg g u (γ u l).1 (γ u l).2 ((γ u i).2 - (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      hcpP).intervalIntegrable_of le_rfl htf le_rfl
  have eV := ws_members_ite A entry (fun u i l => (Work.Ag g u (γ u l).1 (γ u i).2 -
      Work.Ag g u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) tf
  have eP := ws_members_ite A entry (fun u i l => stressPsi (P.U⁻¹ • ((γ u i).2 - (γ u l).2)) *
      Work.Hg g u (γ u l).1 (γ u l).2 ((γ u i).2 - (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) tf
  have hBint : IntervalIntegrable (fun u => 10 * Cg * ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      Sparse.pairF ζ P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ * min 1 (‖(γ u i).2 - (γ u l).2‖ / P.U))
      volume 0 tf := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le htf]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    exact continuousOn_finsetSum _ fun l hl => hBc i l (mem_filter.1 hl).2
  unfold Zv ws_Zpsi
  rw [eV, eP, ← intervalIntegral.integral_sub hIv hIp, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le htf (ae_of_all _ fun u hu => ?_) hBint).trans ?_
  · have huI : u ∈ Icc 0 tf := Ioc_subset_Icc_self hu
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    have hil : i < l := (mem_filter.1 hl).2
    by_cases hc : max (entry i) (entry l) ≤ u
    · simp only [hc, if_true]
      have key := ws_pt_bound g u P.U Cg ((N : ℝ) ^ ((2 * D : ℕ) : ℝ)) (γ u l).1 (γ u l).2 (γ u i).2
        (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) hU (hg.smooth u) (hpos u huI l).1
        (hpos u huI l).2 (hpos u huI i).2 (fun v hv => (hHb u huI _ v (hpos u huI l).1 hv).1)
        (fun v hv => (hHb u huI _ v (hpos u huI l).1 hv).2)
      have hFn : ‖charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)‖ = Sparse.pairF ζ P.ε (γ u) i l := by
        rw [norm_smul, Real.norm_of_nonneg (ws_charge_nonneg N)]
        rfl
      rw [hFn] at key
      exact key.trans (le_of_eq (by ring))
    · simp only [hc, if_false, sub_self, norm_zero]
      refine mul_nonneg (mul_nonneg (by norm_num) hCg) ?_
      exact mul_nonneg (mul_nonneg (ws_pairF_nonneg _ _ _ _ _) (norm_nonneg _))
        (le_min zero_le_one (div_nonneg (norm_nonneg _) hU.le))
  · rw [intervalIntegral.integral_const_mul]
    rfl

end ChaosF.Proofs
