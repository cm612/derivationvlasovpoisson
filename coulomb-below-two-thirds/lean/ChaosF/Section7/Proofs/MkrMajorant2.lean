module

public import ChaosF.Section7.Proofs.MkrMajorant
public import ChaosF.Section6.Proofs.RestoreLogScale
public import RepulsiveChaos.Step.Rest.Scales
public import ChaosF.Section6.Proofs.PriceSelected

/-! # Part F, marker block: the majorant of one moved pair (MkrMajorant2)

`mkr_majorant`: for two classes `C₁ ⊆ C₂` and a pair `e`, a nonnegative majorant `G`, independent of
the offsets `ω` and of the point `x`, with mass `≤ mkrD2 · logScale · R · ∑_{d} bpair e d`, such that
the change of the work `Xval C₁ - Xval C₂` is bounded by the work integral of `G`.
Capped case (some moved weight above `1`): the cube majorant alone. Uncapped case: the displacement
and the multiplier change are both linear in the moved weights.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped NNReal ENNReal RealInnerProductSpace
open S6

/-- The constant of `mkr_majorant`. -/
noncomputable def mkrD2 (Bs : ℕ → ℝ) (CU C₀ Lχ Lφ : ℝ) : ℝ :=
  (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
      (3000*max 0 (Bs 1)+728) +
    (1 + Lχ*(162000+8400*Lφ)) * (2+max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2)

theorem scRho_nonneg (N : ℕ) : 0 ≤ scRho N := by
  unfold scRho powScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _

theorem mkr_cube_nonneg (F : Pred) (N : ℕ) (Bs : ℕ → ℝ) (z : Pos) : 0 ≤ mkrCube F N Bs z := by
  unfold mkrCube
  have hB : (0:ℝ) ≤ 2 + max 0 (Bs 0) := by positivity
  exact mul_nonneg (mul_nonneg hB (scRho_nonneg N)) (Set.indicator_nonneg (fun y _ => by positivity) z)

theorem mkr_cube_mass {F : Pred} {N : ℕ} (Bs : ℕ → ℝ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N) :
    (∫⁻ z, ENNReal.ofReal (mkrCube F N Bs z)) ≤
      ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2))) := by
  have hρ0 : 0 < scRho N := lt_of_lt_of_le hε hρ
  have hB : (0:ℝ) ≤ 2 + max 0 (Bs 0) := by positivity
  have hc : (0:ℝ) ≤ (2 + max 0 (Bs 0)) * scRho N := mul_nonneg hB hρ0.le
  have hpt : ∀ z, ENNReal.ofReal (mkrCube F N Bs z) =
      ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N) *
        ENNReal.ofReal ((Metric.closedBall (0:Pos) (scRho N)).indicator
          (fun y => ((max (F.E.ε N) ‖y‖)^3)⁻¹) z) := by
    intro z
    unfold mkrCube
    rw [ENNReal.ofReal_mul hc]
  calc (∫⁻ z, ENNReal.ofReal (mkrCube F N Bs z))
      = ∫⁻ z, ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N) *
        ENNReal.ofReal ((Metric.closedBall (0:Pos) (scRho N)).indicator
          (fun y => ((max (F.E.ε N) ‖y‖)^3)⁻¹) z) := lintegral_congr hpt
    _ = ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N) *
        ∫⁻ z, ENNReal.ofReal ((Metric.closedBall (0:Pos) (scRho N)).indicator
          (fun y => ((max (F.E.ε N) ‖y‖)^3)⁻¹) z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N) *
        ENNReal.ofReal ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)) :=
        by gcongr; exact restore_capped_cube_mass (F.E.ε N) (scRho N) hε hρ
    _ = ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2))) :=
        (ENNReal.ofReal_mul hc).symm

theorem mkr_abs_combo_capped (c c' f f' : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hc' : 0 ≤ c') (hc1' : c' ≤ 1) :
    |c*f - c'*f'| ≤ |f| + |f'| := by
  have h1 : |c*f| ≤ |f| := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
  have h2 : |c'*f'| ≤ |f'| := by
    rw [abs_mul, abs_of_nonneg hc']; exact mul_le_of_le_one_left (abs_nonneg _) hc1'
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem mkr_abs_combo_uncapped (c c' f f' κ : ℝ) (hc' : 0 ≤ c') (hc1' : c' ≤ 1)
    (hκ : |c - c'| ≤ κ) : |c*f - c'*f'| ≤ |f - f'| + κ*|f| := by
  have e1 : c*f - c'*f' = c'*(f - f') + (c - c')*f := by ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hc']; exact mul_le_of_le_one_left (abs_nonneg _) hc1'
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hκ (abs_nonneg _)

/-- The absolute bound of the work integrand on the probe set, for any shifted array. -/
theorem mkr_abs_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (i j : Fin N) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hb : 0 < scBf N)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hc : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    |inner ℝ (fineK F.E F.Kt N (F.dz s (shift Zh ξ) i j t).1) (F.coef s (shift Zh ξ) i j t)| ≤
      (probeTimeSet (F:=F) s Zh i j).indicator
        (fun _ => (4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖) * mkrCube F N Bs (F.dz s (shift Zh ξ) i j t).1) t := by
  have hCf := h.env.data.C_pos
  have hB0 : 0 ≤ 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖ :=
    mul_nonneg (mul_nonneg (by norm_num) hCf.le) (le_min zero_le_one (norm_nonneg _))
  by_cases hz : ‖(F.dz s (shift Zh ξ) i j t).1‖ ≤ scRho N
  · obtain ⟨hmem, hcoef⟩ := mkr_coef_bound s Zh ξ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace
      hrho hb hξ hc t ht hz
    rw [Set.indicator_of_mem hmem]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (mkr_cube_fine h.env.cut h.ok.smoothed he heρ _) hcoef (norm_nonneg _)
      (mkr_cube_nonneg F N Bs _)).trans_eq (mul_comm _ _)
  · rw [cap_fine_support h.env.cut h.ok.smoothed he heρ (not_le.mp hz).le, inner_zero_left, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB0 (mkr_cube_nonneg F N Bs _)) t

set_option maxHeartbeats 800000 in
/-- The majorant of one moved pair: capped or uncapped. -/
theorem mkr_majorant {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n)
    (a b : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hb₀ : 0 < scBf N)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (CU C₀ : ℝ) (hCU : 0 < CU) (hC₀ : 0 < C₀)
    (hUV : ∀ (E : Env) (Kt : Pos → Pos) (N : ℕ), Cutoff E.ζ → ∀ (hε : 0 < E.ε N) (heρ : E.ε N ≤ scRho N),
      IsSmoothed Bs (E.K N) (scRho N) Kt → ∀ d ≥ 0, ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x-y‖ ≤ d → ‖fineK E Kt N x-fineK E Kt N y‖ ≤ G x+G y) ∧
        (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal
          (16*Real.pi*(2+max 0 (Bs 0))*d + 8*CU*d*(256*Real.pi*
            (Real.logb 2 ((2*scRho N)/(E.ε N))+2)+16*Real.pi) + C₀*d))
    (Lφ Lχ : ℝ≥0) (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N) :
    ∃ G : Pos → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      (∫⁻ z, ENNReal.ofReal (G z)) ≤ ENNReal.ofReal (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N *
        ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d) ∧
      ∀ (ω : Fin n → Pos × Pos) (x : Pos × Pos),
        ENNReal.ofReal |F.Xval s Zh (Icc a b) M ξ C₁ (Function.update ω e x) e -
          F.Xval s Zh (Icc a b) M ξ C₂ (Function.update ω e x) e| ≤
        ENNReal.ofReal (charge N*(4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)) *
        ∫⁻ t in Icc a b ∩ probeTimeSet (F:=F) s Zh (M e).1 (M e).2,
          ENNReal.ofReal (G ((F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1) +
            G ((F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), bpair F s Zh M e d :=
    ⟨_, rfl⟩
  rw [← hS]
  have hCf := h.env.data.C_pos
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hlog₁ : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le h.two
  have hlog := restore_log_scale N h.two F.E.β h.env.beta
  have hlog' : Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ ((Real.log 2)⁻¹+2)*logScale N := hlog
  have hlogs0 : 0 ≤ logScale N := by linarith
  have hρ0 : 0 < scRho N := lt_of_lt_of_le he heρ
  have hB : (0:ℝ) ≤ 2 + max 0 (Bs 0) := by positivity
  have hLχ : (0:ℝ) ≤ (Lχ:ℝ)*(162000+8400*(Lφ:ℝ)) := by positivity
  have hgz : 0 ≤ gz 2 N := by unfold gz; positivity
  have hBw : ∀ i k : Fin N, 0 ≤ F.Bw s Zh (Icc F.α F.θ) i k := fun i k => matching_Bw_nonneg F s Zh _ i k
  have hmin0 : ∀ i k : Fin N, 0 ≤ min 1 (F.Bw s Zh (Icc F.α F.θ) i k) :=
    fun i k => le_min zero_le_one (hBw i k)
  have hbp0 : ∀ d, 0 ≤ bpair F s Zh M e d := fun d => by
    unfold bpair
    exact Finset.sum_nonneg fun l _ => add_nonneg (hmin0 _ _) (hmin0 _ _)
  have hraw0 : ∀ d, 0 ≤ restorePairRow (F:=F) s Zh M e d := fun d => by
    unfold restorePairRow
    exact add_nonneg (add_nonneg (add_nonneg (hBw _ _) (hBw _ _)) (hBw _ _)) (hBw _ _)
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun d _ => hbp0 d
  have hmemM : ∀ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
      (M d).1 ∈ mkrMoved M C₁ C₂ e ∧ (M d).2 ∈ mkrMoved M C₁ C₂ e := by
    intro d hd
    unfold mkrMoved
    constructor <;> (rw [Finset.mem_biUnion]; exact ⟨d, hd, by simp⟩)
  have hne : ∀ d : Fin n, (M d).1 ≠ (M d).2 := fun d h' => Sum.inl_ne_inr (hM (by simpa using h'))
  have hsumK : ∑ k ∈ mkrMoved M C₁ C₂ e, (F.Bw s Zh (Icc F.α F.θ) (M e).1 k +
      F.Bw s Zh (Icc F.α F.θ) (M e).2 k) =
      ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), restorePairRow (F:=F) s Zh M e d := by
    rw [mkr_sum_moved M hM C₁ C₂ e (fun k => F.Bw s Zh (Icc F.α F.θ) (M e).1 k +
      F.Bw s Zh (Icc F.α F.θ) (M e).2 k)]
    apply Finset.sum_congr rfl
    intro d _
    unfold restorePairRow
    ring
  have hΛ0 : 0 ≤ Real.logb 2 (scRho N/F.E.ε N) :=
    Real.logb_nonneg one_lt_two ((one_le_div he).mpr heρ)
  have hΛ : Real.logb 2 (scRho N/F.E.ε N)+2 ≤ ((Real.log 2)⁻¹+2)*logScale N := by
    have hmono : Real.logb 2 (scRho N/F.E.ε N) ≤ Real.logb 2 ((2*scRho N)/F.E.ε N) :=
      Real.logb_le_logb_of_le one_lt_two (div_pos hρ0 he) (by gcongr; linarith)
    linarith [hlog']
  have hcK : ∀ cK : ℝ, cK = (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)) →
      0 ≤ cK := by
    intro cK hcK
    rw [hcK]
    exact mul_nonneg (mul_nonneg hB hρ0.le) (mul_nonneg (by positivity) (by linarith))
  have hX0 : 0 ≤ (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) := by positivity
  have hD2 : (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) ≤
      mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) := by
    unfold mkrD2
    have h1 : 0 ≤ (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
        (3000*max 0 (Bs 1)+728) := by positivity
    nlinarith [mul_nonneg hLχ hX0]
  by_cases hcap : ∃ k ∈ mkrMoved M C₁ C₂ e,
      1 < F.Bw s Zh (Icc F.α F.θ) (M e).1 k ∨ 1 < F.Bw s Zh (Icc F.α F.θ) (M e).2 k
  · -- capped: the cube majorant alone
    obtain ⟨k, hk, hk1⟩ := hcap
    have hS1 : 1 ≤ S := by
      unfold mkrMoved at hk
      rw [Finset.mem_biUnion] at hk
      obtain ⟨d, hd, hkmem⟩ := hk
      have hterm : 1 ≤ min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).1 k) +
          min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).2 k) := by
        rcases hk1 with h1 | h1
        · rw [min_eq_left h1.le]; linarith [hmin0 (M e).2 k]
        · rw [min_eq_left h1.le]; linarith [hmin0 (M e).1 k]
      have hbd : 1 ≤ bpair F s Zh M e d := by
        unfold bpair
        exact hterm.trans (Finset.single_le_sum (f := fun l => min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).1 l) +
          min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).2 l)) (fun l _ => add_nonneg (hmin0 _ _) (hmin0 _ _)) hkmem)
      rw [hS]
      exact hbd.trans (Finset.single_le_sum (f := fun d => bpair F s Zh M e d) (fun d _ => hbp0 d) hd)
    refine ⟨mkrCube F N Bs, mkr_cube_meas F N Bs, mkr_cube_nonneg F N Bs, ?_, ?_⟩
    · refine (mkr_cube_mass Bs he heρ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hA : (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)) ≤
          (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(((Real.log 2)⁻¹+2)*logScale N)) := by
        gcongr
      have hA2 : (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(((Real.log 2)⁻¹+2)*logScale N)) ≤
          (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * (scRf N * logScale N) := by
        have : (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(((Real.log 2)⁻¹+2)*logScale N)) =
            (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * (scRho N * logScale N) := by ring
        rw [this]
        gcongr
      have hR' : (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * (scRf N * logScale N) ≤
          mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * (scRf N * logScale N) :=
        mul_le_mul_of_nonneg_right hD2 (by positivity)
      have hfin : mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * (scRf N * logScale N) ≤
          mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N * S := by
        have hmk : 0 ≤ mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) := hX0.trans hD2
        have : mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N * S =
            mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * (scRf N * logScale N) * S := by ring
        rw [this]
        exact le_mul_of_one_le_right (by positivity) hS1
      exact hA.trans (hA2.trans (hR'.trans hfin))
    · intro ω x
      refine mkr_work_integral s Zh M ξ C₁ C₂ ω e x P Bs T pad Cf cf h a b ha hb (mkrCube F N Bs)
        (mkr_cube_nonneg F N Bs) ?_
      intro t ht
      dsimp only
      have hu := mkr_glue_unit M ξ (Function.update ω e x)
      have hA1 : |inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t)| ≤
          (probeTimeSet (F:=F) s Zh (M e).1 (M e).2).indicator
            (fun _ => (4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) *
              mkrCube F N Bs (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1) t :=
        mkr_abs_bound s Zh _ P Bs T pad Cf cf h hP (M e).1 (M e).2 hexp hsmall hs hspace hrho he heρ hb₀
          (mkr_freeze_unit M C₁ e _ hu) hc t (Icc_subset_Icc ha hb ht)
      have hA2 : |inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t)| ≤
          (probeTimeSet (F:=F) s Zh (M e).1 (M e).2).indicator
            (fun _ => (4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) *
              mkrCube F N Bs (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1) t :=
        mkr_abs_bound s Zh _ P Bs T pad Cf cf h hP (M e).1 (M e).2 hexp hsmall hs hspace hrho he heρ hb₀
          (mkr_freeze_unit M C₂ e _ hu) hc t (Icc_subset_Icc ha hb ht)
      refine (mkr_abs_combo_capped _ _ _ _ (mkr_mult_mem s _ hP (M e).1 (M e).2).1
        (mkr_mult_mem s _ hP (M e).1 (M e).2).2 (mkr_mult_mem s _ hP (M e).1 (M e).2).1
        (mkr_mult_mem s _ hP (M e).1 (M e).2).2).trans ?_
      by_cases hH : t ∈ probeTimeSet (F:=F) s Zh (M e).1 (M e).2
      · simp only [Set.indicator_of_mem hH] at hA1 hA2 ⊢
        linarith [mul_add (4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
          (mkrCube F N Bs (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1)
          (mkrCube F N Bs (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)]
      · simp only [Set.indicator_of_notMem hH] at hA1 hA2 ⊢
        linarith
  · -- uncapped: the displacement and the multiplier change are linear in the moved weights
    push_neg at hcap
    have hSr : ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁), restorePairRow (F:=F) s Zh M e d = S := by
      rw [hS]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨m1, m2⟩ := hmemM d hd
      unfold bpair restorePairRow
      dsimp only
      rw [Finset.sum_pair (hne d), min_eq_right (hcap _ m1).1, min_eq_right (hcap _ m1).2,
        min_eq_right (hcap _ m2).1, min_eq_right (hcap _ m2).2]
      ring
    obtain ⟨Gδ, hGm, hG0, hGd, hGi⟩ := hUV F.E F.Kt N h.env.cut he heρ h.ok.smoothed
      ((3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
        restorePairRow (F:=F) s Zh M e d)
      (mul_nonneg (mul_nonneg (by positivity) hR.le) (Finset.sum_nonneg fun d _ => hraw0 d))
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))*gz 2 N) * S := ⟨_, rfl⟩
    have hκ0 : 0 ≤ κ := by rw [hκdef]; exact mul_nonneg (mul_nonneg hLχ hgz) hS0
    have hmuK : ∀ (ω : Fin n → Pos × Pos) (x : Pos × Pos),
        |F.mult s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 -
          F.mult s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2| ≤ κ := by
      intro ω x
      have hmu := mkr_mult_price_bound s Zh P Bs T pad Cf cf h hP hφ hχ hexp hR hτ hRf hRv hVU M hM
        (glue M ξ (Function.update ω e x)) (fun l => mkr_glue_unit M ξ _ l) C₁ C₂ hC e
      rw [hsumK, hSr] at hmu
      rw [hκdef]
      exact hmu
    have hunif : ∀ δ' : ℝ, 0 ≤ δ' →
        16*Real.pi*(2+max 0 (Bs 0))*δ' + 8*CU*δ'*(256*Real.pi*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)+16*Real.pi) +
          C₀*δ' ≤ ((16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
            logScale N) * δ' := by
      intro δ' hδ'
      have hq : 256*Real.pi*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)+16*Real.pi ≤
          (256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) * logScale N := by
        have hl := mul_le_mul_of_nonneg_left hlog' (show (0:ℝ) ≤ 256*Real.pi by positivity)
        have hl2 := mul_le_mul_of_nonneg_left hlog₁ (show (0:ℝ) ≤ 16*Real.pi by positivity)
        nlinarith
      have t1 : 16*Real.pi*(2+max 0 (Bs 0))*δ' ≤ 16*Real.pi*(2+max 0 (Bs 0))*δ' * logScale N :=
        le_mul_of_one_le_right (by positivity) hlog₁
      have t2 : 8*CU*δ'*(256*Real.pi*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)+16*Real.pi) ≤
          8*CU*δ'*((256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) * logScale N) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have t3 : C₀*δ' ≤ C₀*δ' * logScale N := le_mul_of_one_le_right (by positivity) hlog₁
      nlinarith
    have hgzρ : gz 2 N * scRho N ≤ scRf N := mkr_gz_rho_le N hN
    have hcK0 : 0 ≤ (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)) :=
      hcK _ rfl
    have hcKle : (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)) ≤
        (2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(((Real.log 2)⁻¹+2)*logScale N)) := by
      gcongr
    have hδS : (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
        restorePairRow (F:=F) s Zh M e d = (3000*max 0 (Bs 1)+728)*scRf N * S := by rw [hSr]
    have hJc0 : 0 ≤ 16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀ := by
      positivity
    have hδ0 : 0 ≤ (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
        restorePairRow (F:=F) s Zh M e d :=
      mul_nonneg (mul_nonneg (by positivity) hR.le) (Finset.sum_nonneg fun d _ => hraw0 d)
    have hmassG : (∫⁻ z, ENNReal.ofReal (Gδ z)) ≤
        ENNReal.ofReal ((16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
          logScale N * ((3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
          restorePairRow (F:=F) s Zh M e d)) :=
      hGi.trans (ENNReal.ofReal_le_ofReal (hunif _ hδ0))
    have hκcK : κ * ((2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2))) ≤
        ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * scRf N * S *
          ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * logScale N) := by
      calc κ * ((2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)))
          ≤ κ * ((2 + max 0 (Bs 0)) * scRho N * ((256*Real.pi/3)*(((Real.log 2)⁻¹+2)*logScale N))) :=
            mul_le_mul_of_nonneg_left hcKle hκ0
        _ = ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * (gz 2 N * scRho N) * S *
            ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * logScale N) := by
            rw [hκdef]; ring
        _ ≤ ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * scRf N * S *
            ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * logScale N) := by
            gcongr
    have hX0 : 0 ≤ (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * (logScale N * scRf N * S) := by
      positivity
    have hreal : (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
          logScale N * ((3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
          restorePairRow (F:=F) s Zh M e d) + κ * ((2 + max 0 (Bs 0)) * scRho N *
            ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2))) ≤
        mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N * S := by
      rw [hδS]
      have hexp2 : mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N * S =
          (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
            ((3000*max 0 (Bs 1)+728)) * (logScale N * scRf N * S) +
          (1 + (Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) *
            (logScale N * scRf N * S)) := by
        unfold mkrD2; ring
      have hJ : (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
          logScale N * ((3000*max 0 (Bs 1)+728)*scRf N * S) =
          (16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
            ((3000*max 0 (Bs 1)+728)) * (logScale N * scRf N * S) := by ring
      have hB' : ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) *
            logScale N) * scRf N * S = ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) *
            (logScale N * scRf N * S)) := by ring
      have hC' : ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * ((2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) *
            (logScale N * scRf N * S)) ≤ (1 + (Lχ:ℝ)*(162000+8400*(Lφ:ℝ))) * ((2 + max 0 (Bs 0)) * (256*Real.pi/3) *
            ((Real.log 2)⁻¹+2) * (logScale N * scRf N * S)) := by
        have h1 : (0:ℝ) ≤ (2 + max 0 (Bs 0)) * (256*Real.pi/3) * ((Real.log 2)⁻¹+2) * (logScale N * scRf N * S) :=
          hX0
        exact mul_le_mul_of_nonneg_right (by linarith only []) h1
      rw [hexp2]
      linarith only [hJ, hκcK, hB', hC']
    refine ⟨fun z => Gδ z + κ * mkrCube F N Bs z, ?_, ?_, ?_, ?_⟩
    · exact hGm.add (measurable_const.mul (mkr_cube_meas F N Bs))
    · intro z; exact add_nonneg (hG0 z) (mul_nonneg hκ0 (mkr_cube_nonneg F N Bs z))
    · dsimp only
      have hpt : ∀ z, ENNReal.ofReal (Gδ z + κ * mkrCube F N Bs z) =
          ENNReal.ofReal (Gδ z) + ENNReal.ofReal κ * ENNReal.ofReal (mkrCube F N Bs z) := fun z => by
        rw [ENNReal.ofReal_add (hG0 z) (mul_nonneg hκ0 (mkr_cube_nonneg F N Bs z)), ENNReal.ofReal_mul hκ0]
      calc (∫⁻ z, ENNReal.ofReal (Gδ z + κ * mkrCube F N Bs z))
          = ∫⁻ z, (ENNReal.ofReal (Gδ z) + ENNReal.ofReal κ * ENNReal.ofReal (mkrCube F N Bs z)) :=
            lintegral_congr hpt
        _ = (∫⁻ z, ENNReal.ofReal (Gδ z)) + ENNReal.ofReal κ * ∫⁻ z, ENNReal.ofReal (mkrCube F N Bs z) := by
            rw [lintegral_add_left hGm.ennreal_ofReal, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal ((16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
              logScale N * ((3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
              restorePairRow (F:=F) s Zh M e d)) +
            ENNReal.ofReal κ * ENNReal.ofReal ((2 + max 0 (Bs 0)) * scRho N *
              ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2))) := by
            apply add_le_add hmassG
            gcongr
            exact mkr_cube_mass Bs he heρ
        _ = ENNReal.ofReal ((16*Real.pi*(2+max 0 (Bs 0)) + 8*CU*(256*Real.pi*((Real.log 2)⁻¹+2)+16*Real.pi) + C₀) *
              logScale N * ((3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ (C₂.erase e).filter (fun d => d ∉ C₁),
              restorePairRow (F:=F) s Zh M e d) + κ * ((2 + max 0 (Bs 0)) * scRho N *
              ((256*Real.pi/3)*(Real.logb 2 (scRho N/F.E.ε N)+2)))) := by
            rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg hJc0 hlogs0) hδ0)
              (mul_nonneg hκ0 hcK0), ENNReal.ofReal_mul hκ0]
        _ ≤ ENNReal.ofReal (mkrD2 Bs CU C₀ (Lχ:ℝ) (Lφ:ℝ) * logScale N * scRf N * S) :=
            ENNReal.ofReal_le_ofReal hreal
    · intro ω x
      refine mkr_work_integral s Zh M ξ C₁ C₂ ω e x P Bs T pad Cf cf h a b ha hb
        (fun z => Gδ z + κ * mkrCube F N Bs z)
        (fun z => add_nonneg (hG0 z) (mul_nonneg hκ0 (mkr_cube_nonneg F N Bs z))) ?_
      intro t ht
      dsimp only
      have hu := mkr_glue_unit M ξ (Function.update ω e x)
      have hA1 : |inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t)| ≤
          (probeTimeSet (F:=F) s Zh (M e).1 (M e).2).indicator
            (fun _ => (4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) *
              mkrCube F N Bs (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1) t :=
        mkr_abs_bound s Zh _ P Bs T pad Cf cf h hP (M e).1 (M e).2 hexp hsmall hs hspace hrho he heρ hb₀
          (mkr_freeze_unit M C₁ e _ hu) hc t (Icc_subset_Icc ha hb ht)
      have hgate := mkr_pair_gate s Zh M hM ξ C₁ C₂ hC ω e x P Bs T pad Cf cf h hP hexp hsmall hs hspace
        hrho he heρ hb₀ hc t (Icc_subset_Icc ha hb ht) Gδ hG0 hGd hR hτ
      dsimp only at hgate
      have heq := restore_receiver_fixed Zh M hM C₁ C₂ hC e (glue M ξ (Function.update ω e x))
      have hcoefEq : F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 =
          F.coef s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 :=
        restore_coef_eq F s _ _ (M e).1 (M e).2 heq.1 heq.2
      have hsub : inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t) -
          inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t) =
          inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1 -
            fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t) := by
        rw [← congrFun hcoefEq t, inner_sub_left]
      have hfd : |inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t) -
          inner ℝ (fineK F.E F.Kt N (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)
          (F.coef s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t)| ≤
          (probeTimeSet (F:=F) s Zh (M e).1 (M e).2).indicator
            (fun _ => (4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖) *
              (Gδ (F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1 +
                Gδ (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1)) t := by
        rw [hsub]; exact hgate
      refine (mkr_abs_combo_uncapped _ _ _ _ κ (mkr_mult_mem s _ hP (M e).1 (M e).2).1
        (mkr_mult_mem s _ hP (M e).1 (M e).2).2 (hmuK ω x)).trans ?_
      have hB0 : 0 ≤ 4*Cf*min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ :=
        mul_nonneg (mul_nonneg (by norm_num) hCf.le) (le_min zero_le_one (norm_nonneg _))
      have hw0 := mkr_cube_nonneg F N Bs (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1
      by_cases hH : t ∈ probeTimeSet (F:=F) s Zh (M e).1 (M e).2
      · simp only [Set.indicator_of_mem hH] at hfd hA1 ⊢
        nlinarith [mul_le_mul_of_nonneg_left hA1 hκ0, mul_nonneg (mul_nonneg hB0 hκ0) hw0]
      · simp only [Set.indicator_of_notMem hH] at hfd hA1 ⊢
        nlinarith [mul_le_mul_of_nonneg_left hA1 hκ0]

end ChaosF.S7
