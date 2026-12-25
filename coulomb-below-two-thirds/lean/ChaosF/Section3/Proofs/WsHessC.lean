module

public import ChaosF.Section3.Proofs.WsHessB
public import ChaosF.Section3.Proofs.CpPC

/-! # Part F, `sel:signed`: integrability of the bound and the kernel statement (FILE WsHessC)

`ws_Q` is piecewise continuous, hence integrable, and `ws_hess` assembles the kernel. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {N : ℕ}

section Integrable

theorem ws_Psi_norm (L : Phase [×2]→L[ℝ] ℝ) : ‖ws_Phi L‖ = ‖ws_Psi L‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_) (wh_psi_norm L)
  rw [← ws_riesz_norm (ws_Phi L y)]
  exact (ws_Psi L).le_opNorm y

variable {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ delta : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf : ℝ}

/-- The `Q` of the kernel is integrable on `[0, T]`. -/
theorem ws_Q_integrableOn [ProfileFamily] (hζ : Cutoff ζ) (hgN : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) {g : ℝ → Phase → ℝ} {J : Finset ℝ} (hT : Test tf g J) (j : Fin A.card) :
    IntegrableOn (fun τ => ws_Q P γ tf g (wk_emb A) j τ) (Icc 0 (tf * (P.U / P.ε))) := by
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hT0 : 0 ≤ tf * (P.U / P.ε) := mul_nonneg hd.horizon.1 (div_pos hU hε).le
  have hcp : cp_PC (tf * (P.U / P.ε)) (fun τ => ws_Q P γ tf g (wk_emb A) j τ) := by
    refine ⟨ws_J P tf J, fun a b ha hab hb hdis => ?_⟩
    have hyc : b * (P.ε / P.U) ≤ tf := wj_mul_le hU hε hb
    have hsub : ∀ τ ∈ Icc a b, τ * (P.ε / P.U) ∈ Icc 0 tf := fun τ hτ =>
      ⟨mul_nonneg (ha.trans hτ.1) hc.le, (mul_le_mul_of_nonneg_right hτ.2 hc.le).trans hyc⟩
    obtain ⟨hZ, -⟩ := wj_Zfacts hζ hd a b hsub j
    have hZc : ContinuousOn (fun σ : ℝ => γ (σ * (P.ε / P.U)) (wk_emb A j)) (Icc a b) := fun τ hτ =>
      (hZ τ hτ).continuousWithinAt
    obtain ⟨G, hG, hGid⟩ := hT.time 2 le_rfl _ _ (mul_nonneg ha hc.le) (mul_lt_mul_of_pos_right hab hc) hyc
      (wj_phys hU hε ha hb hdis)
    have hS : UniqueDiffOn ℝ (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase)) :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc (mul_lt_mul_of_pos_right hab hc)) uniqueDiffOn_univ
    have hcD : ContinuousOn (fun p : ℝ × Phase =>
        fderivWithin ℝ G (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase)) p)
        (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase)) :=
      hG.continuousOn_fderivWithin hS (by norm_num)
    have hmem : ∀ τ ∈ Icc a b, (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) ∈
        Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase) := fun τ hτ =>
      ⟨⟨mul_le_mul_of_nonneg_right hτ.1 hc.le, mul_le_mul_of_nonneg_right hτ.2 hc.le⟩, mem_univ _⟩
    have hpt : ContinuousOn (fun τ : ℝ => (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))) (Icc a b) :=
      ((by fun_prop : ContinuousOn (fun τ : ℝ => τ * (P.ε / P.U)) (Icc a b))).prodMk hZc
    have hcomp : ContinuousOn (fun τ : ℝ =>
        fderivWithin ℝ G (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase))
          (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))) (Icc a b) :=
      hcD.comp hpt (fun τ hτ => hmem τ hτ)
    have hdir : ContinuousOn (fun τ : ℝ => ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos))))
        (Icc a b) :=
      continuousOn_const.prodMk ((continuous_snd.comp_continuousOn hZc).prodMk continuousOn_const)
    refine ⟨fun τ => (P.ε / P.U) * ‖ws_Phi (fderivWithin ℝ G
        (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase))
        (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos))))‖,
      ?_, ?_⟩
    · simp only [ws_Psi_norm]
      exact continuousOn_const.mul (ws_Psi.continuous.comp_continuousOn (hcomp.clm_apply hdir)).norm
    · intro τ hτ
      have hτT : τ ∈ Ioo 0 (tf * (P.U / P.ε)) := ⟨lt_of_le_of_lt ha hτ.1, lt_of_lt_of_le hτ.2 hb⟩
      have hpm : τ * (P.ε / P.U) ∈ Ioo (a * (P.ε / P.U)) (b * (P.ε / P.U)) :=
        ⟨mul_lt_mul_of_pos_right hτ.1 hc, mul_lt_mul_of_pos_right hτ.2 hc⟩
      show ws_Q P γ tf g (wk_emb A) j τ = (P.ε / P.U) * ‖ws_Phi (fderivWithin ℝ G
        (Icc (a * (P.ε / P.U)) (b * (P.ε / P.U)) ×ˢ (univ : Set Phase))
        (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j)) ((1 : ℝ), ((γ (τ * (P.ε / P.U)) (wk_emb A j)).2, (0 : Pos))))‖
      rw [wh_fdW_eq (G := G) (a := a * (P.ε / P.U)) (b := b * (P.ε / P.U))
        (p := (τ * (P.ε / P.U), γ (τ * (P.ε / P.U)) (wk_emb A j))) hpm]
      unfold ws_Q
      rw [ws_cl_eq_of_mem hU hε hτT, ws_DHg_eq hT.smooth hpm hG hGid]
  have hint := cp_PC.intervalIntegrable_of hcp (le_refl 0) hT0 le_rfl
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).1 hint

end Integrable

/-- The kernel of a `Work.Test` along the trajectory is a piecewise `C¹` kernel. -/
theorem ws_hess [ProfileFamily] : ws_hessStmt := by
  intro N ζ P Δ C₀ delta D A entry γ tf hζ hgN hd hN g J Cg hT hCg
  have hU : 0 < P.U := hd.pos.1
  have hε : 0 < P.ε := hd.pos.2.1
  have hCg0 : 0 ≤ Cg := by
    have h := hCg 0 (left_mem_Icc.2 hd.horizon.1) 0 0 ⟨by simp; positivity, by simp; positivity⟩
    have := norm_nonneg (Hg g 0 0 0)
    have := mul_nonneg hU.le (norm_nonneg (iteratedFDeriv ℝ 3 (fun v => g 0 (0, v)) 0))
    linarith
  refine ⟨fun j τ => deriv (ws_M P γ tf g (wk_emb A) j) τ, ?_, ?_⟩
  · refine
      { nonneg := hCg0
        jumps := ?_
        piece := ?_
        symm := ?_
        bound := ?_
        deriv := ?_
        Qint := ?_
        Q0 := ?_ }
    · intro τ hτ
      exact ws_J_mem hU hε hτ
    · intro x y hx hxy hy hdis j
      exact ws_piece_C1 hζ hgN hd hT x y hx hxy hy hdis j
    · intro j τ _ _
      exact fun x y => ws_M_symm hT (wk_emb A) j τ x y
    · intro j τ hτ _
      exact ws_M_bound hd hN hT hCg j τ hτ
    · intro j τ hτ hJ
      obtain ⟨h1, h2⟩ := ws_piece_deriv hζ hgN hd hN hT hCg j τ hτ hJ
      exact ⟨h1, h2⟩
    · intro j
      exact ws_Q_integrableOn hζ hgN hd hT j
    · intro j τ
      unfold ws_Q
      positivity
  · intro t ht htf j
    exact ws_jump_bound hζ hd hT t ht htf j

end ChaosF.Proofs
