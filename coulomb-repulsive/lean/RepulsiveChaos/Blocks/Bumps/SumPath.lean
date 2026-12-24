module
public import RepulsiveChaos.Blocks.Entries.Basic
public import RepulsiveChaos.Restart.Shell.Residual
public import RepulsiveChaos.Blocks.Bumps.SumBasic

/-! # Part BE, the paths (BS2) and the pair FTC (BS3). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- (BS2) The acceleration of a label is continuous in time on a good block, and the path has the ODE. -/
theorem path_facts (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hN : 1 ≤ N) (i : Fin N) :
    Continuous (fun u => force b.δ b.σ (blockPath b u) i) ∧
    ∀ u, HasDerivAt (fun r => (blockPath b r i).1) (blockPath b u i).2 u ∧
      HasDerivAt (fun r => (blockPath b r i).2) (force b.δ b.σ (blockPath b u) i) u := by
  obtain ⟨hcont, hdist, hderiv⟩ := blockPath_regular b hg
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hcore : 0 < coreRadius b.δ N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by linarith) _
  refine ⟨?_, fun u => ⟨?_, ?_⟩⟩
  · have hterm : ∀ j : Fin N, j ≠ i → Continuous (fun u => coreForce (coreRadius b.δ N) b.σ
        ((blockPath b u i).1 - (blockPath b u j).1)) := by
      intro j hj
      apply continuous_iff_continuousAt.2
      intro u
      have hdiff : Continuous (fun u => (blockPath b u i).1 - (blockPath b u j).1) :=
        (continuous_fst.comp ((continuous_apply i).comp hcont)).sub
          (continuous_fst.comp ((continuous_apply j).comp hcont))
      have h1 := iface_coreForce_contAt_ne (σ := b.σ) (x := (blockPath b u i).1 - (blockPath b u j).1) hcore
        (sub_ne_zero.2 (hdist u j i hj).symm)
      exact ContinuousAt.comp (f := fun u => (blockPath b u i).1 - (blockPath b u j).1) h1 hdiff.continuousAt
    have hsum : Continuous (fun u => ∑ j ∈ Finset.univ.erase i, coreForce (coreRadius b.δ N) b.σ
        ((blockPath b u i).1 - (blockPath b u j).1)) := by
      have hall : ∀ j ∈ Finset.univ.erase i, Continuous (fun u => coreForce (coreRadius b.δ N) b.σ
          ((blockPath b u i).1 - (blockPath b u j).1)) := fun j hj => hterm j (Finset.ne_of_mem_erase hj)
      fun_prop (disch := assumption)
    have e : (fun u => force b.δ b.σ (blockPath b u) i) =
        fun u => (N:ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, coreForce (coreRadius b.δ N) b.σ
          ((blockPath b u i).1 - (blockPath b u j).1) := rfl
    rw [e]
    exact (continuous_const (y := (N:ℝ)⁻¹)).smul hsum
  · have hc1 := hasDerivAt_pi.1 (hderiv u) i
    exact hc1.fst
  · have hc1 := hasDerivAt_pi.1 (hderiv u) i
    exact hc1.snd

/-- Value of the pair derivative: `⟨acc_i(u), ∇_v bumpAt j u (z_i(u))⟩`. -/
noncomputable def bumpDeriv (ψ : Pos → ℝ) (b : PhysicalBlock N) (j i : Fin N) (u : ℝ) : ℝ :=
  inner ℝ (force b.δ b.σ (blockPath b u) i)
    (gradient (fun w => bumpAt ψ b j u ((blockPath b u i).1, w)) (blockPath b u i).2)

/-- Gradient in the last variable of a `C¹` function of three variables is jointly continuous. -/
theorem grad_cont_three (H : ℝ × Pos × Pos → ℝ) (hH : ContDiff ℝ 1 H) :
    Continuous (fun q : ℝ × Pos × Pos => gradient (fun w : Pos => H (q.1, q.2.1, w)) q.2.2) := by
  have hHd : ∀ p, HasFDerivAt H (fderiv ℝ H p) p := fun p =>
    ((hH.differentiable (by norm_num)) p).hasFDerivAt
  set E₀ : Pos →L[ℝ] (ℝ × Pos × Pos) :=
    (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) with hE₀
  have key : ∀ q : ℝ × Pos × Pos, gradient (fun w : Pos => H (q.1, q.2.1, w)) q.2.2 =
      (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ H q).comp E₀) := by
    intro q
    unfold gradient
    congr 1
    have hφ : HasFDerivAt (fun w : Pos => (q.1, (q.2.1, w))) E₀ q.2.2 :=
      (hasFDerivAt_const q.1 q.2.2).prodMk ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2))
    have := (hHd (q.1, (q.2.1, q.2.2))).comp q.2.2 hφ
    exact this.fderiv
  have e : (fun q : ℝ × Pos × Pos => gradient (fun w : Pos => H (q.1, q.2.1, w)) q.2.2) =
      fun q => (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ H q).comp E₀) := funext key
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((hH.continuous_fderiv (by norm_num)).clm_comp continuous_const)

/-- Joint continuity of the pair derivative in the time. -/
theorem bumpDeriv_continuous (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (j i : Fin N) :
    Continuous (fun u => bumpDeriv ψ b j i u) := by
  have hsm := hψ.1
  have hcont := (blockPath_regular b hg).1
  set H : ℝ × Pos × Pos → ℝ := fun q => bumpAt ψ b j q.1 (q.2.1, q.2.2) with hHdef
  have hH : ContDiff ℝ 1 H := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × Pos × Pos =>
        ((blockH N * bumpW b.δ N)⁻¹) • (q.2.1 - q.1 • q.2.2 - (blockInitial b j).1)) := by fun_prop
    have h2 : ContDiff ℝ 1 (fun q : ℝ × Pos × Pos => ((bumpW b.δ N)⁻¹) • (q.2.2 - (blockInitial b j).2)) := by
      fun_prop
    exact ((hsm.of_le (by simp)).comp h1).mul ((hsm.of_le (by simp)).comp h2)
  have hG := grad_cont_three H hH
  have hx : Continuous (fun u => (blockPath b u i).1) := continuous_fst.comp ((continuous_apply i).comp hcont)
  have hv : Continuous (fun u => (blockPath b u i).2) := continuous_snd.comp ((continuous_apply i).comp hcont)
  have hpt : Continuous (fun u => (u, (blockPath b u i).1, (blockPath b u i).2)) :=
    continuous_id.prodMk (hx.prodMk hv)
  have h3 := hG.comp hpt
  have h4 : Continuous (fun u => force b.δ b.σ (blockPath b u) i) := (path_facts b hg hσ hσ' hN i).1
  exact h4.inner h3

/-- (BS3) Pair FTC: for `0 ≤ a ≤ c`, `bumpAt ψ b j c (z_i c) - bumpAt ψ b j a (z_i a) = ∫_{[a,c]} bumpDeriv ψ b j i u du`. -/
theorem bumpAt_pair_ftc (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (j i : Fin N) (a c : ℝ) (hac : a ≤ c) :
    bumpAt ψ b j c (blockPath b c i) - bumpAt ψ b j a (blockPath b a i) =
      ∫ u in Icc a c, bumpDeriv ψ b j i u := by
  have hcont := bumpDeriv_continuous ψ hψ b hg hσ hσ' hN j i
  have hP := path_facts b hg hσ hσ' hN i
  have hD : ∀ x ∈ uIcc a c, HasDerivAt (fun r => bumpAt ψ b j r (blockPath b r i)) (bumpDeriv ψ b j i x) x := by
    intro x _
    exact bumpAt_hasDerivAt ψ hψ b j (fun r => (blockPath b r i).1) (fun r => (blockPath b r i).2)
      (fun r => force b.δ b.σ (blockPath b r) i) x ((hP.2 x).1) ((hP.2 x).2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hcont.intervalIntegrable a c)
  rw [intervalIntegral.integral_of_le hac, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hFTC
  exact hFTC.symm

end RepulsiveChaos.BlockTestSplit
