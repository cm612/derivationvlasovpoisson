module

public import VPFPChaos.Tracking.H2.Close.AsmFiber
public import VPFPChaos.Tracking.H2.Close.AsmDefs
public import VPFPChaos.Tracking.H2.Close.AsmBound

/-!
# H2 closing, Asm2 (part): time derivative of the weighted test

The time derivative of the weighted test `trkH2_weightedTest` on `(0,t)` is `trkH2a_dPsi`, by the
backward equation. `trkH2a_dPsi` is jointly continuous on the closed slab.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H2

/-- The backward equation in the form `∂_s u = -L u`. -/
lemma trkH2a_pde_eq {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) t) (z : Phase) :
    fderiv ℝ (fun r : ℝ => u r z) s 1 = -(trkH2a_Lu ν E u s z) := by
  have h := hB.pde s hs z
  unfold trkH2a_Lu
  linarith

/-- The weighted test is differentiable in time on `(0,t)` with derivative `trkH2a_dPsi`. -/
lemma trkH2a_weightedTest_hasDerivAt {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun) (mfun : ℝ → ℝ) (α : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) t) (z : Fin n → Phase) :
    HasDerivAt (fun r => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
      (trkH2a_dPsi hk ψ ν E u mfun t α s z) s := by
  have hext : HasDerivAt (fun r : ℝ => trkH2_extPhi (n := n) k u mfun t r z)
      (∑ j : Fin n, if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u s (z j)) else 0) s := by
    unfold trkH2_extPhi
    apply HasDerivAt.fun_sum
    intro j _
    by_cases h : k ≤ (j : ℕ)
    · simp only [if_pos h]
      have h1 := (trkH2_hasDerivAt_u hB hs (z j)).sub_const (mfun t)
      rw [trkH2a_pde_eq hB hs (z j)] at h1
      exact h1
    · simp only [if_neg h]
      exact hasDerivAt_const _ _
  have h2 := (((hext.const_mul α).exp).const_mul (trkH2_psiPre hk ψ z))
  unfold trkH2_weightedTest
  convert h2 using 1
  unfold trkH2a_dPsi trkH2_weightedTest
  ring

/-- The weighted test is jointly continuous on the closed slab. -/
lemma trkH2a_weightedTest_continuousOn {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : Continuous ψ) {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun) (mfun : ℝ → ℝ) (α : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin n → Phase) =>
        trkH2_weightedTest (n := n) hk ψ u mfun t α p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) := by
  have hpsi : Continuous fun p : ℝ × (Fin n → Phase) => trkH2_psiPre hk ψ p.2 :=
    hψ.comp (continuous_pi fun i => (continuous_apply (Fin.castLE hk i)).comp continuous_snd)
  have hu : ∀ j : Fin n, ContinuousOn (fun p : ℝ × (Fin n → Phase) => u p.1 (p.2 j))
      (Icc (0 : ℝ) t ×ˢ univ) := by
    intro j
    have h1 : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) :=
      hB.contDiffOn.continuousOn
    have h2 : Continuous fun p : ℝ × (Fin n → Phase) => ((p.1, p.2 j) : ℝ × Phase) :=
      continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)
    exact h1.comp h2.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hext : ContinuousOn (fun p : ℝ × (Fin n → Phase) =>
      trkH2_extPhi (n := n) k u mfun t p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) := by
    unfold trkH2_extPhi
    refine continuousOn_finsetSum _ fun j _ => ?_
    by_cases h : k ≤ (j : ℕ)
    · simp only [if_pos h]
      exact (hu j).sub continuousOn_const
    · simp only [if_neg h]
      exact continuousOn_const
  unfold trkH2_weightedTest
  exact hpsi.continuousOn.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hext))

/-- The PDE generator `trkH2a_Lu` is jointly continuous on `[0,t] × Phase`. -/
lemma trkH2a_Lu_continuousOn {ν t : ℝ} {E : ℝ → Pos → Pos} (hE : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : ℝ × Pos => E p.1 p.2)) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun) (ht : 0 < t) :
    ContinuousOn (fun p : ℝ × Phase => trkH2a_Lu ν E u p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) := by
  have hU : ContDiffOn ℝ 2 (fun q : ℝ × Phase => u q.1 q.2) (trkH2s_Sl t) := hB.contDiffOn
  have hmap : ContinuousOn (fun p : ℝ × Phase => (p.1, p.2.1, p.2.2) : ℝ × Pos × Pos → _ )
      (Icc (0 : ℝ) t ×ˢ univ) := by
    exact (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).continuousOn
  have hmapS : ∀ p ∈ Icc (0 : ℝ) t ×ˢ (univ : Set Phase),
      ((p.1, p.2.1, p.2.2) : ℝ × Pos × Pos) ∈ Icc (0 : ℝ) t ×ˢ (univ : Set (Pos × Pos)) := by
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  have hgx := (trkH2f_gradX_continuousOn ht hU).comp hmap hmapS
  have hgv := (trkH2f_gradV_continuousOn ht hU).comp hmap hmapS
  have hlap := (trkH2f_lapV_continuousOn ht hU (stdOrthonormalBasis ℝ Pos)).comp hmap hmapS
  have hEc : ContinuousOn (fun p : ℝ × Phase => E p.1 p.2.1) (Icc (0 : ℝ) t ×ˢ univ) :=
    (hE.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
  have hv : ContinuousOn (fun p : ℝ × Phase => p.2.2) (Icc (0 : ℝ) t ×ˢ univ) :=
    (continuous_snd.comp continuous_snd).continuousOn
  unfold trkH2a_Lu
  refine ((hv.inner hgx).add (hEc.inner hgv)).add (continuousOn_const.mul hlap)

/-- Asm2: the weighted test is differentiable in time on `(0,t)` with derivative `trkH2a_dPsi`,
which is jointly continuous on the closed slab and bounded uniformly for bounded velocities.
Assumes `0 < t` (for `t = 0` the slab degenerates). -/
theorem trkH2a_time {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t)
    (mfun : ℝ → ℝ) (α C₀ M : ℝ) (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀) :
    (∀ z : Fin n → Phase, ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun r => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
          (trkH2a_dPsi hk ψ ν E u mfun t α s z) s) ∧
    ContinuousOn (fun p : ℝ × (Fin n → Phase) => trkH2a_dPsi hk ψ ν E u mfun t α p.1 p.2)
      (Icc (0 : ℝ) t ×ˢ univ) ∧
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Fin n → Phase, (∀ i, ‖(z i).2‖ ≤ M) →
      |trkH2a_dPsi hk ψ ν E u mfun t α s z| ≤ L := by
  refine ⟨fun z s hs => trkH2a_weightedTest_hasDerivAt hk hB mfun α hs z, ?_, ?_⟩
  · have hwt := trkH2a_weightedTest_continuousOn hk hψ.continuous hB mfun α
    have hLuc := trkH2a_Lu_continuousOn hE hB ht
    have hS : ContinuousOn (fun p : ℝ × (Fin n → Phase) =>
        ∑ j : Fin n, if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u p.1 (p.2 j)) else 0)
        (Icc (0 : ℝ) t ×ˢ univ) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      by_cases h : k ≤ (j : ℕ)
      · simp only [if_pos h]
        have hmj : ContinuousOn (fun p : ℝ × (Fin n → Phase) => ((p.1, p.2 j) : ℝ × Phase))
            (Icc (0 : ℝ) t ×ˢ univ) :=
          (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousOn
        exact (hLuc.comp hmj (fun p hp => ⟨hp.1, mem_univ _⟩)).neg
      · simp only [if_neg h]
        exact continuousOn_const
    unfold trkH2a_dPsi
    exact hwt.mul (continuousOn_const.mul hS)
  · obtain ⟨K, hK⟩ := hB.phase_reg
    obtain ⟨Mu, hMu⟩ := hB.u_bounded
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht.le⟩
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) ((hK 0 h0).2 1 le_rfl (by norm_num) 0)
    have hC0 : 0 ≤ C₀ := le_trans (norm_nonneg _) (hEb 0 h0 0)
    have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
    have hLuB : ∀ s ∈ Icc (0 : ℝ) t, ∀ p : Phase, ‖p.2‖ ≤ |M| →
        |trkH2a_Lu ν E u s p| ≤ |M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
          + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
          + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
              * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2)) := by
      intro s hs p hp
      have hsF : ContDiff ℝ 2 (u s) := ((hK s hs).1).of_le (by norm_num)
      have hK1 : ∀ q, ‖iteratedFDeriv ℝ 1 (u s) q‖ ≤ K :=
        fun q => (hK s hs).2 1 le_rfl (by norm_num) q
      have hK2 : ∀ q, ‖iteratedFDeriv ℝ 2 (u s) q‖ ≤ K :=
        fun q => (hK s hs).2 2 (by norm_num) (by norm_num) q
      have h := trkH2b_Lu_abs (ν := ν) (stdOrthonormalBasis ℝ Pos) hsF hK1 hK2 (E s p.1) (hEb s hs p.1) p hp
      unfold trkH2a_Lu
      exact h
    have hLu0 : 0 ≤ |M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
          + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
          + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
              * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2)) :=
      add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hK0 (norm_nonneg _)))
        (mul_nonneg hC0 (mul_nonneg hK0 (norm_nonneg _))))
        (mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg hK0 (pow_nonneg (norm_nonneg _) _))))
    refine ⟨Cψ * Real.exp (|α| * ((n : ℝ) * (Mu + |mfun t|)))
      * (|α| * ((n : ℝ) * (|M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
          + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
          + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
              * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2))))), ?_⟩
    intro s hs z hz
    have hwt := trkH2b_wt_abs hk hCψ hCψ0 u mfun t α s (fun q => hMu s hs q) z
    have hS : |∑ j : Fin n, if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u s (z j)) else 0|
        ≤ (n : ℝ) * (|M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
          + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
          + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
              * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2))) := by
      calc |∑ j : Fin n, if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u s (z j)) else 0|
          ≤ ∑ j : Fin n, |if k ≤ (j : ℕ) then -(trkH2a_Lu ν E u s (z j)) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, (|M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
              + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
              + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
                  * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases h : k ≤ (j : ℕ)
            · simp only [if_pos h, abs_neg]
              exact hLuB s hs (z j) ((hz j).trans (le_abs_self M))
            · simp only [if_neg h, abs_zero]
              exact hLu0
        _ = (n : ℝ) * (|M| * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
              + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
              + |ν| * ((Fintype.card (Fin (Module.finrank ℝ Pos)) : ℝ)
                  * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold trkH2a_dPsi
    simp only [abs_mul]
    exact mul_le_mul hwt (mul_le_mul_of_nonneg_left hS (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg hCψ0 (Real.exp_pos _).le)

end VPFPChaos.Tracking.H2.Close
