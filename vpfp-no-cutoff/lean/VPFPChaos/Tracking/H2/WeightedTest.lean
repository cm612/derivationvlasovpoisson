module

public import VPFPChaos.Tracking.H2.ExtPhi

/-!
# H2 generator algebra: `genK` on the weighted test

The pulled-back test `ψ(Z_{1:k})` and the exterior exponential `exp(α Φ)` have
orthogonal coordinate slices: each velocity slice has at most one nonconstant factor.
Hence the cross term in the product rule for `genK` vanishes and `genK` of the
weighted test is the sum of the two factor contributions.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The pull-back of a `C²` test is `C²`. -/
lemma trkH2_psiPre_contDiff {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (trkH2_psiPre hk ψ) := by
  have hsub : ContDiff ℝ 2 (trkH2_sub hk) := by
    rw [contDiff_pi]
    intro i
    exact contDiff_apply ℝ (fun _ : Fin n => Phase) (Fin.castLE hk i)
  exact hψ.comp hsub

/-- `exp (α Φ)` is `C²` when the time slice of `u` is. -/
lemma trkH2_extExp_contDiff (k n : ℕ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z)) (α : ℝ) :
    ContDiff ℝ 2 (fun w : Fin n → Phase => Real.exp (α * trkH2_extPhi k u mfun t s w)) := by
  have hΦ : ContDiff ℝ 2 (trkH2_extPhi (n := n) k u mfun t s) :=
    trkH2_extPhi_contDiff k n u mfun t s hu
  exact Real.contDiff_exp.comp (contDiff_const.mul hΦ)

/-- The weighted test is `C²`. -/
lemma trkH2_weightedTest_contDiff {n k : ℕ} (hk : k ≤ n)
    (ψ : (Fin k → Phase) → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (t α s : ℝ) (hu : ContDiff ℝ 2 (fun z : Phase => u s z)) :
    ContDiff ℝ 2 (trkH2_weightedTest (n := n) hk ψ u mfun t α s) :=
  (trkH2_psiPre_contDiff hk hψ).mul (trkH2_extExp_contDiff k n u mfun t s hu α)

/-- `genK` on the weighted test: the mixed slice term vanishes. -/
lemma trkH2_weightedTest_genK {n k : ℕ} (hk : k ≤ n) (ν : ℝ)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t s : ℝ)
    (hu : ContDiff ℝ 2 (fun z : Phase => u s z)) (α : ℝ)
    (z : Fin n → Phase) (β : Fin n → Pos) :
    genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z β =
      trkH2_psiPre hk ψ z *
          genK ν (fun w : Fin n → Phase =>
            Real.exp (α * trkH2_extPhi k u mfun t s w)) z β
        + Real.exp (α * trkH2_extPhi k u mfun t s z) *
            genK ν (trkH2_psiPre hk ψ) z β := by
  have hψpre : ContDiff ℝ 2 (trkH2_psiPre hk ψ) := trkH2_psiPre_contDiff hk hψ
  have hE : ContDiff ℝ 2 (fun w : Fin n → Phase =>
      Real.exp (α * trkH2_extPhi k u mfun t s w)) :=
    trkH2_extExp_contDiff k n u mfun t s hu α
  have hcross : (∑ i : Fin n, inner ℝ
      (gradient (fun v : Pos => trkH2_psiPre hk ψ (Function.update z i ((z i).1, v))) (z i).2)
      (gradient (fun v : Pos => Real.exp (α * trkH2_extPhi k u mfun t s
          (Function.update z i ((z i).1, v)))) (z i).2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · have hnot : ¬ k ≤ (i : ℕ) := by omega
      have hExtGrad : gradient (fun v : Pos =>
          trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
        rw [trkH2_extPhi_gradV k u mfun t s z i]
        simp [hnot]
      have hdiff : DifferentiableAt ℝ (fun v : Pos =>
          trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 :=
        ((trkX2_sliceV_contDiff (trkH2_extPhi_contDiff k n u mfun t s hu) z i).contDiffAt).differentiableAt
          (by norm_num)
      have hgradE : gradient (fun v : Pos => Real.exp (α * trkH2_extPhi k u mfun t s
            (Function.update z i ((z i).1, v)))) (z i).2 =
          (Real.exp (α * trkH2_extPhi k u mfun t s
            (Function.update z i ((z i).1, (z i).2))) * α) •
              gradient (fun v : Pos =>
                trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v))) (z i).2 := by
        have h := trkX2_gradient_exp_pos
          (h := fun v : Pos => trkH2_extPhi k u mfun t s (Function.update z i ((z i).1, v)))
          hdiff α
        simpa using h
      rw [hgradE, hExtGrad, smul_zero]; simp
    · have hkile : k ≤ (i : ℕ) := le_of_not_gt hi
      have hconst : (fun v : Pos => trkH2_psiPre hk ψ
            (Function.update z i ((z i).1, v))) =
          fun _ : Pos => trkH2_psiPre hk ψ z := by
        funext v
        unfold trkH2_psiPre trkH2_sub
        congr 1
        funext l
        have hne : Fin.castLE hk l ≠ i := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.val_castLE] at hv
          omega
        rw [Function.update_of_ne hne]
      have hgc : gradient (fun v : Pos => trkH2_psiPre hk ψ
          (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
        rw [hconst]
        unfold gradient
        simp
      rw [hgc]; simp
  have hmul := trkH2_genK_mul ν hψpre hE z β
  have hfun : trkH2_weightedTest (n := n) hk ψ u mfun t α s =
      fun y : Fin n → Phase => trkH2_psiPre hk ψ y *
        Real.exp (α * trkH2_extPhi k u mfun t s y) := by
    funext y
    rfl
  rw [hfun, hmul, hcross]
  ring

end VPFPChaos.Tracking.H2
