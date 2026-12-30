module

public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S5.S5DerivOneStep
public import RieszChaos.ProofsB.S5.S5DerivAux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- One-step propagation of `ScaledPathDerivInput` for an integrated update
with a finite sum of force summands.  All regularity and majorant-comparison
inputs are explicit. -/
noncomputable def scaledPathDerivInput_sumUpdate
    {ι : Type*} (S : Finset ι)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {s : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (γ : ℝ → Phase → Phase) (B : ι → ℝ → Phase)
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ j)
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (w₂ : ι → Phase)
    (hMcompAll : ∀ k ∈ S, ∀ z : Phase,
      MajorantComparable row N lval (signBPrime row N) (signH row N) K_M
        Φ γ (fun r _ => B k r) s (z, w₂ k))
    (hMcontAll : ∀ k ∈ S, ∀ z : Phase,
      ContinuousOn (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) z)
        (unscalePhase (signBPrime row N) (signH row N) (w₂ k)))
        (Set.Icc (0 : ℝ) (signH row N)))
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeasAll : ∀ k ∈ S, ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N)
                γ (fun r _ => B k r) r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiffAll : ∀ k ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ContDiff ℝ (j : ℕ∞)
        (fun w : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ (fun r _ => B k r) r w))
    (hVmeasAll : ∀ k ∈ S, ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ (fun r _ => B k r) r w') w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hQcontAll : ∀ z : Phase, ∀ k ∈ S,
      ContinuousOn (fun r : ℝ => predictionQ α χ row N lval
        (position (γ r (unscalePhase (signBPrime row N) (signH row N) z) - B k r))
        (velocity (γ r (unscalePhase (signBPrime row N) (signH row N) z) - B k r)))
        (Set.Icc (0 : ℝ) (signH row N)))
    (R : ℕ → ℝ) (hR_nonneg : ∀ m, 0 ≤ R m)
    (hRow : ∀ m (hm1 : 1 ≤ m) (hmj : m ≤ j) (z : Phase),
      (∑ k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) (w₂ k))) ≤ R m) :
    ScaledPathDerivInput (signBPrime row N) (signH row N) lval
      (fun r z0 => sumUpdatePath S α χ row N lval γ B z0 r) j := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  have hhne : h ≠ 0 := hhpos.ne'
  have hbl_nonneg : 0 ≤ b / lval := div_nonneg hbpos.le (by
    rcases hlval with hv | hv <;> rw [hv]
    · exact (signB_pos' row hN).le
    · exact (signBPrime_pos' row hN).le)
  let Dnew : ℕ → ℝ := fun m => if m = 1 then 2 + K_M * R m else K_M * R m
  refine ⟨Dnew, ?_, ?_, ?_⟩
  · intro m
    dsimp [Dnew]
    split_ifs
    · have := hR_nonneg m
      positivity
    · exact mul_nonneg hKM (hR_nonneg m)
  · -- smoothness in the scaled initial phase
    intro r hr
    have hdecomp : scaledPath b h
        (fun r z0 => sumUpdatePath S α χ row N lval γ B z0 r) r =
        fun z : Phase => freeScaled h r z +
          ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) r
            (z, w₂ k) := by
      funext z
      exact scaledPath_sumUpdatePath S α χ row N lval γ B hbne hhne hr.1 z w₂
        (fun k hk => (hQcontAll z k hk).mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
    rw [hdecomp]
    have hfree_cd : ContDiff ℝ (j : ℕ∞) (freeScaled h r) :=
      (contDiff_freeScaled h r).of_le (by simp)
    have hsum_cd : ContDiff ℝ (j : ℕ∞) (fun z : Phase =>
        ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) r
          (z, w₂ k)) := by
      refine ContDiff.sum ?_
      intro k hk
      have hpair := contDiff_scaledSummandUpdate (T := T) (f := f) (Φ := Φ) (s := s) hj
        hα hχ hrow hd hN hlval hlh hQ h₁
        (scaledPathDerivInput_const (B k) b h lval j) hr hQsmooth (hQmeasAll k hk)
        (fun r' hr' => hVcontDiffAll k hk r' ⟨hr'.1, le_trans hr'.2 hr.2⟩)
        (fun i hi w => (hVmeasAll k hk i hi w).mono
          (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
      exact hpair.comp (contDiff_id.prodMk contDiff_const)
    exact hfree_cd.add hsum_cd
  · -- derivative bounds
    intro r hr m hm1 hmj z
    have hdecomp : scaledPath b h
        (fun r z0 => sumUpdatePath S α χ row N lval γ B z0 r) r =
        fun z : Phase => freeScaled h r z +
          ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) r
            (z, w₂ k) := by
      funext z'
      exact scaledPath_sumUpdatePath S α χ row N lval γ B hbne hhne hr.1 z' w₂
        (fun k hk => (hQcontAll z' k hk).mono
          (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
    rw [hdecomp]
    have hmle : (m : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hmj
    have hfree_cd : ContDiff ℝ (m : ℕ∞) (freeScaled h r) :=
      (contDiff_freeScaled h r).of_le (by simp)
    have hFk_cd : ∀ k ∈ S, ContDiff ℝ (m : ℕ∞)
        (fun z' : Phase => scaledSummandUpdate α χ row N lval b h γ
          (fun r _ => B k r) r (z', w₂ k)) := by
      intro k hk
      have hpair := contDiff_scaledSummandUpdate (T := T) (f := f) (Φ := Φ) (s := s) hj
        hα hχ hrow hd hN hlval hlh hQ h₁
        (scaledPathDerivInput_const (B k) b h lval j) hr hQsmooth (hQmeasAll k hk)
        (fun r' hr' => hVcontDiffAll k hk r' ⟨hr'.1, le_trans hr'.2 hr.2⟩)
        (fun i hi w => (hVmeasAll k hk i hi w).mono
          (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩))
      have hpair_m : ContDiff ℝ (m : ℕ∞)
          (fun w : Phase × Phase => scaledSummandUpdate α χ row N lval b h γ
            (fun r _ => B k r) r w) := hpair.of_le hmle
      exact hpair_m.comp (contDiff_id.prodMk contDiff_const)
    have hsum_cd : ContDiff ℝ (m : ℕ∞) (fun z' : Phase =>
        ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) r
          (z', w₂ k)) :=
      ContDiff.sum hFk_cd
    change ‖iteratedFDeriv ℝ m ((freeScaled h r) +
      fun z' : Phase => ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ
        (fun r _ => B k r) r (z', w₂ k)) z‖ ≤ _
    rw [iteratedFDeriv_add hfree_cd hsum_cd]
    rw [iteratedFDeriv_sum hFk_cd]
    -- free term
    have hfree_bound : ‖iteratedFDeriv ℝ m (freeScaled h r) z‖ ≤
        (if m = 1 then 2 else 0) :=
      norm_iteratedFDeriv_freeScaled hhpos hr.1 hr.2 m hm1 z
    -- each summand
    have hsummand_bound : ∀ k ∈ S,
        ‖iteratedFDeriv ℝ m
          (fun z' : Phase => scaledSummandUpdate α χ row N lval b h γ
            (fun r _ => B k r) r (z', w₂ k)) z‖ ≤
        K_M * predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (B k) b h lval m) *
          (b / lval) ^ (m - 1) *
          predictionHAt row N lval Φ s
            (unscalePhase b h z) (unscalePhase b h (w₂ k)) := by
      intro k hk
      have hQsmooth_m : ContDiff ℝ (m : ℕ∞)
          (fun q : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) :=
        hQsmooth.of_le hmle
      have hQmeas_m : ∀ i, i ≤ m → ∀ w : Phase × Phase,
          ContinuousOn (fun r' : ℝ =>
            iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
                  (scaledRelativePath (signBPrime row N) (signH row N)
                    γ (fun r _ => B k r) r' w')) w)
            (Set.Icc (0 : ℝ) (signH row N)) :=
        fun i hi w => hQmeasAll k hk i (le_trans hi hmj) w
      have hVcontDiff_m : ∀ r' ∈ Set.Icc (0 : ℝ) r,
          ContDiff ℝ (m : ℕ∞)
            (fun w : Phase × Phase =>
              scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
                γ (fun r _ => B k r) r' w) := by
        intro r' hr'
        have hr'h : r' ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hr'.1, le_trans hr'.2 hr.2⟩
        exact (hVcontDiffAll k hk r' hr'h).of_le hmle
      have hVmeas_m : ∀ i, i ≤ m → ∀ w : Phase × Phase,
          ContinuousOn (fun r' : ℝ =>
            iteratedFDeriv ℝ i
              (fun w' : Phase × Phase =>
                scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
                  γ (fun r _ => B k r) r' w') w)
            (Set.Icc (0 : ℝ) r) := by
        intro i hi w
        refine (hVmeasAll k hk i (le_trans hi hmj) w).mono ?_
        intro q hq
        exact ⟨hq.1, le_trans hq.2 hr.2⟩
      exact prediction_eq_links_step_fst (T := T) (f := f) (Φ := Φ) (s := s)
        hm1 hα hχ hrow hd hN hlval hlh (forceDerivRestrict hQ hmj)
        (pathDerivRestrict h₁ hmj)
        (scaledPathDerivInput_const (B k) b h lval m) hKM hr z (w₂ k)
        (hMcompAll k hk z) (hMcontAll k hk z) hQsmooth_m hQmeas_m hVcontDiff_m hVmeas_m
    have hsum_bound :
        ‖∑ k ∈ S, iteratedFDeriv ℝ m
          (fun z' : Phase => scaledSummandUpdate α χ row N lval b h γ
            (fun r _ => B k r) r (z', w₂ k)) z‖ ≤
        K_M * (b / lval) ^ (m - 1) * R m := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ S,
          ‖iteratedFDeriv ℝ m
            (fun z' : Phase => scaledSummandUpdate α χ row N lval b h γ
              (fun r _ => B k r) r (z', w₂ k)) z‖ ≤
          K_M * predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
            (scaledPathDerivInput_const (B k) b h lval m) *
            (b / lval) ^ (m - 1) *
            predictionHAt row N lval Φ s
              (unscalePhase b h z) (unscalePhase b h (w₂ k)) :=
        hsummand_bound
      refine (Finset.sum_le_sum hterm).trans ?_
      have hfactor_nn : 0 ≤ K_M * (b / lval) ^ (m - 1) :=
        mul_nonneg hKM (pow_nonneg hbl_nonneg _)
      have hrow := hRow m hm1 hmj z
      calc (∑ k ∈ S,
            K_M * predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
              (scaledPathDerivInput_const (B k) b h lval m) *
              (b / lval) ^ (m - 1) *
              predictionHAt row N lval Φ s
                (unscalePhase b h z) (unscalePhase b h (w₂ k)))
          = (K_M * (b / lval) ^ (m - 1)) *
              (∑ k ∈ S,
                predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
                  (scaledPathDerivInput_const (B k) b h lval m) *
                predictionHAt row N lval Φ s
                  (unscalePhase b h z) (unscalePhase b h (w₂ k))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              ring
        _ ≤ (K_M * (b / lval) ^ (m - 1)) * R m := by
              gcongr
        _ = K_M * (b / lval) ^ (m - 1) * R m := rfl
    -- combine
    refine (norm_add_le _ _).trans ?_
    have hsum_bound' :
        ‖∑ k ∈ S, iteratedFDeriv ℝ m
          (fun z' : Phase => scaledSummandUpdate α χ row N lval b h γ
            (fun r _ => B k r) r (z', w₂ k)) z‖ ≤
        K_M * (b / lval) ^ (m - 1) * R m := hsum_bound
    simp only [Finset.sum_apply]
    refine (add_le_add hfree_bound hsum_bound').trans ?_
    dsimp [Dnew, b] at *
    by_cases hm_eq : m = 1
    · subst m
      simp only [ite_true, Nat.sub_self, pow_zero, mul_one, one_mul]
      apply le_of_eq
      ring
    · have hfree0 : (if m = 1 then (2 : ℝ) else 0) = 0 := by simp [hm_eq]
      rw [hfree0, zero_add]
      simp only [hm_eq, ite_false]
      apply le_of_eq
      ring

end RieszChaos
