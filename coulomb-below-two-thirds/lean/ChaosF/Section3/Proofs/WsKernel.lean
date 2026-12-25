module

public import ChaosF.Section3.Proofs.WsK3

/-! # Part F, `sel:signed`: the growing force work of an abstract kernel (prefix `ws_`) -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace ChaosF.Proofs

open ChaosF RepulsiveChaos StressChord StressRest MeasureTheory Set Filter Topology

/-- The signed force work of an absolutely continuous kernel with free derivative `Q`. -/
theorem ws_kernel [ProfileFamily] : ws_kernelStmt := by
  intro sigma B hsigma hsigma' hB
  obtain ⟨C1, hC1, hrad⟩ := ws_radial sigma B
  obtain ⟨C2, hC2, htr⟩ := ws_transition_budget sigma B hsigma hsigma' hB
  have hM := corrM_pos
  refine ⟨C1 + C2 + 1 + corrM, by linarith, ?_⟩
  intro n p a hps hpB ha m hm Cs M M' Q hK
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs := hK.nonneg
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have h1 := hrad p a hps hpB ha m hm Cs M M' Q hK
  have h2 := htr p a hps hpB ha m hm Cs M M' Q hK
  set X1 := ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
    (fun t => dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t with hX1
  set X3 := ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i l).indicator
    (fun t => deriv stressTheta (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t) t with hX3
  set x : Fin n → Fin n → ℝ → ℝ := fun i l t =>
    dimForce p (relR a t i l) * stressPsi (relV a t i l) * inner ℝ (relN a t i l) (M l t (relV a t i l)) with hx
  set y : Fin n → Fin n → ℝ → ℝ := fun i l t =>
    dimForce p (relR a t i l) * inner ℝ (relN a t i l) (relV a t i l) * ws_K a M i l t with hy
  set R : Fin n → Fin n → ℝ → ℝ := fun i l t =>
    dimForce p (relR a t i l) * stressPsi (relV a t i l) * ‖perpV a t i l‖ with hR
  have hcont : ∀ i l : Fin n, i ≠ l → ContinuousOn (x i l) (Icc 0 p.T) := by
    intro i l hil
    have hX : ContinuousOn (fun t => relX a t i l) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x l)
    have hr : ContinuousOn (fun t => relR a t i l) (Icc 0 p.T) := hX.norm
    have hn : ContinuousOn (fun t => relN a t i l) (Icc 0 p.T) :=
      (hr.inv₀ (fun t ht => (ha.distinct t ht i l hil).ne')).smul hX
    have hv : ContinuousOn (fun t => relV a t i l) (Icc 0 p.T) := (ha.continuous_v i).sub (ha.continuous_v l)
    have hψ : ContinuousOn (fun t => stressPsi (relV a t i l)) (Icc 0 p.T) := by
      have h := (ws_psi_ac ha i l).continuousOn
      rwa [uIcc_of_le hT] at h
    exact (((StressRest.budget_pair_cont p a ha i l hil).1).mul hψ).mul (hn.inner ((ws_M_contOn ha hK l).clm_apply hv))
  have hxi : ∀ i l : Fin n, i < l → IntegrableOn (x i l) (Icc 0 p.T) :=
    fun i l hil => (hcont i l hil.ne).integrableOn_compact isCompact_Icc
  have hwork : ws_work p a m M = ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T,
      (growingPairSet m p.T i l).indicator (x i l) t := memSum_integral_eq hm x hxi
  have hpt : ∀ i l : Fin n, i ≠ l → ∀ t ∈ Icc 0 p.T, |x i l t - y i l t| ≤ Cs * R i l t := by
    intro i l hil t ht
    have hu : ‖relN a t i l‖ = 1 := ws_relN_unit ha hil ht
    have hv : relV a t i l = inner ℝ (relV a t i l) (relN a t i l) • relN a t i l + perpV a t i l := by
      unfold perpV
      abel
    have e : x i l t - y i l t = dimForce p (relR a t i l) * stressPsi (relV a t i l) *
        inner ℝ (relN a t i l) (M l t (perpV a t i l)) := by
      have e1 : inner ℝ (relN a t i l) (M l t (relV a t i l)) =
          inner ℝ (relN a t i l) (relV a t i l) * inner ℝ (relN a t i l) (M l t (relN a t i l)) +
            inner ℝ (relN a t i l) (M l t (perpV a t i l)) := by
        conv_lhs => rw [hv]
        rw [map_add, map_smul, inner_add_right, inner_smul_right, real_inner_comm (relN a t i l) (relV a t i l)]
      simp only [hx, hy, ws_K]
      rw [e1]
      ring
    have hF := dimForce_nonneg hlam (norm_nonneg (relX a t i l))
    have hψ := (stressPsi_facts.2.1 (relV a t i l)).1
    have hFψ : 0 ≤ dimForce p (relR a t i l) * stressPsi (relV a t i l) := mul_nonneg hF hψ
    have hq := ws_quad_le (M l t) (hK.bound l t ht) (relN a t i l) (perpV a t i l)
    rw [hu, mul_one] at hq
    rw [e, abs_mul, abs_of_nonneg hFψ]
    refine (mul_le_mul_of_nonneg_left hq hFψ).trans_eq ?_
    simp only [hR]
    ring
  have hdiff : |ws_work p a m M - X1| ≤ Cs * (budgetT p a p.T + budgetW p a p.T) := by
    have hyi : ∀ i l : Fin n, i ≠ l → IntegrableOn (y i l) (Icc 0 p.T) := fun i l hil =>
      (ws_force_contOn ha hK hil).integrableOn_compact isCompact_Icc
    have hRi : ∀ i : Fin n, ∀ l ∈ Finset.Ioi i, IntegrableOn (R i l) (Icc 0 p.T) :=
      fun i l hl => pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hl).ne
    have hb : ∑ i, ∑ l ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, Cs * R i l t ≤
        Cs * (budgetT p a p.T + budgetW p a p.T) := by
      have h := transverse_budget p a ha
      simp only [integral_const_mul, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) hCs
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hRi i))]
      exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (hRi i)).symm)
    refine le_trans ?_ hb
    rw [hwork, hX1]
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    have hil : i ≠ l := (Finset.mem_Ioi.1 hl).ne
    have hS := growingPairSet_measurable (p := p) hm i l
    have i1 := (hxi i l (Finset.mem_Ioi.1 hl)).indicator hS
    have i2 := (hyi i l hil).indicator hS
    rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hRi i l hl).const_mul Cs) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    by_cases h : t ∈ growingPairSet m p.T i l
    · rw [indicator_of_mem h, indicator_of_mem h]
      exact hpt i l hil t ht
    · rw [indicator_of_notMem h, indicator_of_notMem h, sub_zero, abs_zero]
      exact (abs_nonneg _).trans (hpt i l hil t ht)
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T hTmem
  set X0 := p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
    p.lam * (budgetB p a p.T + p.k * budgetE a p.T) with hX0
  have hV : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) hEn))
  have hL : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have hX00 : 0 ≤ X0 := by rw [hX0]; linarith
  have hE : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  have hXeq : ws_X p a = X0 + (excursionBudget p a p.T).toReal := by unfold ws_X; rw [hX0]
  have hXn : 0 ≤ ws_X p a := by rw [hXeq]; linarith
  have hX0X : X0 ≤ ws_X p a := by rw [hXeq]; linarith
  have hTW : budgetT p a p.T + budgetW p a p.T ≤ ws_X p a := le_trans (by rw [hX0]; linarith) hX0X
  have hQ0 := ws_Qint_nonneg ha hK m
  have htri : |ws_work p a m M| ≤ |ws_work p a m M - X1| + |X1 - corrC0 p * p.lam * X3| + |corrC0 p * p.lam * X3| := by
    have h := abs_add_three (ws_work p a m M - X1) (X1 - corrC0 p * p.lam * X3) (corrC0 p * p.lam * X3)
    have e : ws_work p a m M - X1 + (X1 - corrC0 p * p.lam * X3) + corrC0 p * p.lam * X3 = ws_work p a m M := by ring
    rwa [e] at h
  have k1 := hdiff.trans (mul_le_mul_of_nonneg_left hTW hCs)
  have k2 : |X1 - corrC0 p * p.lam * X3| ≤ C1 * Cs * ws_X p a + corrM * ws_Qint p a m Q :=
    h1.trans (add_le_add (mul_le_mul_of_nonneg_left hX0X (mul_nonneg hC1.le hCs)) le_rfl)
  have k3 := mul_nonneg (mul_nonneg corrM_pos.le hCs) hXn
  have k4 := mul_nonneg (show 0 ≤ C1 + 1 by linarith) hQ0
  nlinarith [htri, k1, k2, h2, k3, k4]

end ChaosF.Proofs
