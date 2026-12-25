module
public import RepulsiveChaos.Stress.Rest.Growing.BudgetForm
public import RepulsiveChaos.Stress.Rest.Growing.ImpulseAssembly
public import RepulsiveChaos.Stress.Pressure
public import RepulsiveChaos.Stress.Correction
public import RepulsiveChaos.Stress.Rest.Budgets

/-! # Growing work: assembly of `growing_work_bound` (blueprint G12, with G9 as hypothesis).

The impulse bound comes from `full_impulse_bound` (with `K = 2 C₀`, `C₀` from `stress_continuation`), and the work bound
from `growing_work_budget_form_of` (G11) together with the pressure budgets (`stress_three_budgets`), the excursion bound
(`prefixInput` at `s = T`, valid since `budgetZ < 2k`) and `budgetE ≤ B k` (`budgetE_le`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- (G12) The frozen `growing_work_bound`, with the conclusion of G9 as the hypothesis `hG9`. -/
theorem growing_work_bound_of (D Delta sigma B delta' Cinput Cscore : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hscore : 0 ≤ Cscore)
    (hG9 : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ),
      StressScore p Cs g →
      |(corrC0 p) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j| ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      growingImpulse p a m ≤ C*Real.sqrt p.lam*(p.k:ℝ)^2 ∧
      ∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        |signedGrowingWork p a m g| ≤ C*workScale p delta' := by
  obtain ⟨C₀, hC₀, Nc, hcont⟩ :=
    stress_continuation D Delta sigma B delta' Cinput hDelta hD hsigma hsigma' hB hd' hd'' hC
  obtain ⟨Ca, hCa, Na, haction⟩ := stress_action_bound D Delta sigma B hDelta hD hsigma hsigma' hB
  obtain ⟨Cb, hCb, Nb, hbud⟩ := stress_three_budgets D Delta sigma B hDelta hD hsigma hsigma' hB
  obtain ⟨Ci, hCi, Ni, himp⟩ :=
    full_impulse_bound D Delta sigma B (2*C₀) hDelta hD hsigma hsigma' hB (by linarith)
  obtain ⟨C11, hC11, hG11⟩ := growing_work_budget_form_of sigma B hsigma hsigma' hB hG9
  obtain ⟨Ks, hKs⟩ : ∃ Ks : ℝ, Ks = 1 + Cb * (2*C₀)^(3/2:ℝ) + 8 * Cb * C₀^2 + B +
      Cinput * ((2*C₀)^(3/2:ℝ) + 4*C₀^2) := ⟨_, rfl⟩
  have hKe : 0 ≤ (2*C₀)^(3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have hKs0 : 0 ≤ Ks := by
    rw [hKs]
    have h1 : 0 ≤ Cb * (2*C₀)^(3/2:ℝ) := mul_nonneg hCb.le hKe
    have h2 : 0 ≤ 8 * Cb * C₀^2 := mul_nonneg (mul_nonneg (by norm_num) hCb.le) (sq_nonneg _)
    have h3 : 0 ≤ Cinput * ((2*C₀)^(3/2:ℝ) + 4*C₀^2) :=
      mul_nonneg hC.le (add_nonneg hKe (by positivity))
    linarith
  refine ⟨Ci + C11 * (1 + Cscore) * Ks, ?_, max 2 (max Nc (max Na (max Nb Ni))), ?_⟩
  · have := mul_nonneg (mul_nonneg hC11.le (by linarith : (0:ℝ) ≤ 1 + Cscore)) hKs0
    linarith
  intro n p a hfix hN ha hprefix m hm
  have hN2 : 2 ≤ p.N := (le_max_left _ _).trans hN
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNa : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNb : Nb ≤ p.N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNi : Ni ≤ p.N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hpσ : p.sigma = sigma := hfix.2.2.1
  have hpB : p.extBound = B := hfix.2.2.2
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨hZT, hJT⟩ := hcont p a hfix hNc ha hprefix p.T ⟨hT, le_rfl⟩
  have hJ0 : 0 ≤ stressJReal p a p.T := by
    unfold stressJReal
    exact ENNReal.toReal_nonneg
  have hfin : stressJ p a p.T < ⊤ := (haction p a hfix hNa ha p.T ⟨hT, le_rfl⟩).2.1
  obtain ⟨hbB, hbW, hbT⟩ := hbud p a hfix hNb ha p.T ⟨hT, le_rfl⟩
  have hIm := himp p a hfix hNi ha hfin hJT
  have hexc : (excursionBudget p a p.T).toReal ≤ Cinput * (p.N:ℝ)^delta' *
      (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2) :=
    hprefix p.T ⟨hT, le_rfl⟩ hZT.le
  have hBE := StressRest.budgetE_le p a ha (s := p.T) ⟨hT, le_rfl⟩
  rw [hpB] at hBE
  have hW : workScale p delta' = (logScale p.N + (p.N:ℝ)^delta') *
      (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2) := rfl
  have hL1 : 1 ≤ logScale p.N := by
    unfold logScale
    have hN4 : (4:ℝ) ≤ 2 * (p.N:ℝ) := by
      have : (2:ℝ) ≤ (p.N:ℝ) := by exact_mod_cast hN2
      linarith
    have hlog4 : Real.log 4 ≤ Real.log (2 * (p.N:ℝ)) := Real.log_le_log (by norm_num) hN4
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have h2 : 1 - (2:ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    linarith
  have hNd : 0 ≤ (p.N:ℝ)^delta' := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hL0 : 0 ≤ logScale p.N := by linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = logScale p.N + (p.N:ℝ)^delta' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2 := ⟨_, rfl⟩
  have hWSQ : workScale p delta' = S * Q := by rw [hW, hS, hQ]
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  have hLS : logScale p.N ≤ S := by rw [hS]; linarith
  have hNdS : (p.N:ℝ)^delta' ≤ S := by rw [hS]; linarith
  have hsq0 : 0 ≤ Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk0 _)
  have hlk0 : 0 ≤ p.lam * (p.k:ℝ)^2 := mul_nonneg hlam (sq_nonneg _)
  have hQ0 : 0 ≤ Q := by rw [hQ]; linarith
  have hRQ : p.lam * (p.k:ℝ)^2 ≤ Q := by rw [hQ]; linarith
  have hsqQ : Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) ≤ Q := by rw [hQ]; linarith
  have hSQ0 : 0 ≤ S * Q := mul_nonneg (by linarith) hQ0
  have hQSQ : Q ≤ S * Q := le_mul_of_one_le_left hQ0 hS1
  have hsqSQ : Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) ≤ S * Q := hsqQ.trans hQSQ
  have hlkSQ : p.lam * (p.k:ℝ)^2 ≤ S * Q := hRQ.trans hQSQ
  have hJk : (stressJReal p a p.T)^(3/2:ℝ) ≤ (2*C₀)^(3/2:ℝ) * (p.k:ℝ)^(3/2:ℝ) := by
    have h1 : (stressJReal p a p.T)^(3/2:ℝ) ≤ (2*C₀*(p.k:ℝ))^(3/2:ℝ) :=
      Real.rpow_le_rpow hJ0 hJT (by norm_num)
    rw [Real.mul_rpow (show (0:ℝ) ≤ 2*C₀ by linarith) hk0] at h1
    exact h1
  have hJ2 : (stressJReal p a p.T)^2 ≤ 4 * C₀^2 * (p.k:ℝ)^2 := by
    have h1 : (stressJReal p a p.T)^2 ≤ (2*C₀*(p.k:ℝ))^2 := pow_le_pow_left₀ hJ0 hJT 2
    calc (stressJReal p a p.T)^2 ≤ (2*C₀*(p.k:ℝ))^2 := h1
      _ = 4 * C₀^2 * (p.k:ℝ)^2 := by ring
  have hbT' : budgetT p a p.T ≤ Cb * (2*C₀)^(3/2:ℝ) * (S * Q) := by
    calc budgetT p a p.T ≤ Cb * Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) := hbT
      _ ≤ Cb * Real.sqrt p.lam * ((2*C₀)^(3/2:ℝ) * (p.k:ℝ)^(3/2:ℝ)) :=
          mul_le_mul_of_nonneg_left hJk (mul_nonneg hCb.le (Real.sqrt_nonneg _))
      _ = Cb * (2*C₀)^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) := by ring
      _ ≤ Cb * (2*C₀)^(3/2:ℝ) * (S * Q) :=
          mul_le_mul_of_nonneg_left hsqSQ (mul_nonneg hCb.le hKe)
  have h4C : (0:ℝ) ≤ 4 * Cb * C₀^2 := mul_nonneg (mul_nonneg (by norm_num) hCb.le) (sq_nonneg _)
  have hLlk : logScale p.N * (p.lam * (p.k:ℝ)^2) ≤ S * Q :=
    calc logScale p.N * (p.lam * (p.k:ℝ)^2) ≤ S * (p.lam * (p.k:ℝ)^2) :=
          mul_le_mul_of_nonneg_right hLS hlk0
      _ ≤ S * Q := mul_le_mul_of_nonneg_left hRQ (by linarith)
  have hbW' : budgetW p a p.T ≤ 4 * Cb * C₀^2 * (S * Q) := by
    calc budgetW p a p.T ≤ Cb * logScale p.N * p.lam * (stressJReal p a p.T)^2 := hbW
      _ ≤ Cb * logScale p.N * p.lam * (4 * C₀^2 * (p.k:ℝ)^2) :=
          mul_le_mul_of_nonneg_left hJ2 (mul_nonneg (mul_nonneg hCb.le hL0) hlam)
      _ = 4 * Cb * C₀^2 * (logScale p.N * (p.lam * (p.k:ℝ)^2)) := by ring
      _ ≤ 4 * Cb * C₀^2 * (S * Q) :=
          mul_le_mul_of_nonneg_left hLlk h4C
  have hlB' : p.lam * budgetB p a p.T ≤ 4 * Cb * C₀^2 * (S * Q) := by
    calc p.lam * budgetB p a p.T ≤ p.lam * (Cb * logScale p.N * (stressJReal p a p.T)^2) :=
          mul_le_mul_of_nonneg_left hbB hlam
      _ ≤ p.lam * (Cb * logScale p.N * (4 * C₀^2 * (p.k:ℝ)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hCb.le hL0)) hlam
      _ = 4 * Cb * C₀^2 * (logScale p.N * (p.lam * (p.k:ℝ)^2)) := by ring
      _ ≤ 4 * Cb * C₀^2 * (S * Q) :=
          mul_le_mul_of_nonneg_left hLlk h4C
  have hkbE : p.lam * ((p.k:ℝ) * budgetE a p.T) ≤ B * (S * Q) := by
    calc p.lam * ((p.k:ℝ) * budgetE a p.T) ≤ p.lam * ((p.k:ℝ) * (B * (p.k:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBE hk0) hlam
      _ = B * (p.lam * (p.k:ℝ)^2) := by ring
      _ ≤ B * (S * Q) := mul_le_mul_of_nonneg_left hlkSQ hB
  have hexc' : (excursionBudget p a p.T).toReal ≤ Cinput * ((2*C₀)^(3/2:ℝ) + 4*C₀^2) * (S * Q) := by
    have hZ : Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2 ≤
        ((2*C₀)^(3/2:ℝ) + 4*C₀^2) * Q := by
      have h1 : Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) ≤
          (2*C₀)^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) := by
        calc Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ)
            ≤ Real.sqrt p.lam * ((2*C₀)^(3/2:ℝ) * (p.k:ℝ)^(3/2:ℝ)) :=
              mul_le_mul_of_nonneg_left hJk (Real.sqrt_nonneg _)
          _ = (2*C₀)^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) := by ring
      have h2 : p.lam * (stressJReal p a p.T)^2 ≤ 4 * C₀^2 * (p.lam * (p.k:ℝ)^2) := by
        calc p.lam * (stressJReal p a p.T)^2 ≤ p.lam * (4 * C₀^2 * (p.k:ℝ)^2) :=
              mul_le_mul_of_nonneg_left hJ2 hlam
          _ = 4 * C₀^2 * (p.lam * (p.k:ℝ)^2) := by ring
      have h3 : (2*C₀)^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) ≤ (2*C₀)^(3/2:ℝ) * Q :=
        mul_le_mul_of_nonneg_left hsqQ hKe
      have h4 : 4 * C₀^2 * (p.lam * (p.k:ℝ)^2) ≤ 4 * C₀^2 * Q :=
        mul_le_mul_of_nonneg_left hRQ (by positivity)
      have e : ((2*C₀)^(3/2:ℝ) + 4*C₀^2) * Q = (2*C₀)^(3/2:ℝ) * Q + 4 * C₀^2 * Q := by ring
      linarith
    have hZnn : 0 ≤ Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2 :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hJ0 _)) (mul_nonneg hlam (sq_nonneg _))
    have hNZ : (p.N:ℝ)^delta' * (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2)
        ≤ S * (((2*C₀)^(3/2:ℝ) + 4*C₀^2) * Q) := by
      calc (p.N:ℝ)^delta' * (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2)
          ≤ S * (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2) :=
            mul_le_mul_of_nonneg_right hNdS hZnn
        _ ≤ S * (((2*C₀)^(3/2:ℝ) + 4*C₀^2) * Q) := mul_le_mul_of_nonneg_left hZ (by linarith)
    calc (excursionBudget p a p.T).toReal ≤ Cinput * (p.N:ℝ)^delta' *
          (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2) := hexc
      _ = Cinput * ((p.N:ℝ)^delta' *
          (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2)) := by ring
      _ ≤ Cinput * (S * (((2*C₀)^(3/2:ℝ) + 4*C₀^2) * Q)) := mul_le_mul_of_nonneg_left hNZ hC.le
      _ = Cinput * ((2*C₀)^(3/2:ℝ) + 4*C₀^2) * (S * Q) := by ring
  have hXW : p.lam * (p.k:ℝ)^2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal ≤
      Ks * workScale p delta' := by
    have e1 : p.lam * (budgetB p a p.T + p.k * budgetE a p.T) =
        p.lam * budgetB p a p.T + p.lam * ((p.k:ℝ) * budgetE a p.T) := by ring
    have hKexp : Ks * (S * Q) = (S * Q) + Cb * (2*C₀)^(3/2:ℝ) * (S * Q) + 8 * Cb * C₀^2 * (S * Q) +
        B * (S * Q) + Cinput * ((2*C₀)^(3/2:ℝ) + 4*C₀^2) * (S * Q) := by
      rw [hKs]; ring
    rw [hWSQ, e1, hKexp]
    linarith [hbT', hbW', hlB', hkbE, hexc', hlkSQ]
  refine ⟨?_, ?_⟩
  · have hsq : 0 ≤ Real.sqrt p.lam * (p.k:ℝ)^2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hCge : Ci ≤ Ci + C11 * (1 + Cscore) * Ks :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC11.le (by linarith)) hKs0)
    calc growingImpulse p a m ≤ ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
          dimForce p (relR a t i j) * ‖relV a t i j‖ := growingImpulse_le_full p a ha m hm
      _ ≤ Ci * Real.sqrt p.lam * (p.k:ℝ)^2 := hIm
      _ = Ci * (Real.sqrt p.lam * (p.k:ℝ)^2) := by ring
      _ ≤ (Ci + C11 * (1 + Cscore) * Ks) * (Real.sqrt p.lam * (p.k:ℝ)^2) :=
          mul_le_mul_of_nonneg_right hCge hsq
      _ = (Ci + C11 * (1 + Cscore) * Ks) * Real.sqrt p.lam * (p.k:ℝ)^2 := by ring
  · intro g hg
    have hG := hG11 p a hpσ hpB ha m hm g hg
    have hC11X : C11 * (1 + Cscore) * (p.lam * (p.k:ℝ)^2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) ≤
        C11 * (1 + Cscore) * (Ks * workScale p delta') :=
      mul_le_mul_of_nonneg_left hXW (mul_nonneg hC11.le (by linarith))
    have hWnn : 0 ≤ workScale p delta' := by rw [hWSQ]; exact hSQ0
    calc |signedGrowingWork p a m g|
        ≤ C11 * (1 + Cscore) * (p.lam * (p.k:ℝ)^2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) := hG
      _ ≤ C11 * (1 + Cscore) * (Ks * workScale p delta') := hC11X
      _ = (C11 * (1 + Cscore) * Ks) * workScale p delta' := by ring
      _ ≤ (Ci + C11 * (1 + Cscore) * Ks) * workScale p delta' :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCi.le) hWnn

end RepulsiveChaos

end
