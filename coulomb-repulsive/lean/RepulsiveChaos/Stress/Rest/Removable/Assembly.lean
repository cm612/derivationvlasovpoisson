module
public import RepulsiveChaos.Stress.Rest.Growing.Assembly
public import RepulsiveChaos.Stress.Rest.Removable.JumpCount
public import RepulsiveChaos.Stress.Rest.Removable.Absorb
public import RepulsiveChaos.Stress.Rest.Removable.RemovedBudget

/-! # Removable work: assembly of `removable_work_bound` (blueprint R7, with R3 as hypothesis).

The budget bundle is the budget part of the G12 proof (`growing_work_bound_of`), without the impulse terms: the
pressure, excursion and `budgetE` terms are bounded by `Ks * workScale`. Then R3 (hypothesis), R4
(`removal_jump_count`) and R5 (`removed_value_budget`) are combined by absorption: with
`c = C3 C4 C5 λ k ≤ 1/2` for `N` large, `T ≤ A + c (k + E)`, and `c (k + E) = O(λ k²)` since `E ≤ Cext k`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- The budget part of the G12 proof: the pressure, excursion and `budgetE` terms are `≤ Ks · workScale`. -/
theorem removable_budget_bundle (D Delta sigma B delta' Cinput : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2) (hC : 0 < Cinput) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      p.lam * (p.k:ℝ)^2 ≤ workScale p delta' ∧
      p.lam * (p.k:ℝ)^2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal ≤
        Ks * workScale p delta' := by
  obtain ⟨C₀, hC₀, Nc, hcont⟩ :=
    stress_continuation D Delta sigma B delta' Cinput hDelta hD hsigma hsigma' hB hd' hd'' hC
  obtain ⟨Ca, hCa, Na, haction⟩ := stress_action_bound D Delta sigma B hDelta hD hsigma hsigma' hB
  obtain ⟨Cb, hCb, Nb, hbud⟩ := stress_three_budgets D Delta sigma B hDelta hD hsigma hsigma' hB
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
  refine ⟨Ks, hKs0, max 2 (max Nc (max Na Nb)), ?_⟩
  intro n p a hfix hN ha hprefix
  have hN2 : 2 ≤ p.N := (le_max_left _ _).trans hN
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNa : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNb : Nb ≤ p.N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hpσ : p.sigma = sigma := hfix.2.2.1
  have hpB : p.extBound = B := hfix.2.2.2
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨hZT, hJT⟩ := hcont p a hfix hNc ha hprefix p.T ⟨hT, le_rfl⟩
  have hJ0 : 0 ≤ stressJReal p a p.T := by
    unfold stressJReal
    exact ENNReal.toReal_nonneg
  obtain ⟨hbB, hbW, hbT⟩ := hbud p a hfix hNb ha p.T ⟨hT, le_rfl⟩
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
  have hlk' : p.lam * (p.k:ℝ)^2 ≤ workScale p delta' := by
    rw [hWSQ]; exact hlkSQ
  exact ⟨hlk', hXW⟩

/-- (R7) The frozen `removable_work_bound`, with the bound R3 (the budget form for the test and the majorant)
taken as the hypothesis `hR3`. R4 and R5 are the proven `removal_jump_count` and `removed_value_budget`. -/
theorem removable_work_bound_of (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext)
    (hR3 : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → (p.k : ℝ) ≤ p.T → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| + |signedGrowingWork p a m (removableMajorant p b)| ≤
        C * (1 + Cbump) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) +
        C * ∑ α, removalJump p a m b α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k : ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext * p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C * workScale p delta' := by
  obtain ⟨C3, hC3, hR3'⟩ := hR3
  obtain ⟨C4, hC4, hR4⟩ := removal_jump_count
  obtain ⟨C5, hC5, hR5⟩ := removed_value_budget
  obtain ⟨Ks, hKs0, N₁, hbund⟩ := removable_budget_bundle D Delta sigma B delta' Cinput hDelta hD hsigma hsigma'
    hB hd' hd'' hC
  set K : ℝ := C3 * C4 * C5 with hKdef
  have hKpos : 0 < K := by rw [hKdef]; exact mul_pos (mul_pos hC3 hC4) hC5
  have hΔ : 0 < Delta := hDelta
  have hε : (0:ℝ) < 1 / (2 * K) := by positivity
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → (N:ℝ) ^ (-Delta) < 1 / (2 * K) := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-Delta) < 1 / (2 * K) :=
      (tendsto_rpow_neg_atTop hΔ).eventually (gt_mem_nhds hε)
    have hevN : ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ) ^ (-Delta) < 1 / (2 * K) :=
      tendsto_natCast_atTop_atTop.eventually hev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hevN
    exact ⟨N₂, fun N hN => hN₂ N hN⟩
  have hK0 : 0 ≤ Ks := hKs0
  refine ⟨C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1, ?_, max N₁ N₂, ?_⟩
  · have h1 : 0 ≤ C3 * (1 + Cbump) * Ks := mul_nonneg (mul_nonneg hC3.le (by linarith)) hK0
    have h2 : 0 ≤ C3 * C4 := (mul_nonneg hC3.le hC4.le)
    have h3 : 0 ≤ C3 * C4 * C5 * (1 + Cext) := mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (by linarith)
    linarith
  intro n p a hfix hN ha hkT hprefix m hm hE b hb
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hlk, hBud⟩ := hbund p a hfix hN1 ha hprefix
  have hpσ : p.sigma = sigma := hfix.2.2.1
  have hpB : p.extBound = B := hfix.2.2.2
  have hpΔ : p.delta = Delta := hfix.2.1
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hkL : (p.k:ℝ) * p.lam ≤ (p.N:ℝ) ^ (-Delta) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkl⟩ := ha.valid
    rw [← hpΔ]
    exact hkl
  have hsmall : K * ((p.k:ℝ) * p.lam) ≤ 1 / 2 := by
    have hlt : (p.N:ℝ) ^ (-Delta) < 1 / (2 * K) := hN₂ p.N hN2
    have h1 : (p.k:ℝ) * p.lam ≤ 1 / (2 * K) := hkL.trans hlt.le
    calc K * ((p.k:ℝ) * p.lam) ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = 1 / 2 := by field_simp
  set c : ℝ := C3 * C4 * C5 * ((p.k:ℝ) * p.lam) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (mul_nonneg hk0 hlam)
  have hc12 : c ≤ 1 / 2 := by
    have : c = K * ((p.k:ℝ) * p.lam) := by rw [hcdef, hKdef]
    rw [this]; exact hsmall
  have hbm : b.m ≤ p.k := hb.1
  have hbr : ∀ α, b.removal α ∈ Icc 0 p.T := hb.2.1
  have h3 := hR3' p a hpσ hpB ha hkT m hm b hb
  have h4 := hR4 p a ha hkT m b hbm hbr
  have h5 := hR5 p a ha m hm b Cbump hb
  set T := |signedGrowingWork p a m (removableTest p b)| with hTdef
  set W := |signedGrowingWork p a m (removableMajorant p b)| with hWdef
  set J := ∑ α, removalJump p a m b α with hJdef
  set Z := ∑ α, removedValue p a m b α with hZdef
  set E := growingExterior p a m with hEdef
  set Bud := p.lam * (p.k:ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal with hBudDef
  have hT0 : 0 ≤ T := abs_nonneg _
  have hW0 : 0 ≤ W := abs_nonneg _
  have hlam0 : 0 ≤ (p.k:ℝ) * p.lam := mul_nonneg hk0 hlam
  have h4' : J ≤ C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z) := by
    have e : C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z) =
        C4 * ((p.lam * (p.k:ℝ)^2) + p.lam * (p.k:ℝ) * Z) := by ring
    rw [e]; exact h4
  have hJ' : C3 * J ≤ C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) :=
    mul_le_mul_of_nonneg_left h4' hC3.le
  have hZ' : (p.k:ℝ) * p.lam * Z ≤ (p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W)) :=
    mul_le_mul_of_nonneg_left h5 hlam0
  have hkey : T + W ≤ C3 * (1 + Cbump) * Bud + C3 * C4 * (p.lam * (p.k:ℝ)^2) +
      c * ((p.k:ℝ) + E) + c * W := by
    have e : C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) =
        C3 * C4 * (p.lam * (p.k:ℝ)^2) + C3 * C4 * ((p.k:ℝ) * p.lam * Z) := by ring
    have e2 : C3 * C4 * ((p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W))) = c * ((p.k:ℝ) + E) + c * W := by
      rw [hcdef]; ring
    have e3 : C3 * C4 * ((p.k:ℝ) * p.lam * Z) ≤ C3 * C4 * ((p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W))) :=
      mul_le_mul_of_nonneg_left (by linarith [hZ']) (mul_nonneg hC3.le hC4.le)
    have hB3 : C3 * J ≤ C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) := hJ'
    have hh : T + W ≤ C3 * (1 + Cbump) * Bud + C3 * J := h3
    linarith [hB3, e, e2, e3, hh]
  have hT_bound : T ≤ C3 * (1 + Cbump) * Bud + C3 * C4 * (p.lam * (p.k:ℝ)^2) + c * ((p.k:ℝ) + E) := by
    have hw : 0 ≤ (1 - c) * W := mul_nonneg (by linarith) hW0
    have hexp : (1 - c) * W = W - c * W := by ring
    linarith [hkey, hw, hexp]
  have hcE : c * ((p.k:ℝ) + E) ≤ C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) := by
    have hE' : (p.k:ℝ) + E ≤ (p.k:ℝ) + Cext * p.k := by linarith
    have : c * ((p.k:ℝ) + E) ≤ c * ((p.k:ℝ) + Cext * p.k) := mul_le_mul_of_nonneg_left hE' hc0
    have e5 : c * ((p.k:ℝ) + Cext * p.k) = C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) := by
      rw [hcdef]; ring
    linarith
  have hw0 : 0 ≤ workScale p delta' := le_trans (mul_nonneg hlam (sq_nonneg _)) hlk
  have hA1 : C3 * (1 + Cbump) * Bud ≤ C3 * (1 + Cbump) * (Ks * workScale p delta') :=
    mul_le_mul_of_nonneg_left hBud (mul_nonneg hC3.le (by linarith))
  have hA2 : C3 * C4 * (p.lam * (p.k:ℝ)^2) ≤ C3 * C4 * workScale p delta' :=
    mul_le_mul_of_nonneg_left hlk (mul_nonneg hC3.le hC4.le)
  have hA3 : C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) ≤ C3 * C4 * C5 * (1 + Cext) * workScale p delta' :=
    mul_le_mul_of_nonneg_left hlk (mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (by linarith))
  have e6 : C3 * (1 + Cbump) * (Ks * workScale p delta') = C3 * (1 + Cbump) * Ks * workScale p delta' := by ring
  have e7 : (C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1) * workScale p delta' =
      C3 * (1 + Cbump) * Ks * workScale p delta' + C3 * C4 * workScale p delta' +
        C3 * C4 * C5 * (1 + Cext) * workScale p delta' + workScale p delta' := by ring
  have hWS : |signedGrowingWork p a m (removableTest p b)| ≤
      (C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1) * workScale p delta' := by
    rw [e7]
    linarith [hT_bound, hcE, hA1, hA2, hA3, e6, hw0]
  exact hWS

end RepulsiveChaos
end
