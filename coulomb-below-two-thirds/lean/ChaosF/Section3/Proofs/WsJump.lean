module

public import ChaosF.Section3.Proofs.WsJumpW

/-! # Part F, `sel:signed`: passage from `AC` kernels to kernels with finitely many jumps (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ}

/-- If `T ≤ 0` the signed work vanishes (the domain `Icc 0 T` is null). -/
theorem ws_work_eq_zero_of_le [ProfileFamily] {p : StressParams} {a : StressPaths n} (hT : p.T ≤ 0)
    (m : ℝ → Finset (Fin n)) (M : Fin n → ℝ → ws_Op) : ws_work p a m M = 0 := by
  unfold ws_work
  apply MeasureTheory.setIntegral_measure_zero
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_eq_zero.mpr (by linarith)

/-- If `T ≤ 0` the cost of the free derivative vanishes. -/
theorem ws_Qint_eq_zero_of_le [ProfileFamily] {p : StressParams} {a : StressPaths n} (hT : p.T ≤ 0)
    (m : ℝ → Finset (Fin n)) (Q : Fin n → ℝ → ℝ) : ws_Qint p a m Q = 0 := by
  unfold ws_Qint
  apply MeasureTheory.setIntegral_measure_zero
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_eq_zero.mpr (by linarith)

/-- The budgets are nonnegative. -/
theorem ws_X_nonneg [ProfileFamily] {p : StressParams} {a : StressPaths n} (hd : StressData p a) : 0 ≤ ws_X p a := by
  have hT : 0 ≤ p.T := hd.valid.2.2.1
  have hlam : 0 ≤ p.lam := (hd.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a hd
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hT, le_rfl⟩
  have hV : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) hEn))
  have hL : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have hE : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  unfold ws_X
  linarith

/-- Passage from `AC` kernels to kernels with finitely many jumps. -/
theorem ws_jump [ProfileFamily] : ws_jumpStmt := by
  intro n p a hd m hm Cs C J M M' Q hC hPK hmJ hK
  by_cases hT : p.T ≤ 0
  · have hJ : J = ∅ := by
      ext τ
      simp only [Finset.notMem_empty, iff_false]
      intro h
      have h1 := hPK.jumps τ h
      rw [Set.mem_Ioo] at h1
      linarith [h1.1, h1.2]
    have hX := ws_X_nonneg hd
    rw [ws_work_eq_zero_of_le hT, abs_zero, ws_Qint_eq_zero_of_le hT, hJ]
    simp only [ws_Jsum, Finset.sum_empty, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg hC hPK.nonneg) hX
  · push_neg at hT
    have hJ : ∀ τ ∈ J, τ ∈ Ioo 0 p.T := hPK.jumps
    obtain ⟨K, K', hpc⟩ := ws_pieces hPK
    obtain ⟨δ0, hδ0, hsm⟩ := ws_small_exists (T := p.T) hJ
    obtain ⟨B, hB⟩ := ws_work_close hd hPK hpc m hm hT
    have hQ := ws_Qint_ramp hd hPK hpc m hm hmJ
    have hA := ws_avg_tendsto hd hPK hpc m
    have h1 : Tendsto (fun δ : ℝ => δ * B) (𝓝[>] (0 : ℝ)) (𝓝 (0 * B)) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ => C * (ws_Qint p a m Q + ws_avg p a m J K δ)) (𝓝[>] (0 : ℝ))
        (𝓝 (C * (ws_Qint p a m Q + ws_Jsum p a m M J))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add hA)
    have hg := h1.add (tendsto_const_nhds (x := C * Cs * ws_X p a) |>.add h2)
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |ws_work p a m M| ≤
        δ * B + (C * Cs * ws_X p a + C * (ws_Qint p a m Q + ws_avg p a m J K δ)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ0, hB, hQ] with δ hδ hBδ hQδ
      have hKδ := hK _ _ _ (ws_RS_ker hPK hpc hδ.1 hT (hsm δ hδ.1 hδ.2))
      have hCQ : C * ws_Qint p a m (ws_Rd p.T J K Q δ) ≤ C * (ws_Qint p a m Q + ws_avg p a m J K δ) :=
        mul_le_mul_of_nonneg_left hQδ hC
      have htri := abs_sub_abs_le_abs_sub (ws_work p a m M) (ws_work p a m (ws_RS p.T J K δ))
      linarith
    have hfin := ge_of_tendsto hg hev
    simp only [zero_mul, zero_add] at hfin
    linarith

end ChaosF.Proofs
