module
public import RepulsiveChaos.Blocks.Comparison.Steps
public import RepulsiveChaos.Blocks.Comparison.Cross
public import RepulsiveChaos.Blocks.Exterior

/-! (LW2-8) Mixed pairs (plan `BlockTestSplit.lean`, Part LW): the step integrals of `mixedSlice` telescope to
`mixedImpulse b es len` (`lw_chain_facts`, primitive `∫_0^{x-t₀}`), with integrability from the bounded measurable integrand
(as in `mixedImpulse_continuousOn`).  Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- Telescoping of the step integrals of an integrable function over a chain of steps from `c` to `c + L`. -/
theorem lw_mixed_chain_sum (φ : ℝ → ℝ) (c L : ℝ) (β : List (ℝ × ℝ)) (hne : β ≠ [])
    (hch : β.IsChain (fun p q => p.2 = q.1)) (hord : ∀ p ∈ β, p.1 ≤ p.2)
    (hhead : (β.head?.getD (0,0)).1 = c) (hlast : (β.getLast?.getD (0,0)).2 = c + L)
    (hφ : IntervalIntegrable φ volume 0 L) :
    (β.map (fun p => ∫ u in (p.1 - c)..(p.2 - c), φ u)).sum = ∫ u in (0:ℝ)..L, φ u := by
  obtain ⟨hbd, htel⟩ := lw_chain_facts β hne hch hord
  let F : ℝ → ℝ := fun x => ∫ u in (0:ℝ)..(x - c), φ u
  have hL : ∀ x, c ≤ x → x ≤ c + L → IntervalIntegrable φ volume 0 (x - c) := by
    intro x h0 h1
    refine hφ.mono_set ?_
    have hLnn : 0 ≤ L := by linarith
    rw [uIcc_of_le (by linarith), uIcc_of_le hLnn]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hterm : ∀ p ∈ β, F p.2 - F p.1 = ∫ u in (p.1 - c)..(p.2 - c), φ u := by
    intro p hp
    obtain ⟨h1, h2⟩ := hbd p hp
    rw [hhead] at h1
    rw [hlast] at h2
    exact intervalIntegral.integral_interval_sub_left (hL p.2 (le_trans h1 (hord p hp)) h2)
      (hL p.1 h1 (le_trans (hord p hp) h2))
  have hmap : (β.map (fun p => ∫ u in (p.1 - c)..(p.2 - c), φ u)) = (β.map (fun p => F p.2 - F p.1)) :=
    List.map_congr_left (fun p hp => (hterm p hp).symm)
  rw [hmap, htel F, hhead, hlast]
  simp only [F]
  rw [add_sub_cancel_left, sub_self, intervalIntegral.integral_same, sub_zero]

/-- The integrand of `mixedImpulse` is measurable, nonnegative and bounded by `N · N · charge · core⁻²`. -/
theorem mixedSlice_measurable_bdd (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) :
    Measurable (mixedSlice b es) ∧ (∀ u, 0 ≤ mixedSlice b es u) ∧
      ∀ u, mixedSlice b es u ≤ (N:ℝ) * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))) := by
  have hε : 0 < coreRadius b.δ N := coreRadius_pos hN b.δ
  have hP0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) := by
    have : 0 ≤ charge N := by unfold charge; positivity
    exact mul_nonneg this (Real.rpow_nonneg hε.le _)
  have hHf_meas : ∀ i : Fin N, Measurable (fun u => ∑ j ∈ Finset.univ.filter (fun j =>
      j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) := by
    intro i
    exact measurable_filter_sum (fun u j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)
      (fun j => ((measurableSet_mem_blockActive b es j).compl).inter
        (measurableSet_le (measurable_pairDist b hN hσ hσ' i j) measurable_const))
      (fun j u => physicalPairForce b.δ b.σ (blockPath b u) i j)
      (fun j => physicalPairForce_measurable b hN hσ hσ' i j)
  have hHf_nonneg : ∀ i u, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j =>
      j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j := fun i u =>
    Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ _ _
  have hHf_le : ∀ i u, ∑ j ∈ Finset.univ.filter (fun j =>
      j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j ≤ (N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ)) :=
    fun i u => sum_le_N_mul _ (fun j => physicalPairForce b.δ b.σ (blockPath b u) i j)
      (charge N * (coreRadius b.δ N)^(-2:ℝ))
      (fun j => (physicalPairForce_le b.δ b.σ hε hσ hσ' (blockPath b u) i j).2) hP0
  have e : mixedSlice b es = fun u => ∑ i, if i ∈ blockActive b es u then
      (∑ j ∈ Finset.univ.filter (fun j =>
        j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j) else 0 := by
    funext u
    exact sum_mem_eq (blockActive b es u) (fun i => ∑ j ∈ Finset.univ.filter (fun j =>
        j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j)
  refine ⟨?_, fun u => Finset.sum_nonneg fun i _ => hHf_nonneg i u, fun u => ?_⟩
  · rw [e]
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite (measurableSet_mem_blockActive b es i)
      (hHf_meas i) measurable_const)
  · unfold mixedSlice
    exact sum_le_N_mul _ (fun i => ∑ j ∈ Finset.univ.filter (fun j =>
        j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j) _ (fun i => hHf_le i u)
      (mul_nonneg (Nat.cast_nonneg N) hP0)

/-- (LW2-8) Mixed pairs: `∑_{ab∈β} ∫_{step} mixedSlice ≤ mixedImpulse b es len` (the steps cover `[0,len]` with null overlaps, `mixedSlice ≥ 0`; use LW2-3 for the covering, integrability as in GB3-8).  [~30 lines] -/
theorem mixed_sum (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) :
    (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u)).sum ≤ mixedImpulse b es b.len := by
  obtain ⟨hsteps, -, -⟩ := steps_facts δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h
  obtain ⟨hbδ, hbσ, -, -, -, -, -⟩ := h.fields
  have hN : 1 ≤ N := by have := h.n2; omega
  have hσb : 0 < b.σ := by rw [hbσ]; exact hσ
  have hσb' : b.σ < 1 := by rw [hbσ]; exact hσ'
  have hlen0 : 0 ≤ b.len := h.time.2.2.1
  obtain ⟨hmeas, hnn, hbd⟩ := mixedSlice_measurable_bdd b es hN hσb hσb'
  have hI : IntervalIntegrable (mixedSlice b es) volume 0 b.len :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlen0).2
      (integrableOn_of_meas_bdd hmeas hnn hbd b.len)
  have hord : ∀ p ∈ β, p.1 ≤ p.2 := fun p hp => (hsteps p hp).1
  have hstep : (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), mixedSlice b es u)) =
      (β.map (fun p => ∫ u in (p.1 - b.t₀)..(p.2 - b.t₀), mixedSlice b es u)) := by
    apply List.map_congr_left
    intro p hp
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hord p hp])]
  have hchain := lw_mixed_chain_sum (mixedSlice b es) b.t₀ b.len β h.steps.1 h.steps.2.1 hord
    h.steps.2.2.1 h.steps.2.2.2.1 hI
  rw [hstep, hchain, mixedImpulse, intervalIntegral.integral_of_le hlen0, integral_Icc_eq_integral_Ioc]
  exact le_rfl

end RepulsiveChaos.BlockTestSplit
