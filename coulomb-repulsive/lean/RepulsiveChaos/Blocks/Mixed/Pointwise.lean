module
public import RepulsiveChaos.Blocks.Mixed.Slices

/-! The pointwise inequality (MS21) from the radial part (MS18), the exterior part (MS19) and the
internal part (MS20). MS20 enters as the hypothesis `hint` until `Mixed/Slices.lean` provides `slice_internal_lower`. -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set Filter Topology
open Classical

/-- (MS21) from MS18, MS19 and the internal bound `hint` (the statement of MS20). -/
theorem slice_pointwise_of_internal (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ)
    (hint : ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ),
      MixedSetting b es t Cocc → ∀ u ∈ Icc 0 t,
      -(K * logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u +
          K * logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2) +
          K * logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u) ≤
        ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      4 * K * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/4) * gainSum b es u - K * logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N + extY b es u / bumpW b.δ N ^ 2 +
          impY b es u / bumpW b.δ N ^ 3 + scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2)) ≤
        mixedDerivSum χ b es u := by
  obtain ⟨K1, hK1, hR⟩ := slice_radial_lower χ hχ Cocc
  obtain ⟨K2, hK2, hE⟩ := slice_exterior_bound χ hχ Cocc
  obtain ⟨K3, hK3, hI⟩ := hint
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 1 + K1 + 2 * K1 * |Cocc| + K2 + K3 := ⟨_, rfl⟩
  have habs : 0 ≤ |Cocc| := abs_nonneg Cocc
  have hKcCocc : 2 * K1 * Cocc ≤ Kc := by
    have h1 : 2 * K1 * Cocc ≤ 2 * K1 * |Cocc| :=
      mul_le_mul_of_nonneg_left (le_abs_self Cocc) (by linarith)
    rw [hKc]; linarith
  have hKc1 : K1 ≤ Kc := by rw [hKc]; nlinarith
  have hKc2 : K2 ≤ Kc := by rw [hKc]; nlinarith
  have hKc3 : K3 ≤ Kc := by rw [hKc]; nlinarith
  refine ⟨Kc, by rw [hKc]; nlinarith, ?_⟩
  intro N b es t hS hd0K hd0 hlam u hu hr
  have hSc := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hε : 0 < coreRadius b.δ N := hSc.1
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hSc.2.1
  have hWpos : 0 < bumpW b.δ N := hSc.2.2.2.2.2.1
  have hLnn : 0 ≤ logScale N := le_of_lt (lt_trans zero_lt_one hSc.2.2.2.2.2.2.2)
  have hk0 : (0:ℝ) ≤ (blockBudget b : ℝ) := Nat.cast_nonneg _
  -- radial part (MS18) with K1
  have hK1d : 4 * K1 * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N := by
    rcases le_total 0 (b.C₀ * blockH N) with h | h
    · have h4 : 4 * K1 ≤ 4 * Kc := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hLnn) h
      linarith
    · have h4 : 0 ≤ 4 * K1 * logScale N := mul_nonneg (by linarith) hLnn
      nlinarith [mul_nonneg h4 (neg_nonneg.mpr h)]
  have hRad := hR b es t hS hK1d hd0 u hu hr
  -- exterior part (MS19) and internal part (MS20)
  have hExtL := (abs_le.mp (hE b es t hS u hu)).1
  have hIntL := hI b es t hS u hu
  have hExtNn : 0 ≤ extY b es u :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ i j
  have hImpNn : 0 ≤ impY b es u :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (physicalPairForce_nonneg _ _ _ i j) (norm_nonneg _)
  have hGn : 0 ≤ gainSum b es u :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      unfold pairGain
      split_ifs with h
      · exact div_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith [norm_nonneg (relX b es u i j)]) (by positivity))
      · exact le_rfl
  -- splitting of mixedDerivSum according to accelOf = accelInt + accelExt (MS14)
  have hsplit : mixedDerivSum χ b es u =
      (∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j)
            ((blockPath b u i).2 - contVel b es u j)) (velocityJ (bumpW b.δ N) (relVel b u i j))) +
      (∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))) +
      (∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i))) := by
    have hterm : ∀ i ∈ blockActive b es u, ∀ j ∈ mixedJ b,
        inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j)
            ((blockPath b u i).2 - contVel b es u j)) (velocityJ (bumpW b.δ N) (relVel b u i j)) +
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelOf b u i))
        = inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j)
            ((blockPath b u i).2 - contVel b es u j)) (velocityJ (bumpW b.δ N) (relVel b u i j)) +
          (inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i)) +
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i))) := by
      intro i hi j _
      rw [accel_split b es u hi, map_add, inner_add_right]
      ring
    unfold mixedDerivSum mixedDeriv mixedDerivWith
    refine (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj).trans ?_
    simp only [Finset.sum_add_distrib, add_assoc]
  rw [hsplit]
  -- coefficient bounds
  have hT : 0 ≤ logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N) :=
    mul_nonneg (pow_nonneg hLnn 4) (div_nonneg hk0 hgR.le)
  have hA : 2 * K1 * logScale N / groupRadius N * (blockBudget b : ℝ) * (Cocc * logScale N ^ 3) ≤
      Kc * (logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N)) := by
    have e : 2 * K1 * logScale N / groupRadius N * (blockBudget b : ℝ) * (Cocc * logScale N ^ 3) =
        (2 * K1 * Cocc) * (logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hKcCocc hT
  have hB : K2 * (logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u) ≤
      Kc * (logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u) :=
    mul_le_mul_of_nonneg_right hKc2
      (mul_nonneg (div_nonneg (pow_nonneg hLnn 4) (sq_nonneg _)) hExtNn)
  have hC : K3 * (logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u) ≤
      Kc * (logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u) :=
    mul_le_mul_of_nonneg_right hKc3
      (mul_nonneg (div_nonneg (pow_nonneg hLnn 4) (pow_nonneg hWpos.le 3)) hImpNn)
  have hD0 : 0 ≤ scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hgR.le (sq_nonneg _))
  have hE' : K3 * (logScale N ^ 4 * (scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 /
      (groupRadius N * bumpW b.δ N ^ 2))) ≤
      Kc * (logScale N ^ 4 * (scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 /
      (groupRadius N * bumpW b.δ N ^ 2))) :=
    mul_le_mul_of_nonneg_right hKc3 (mul_nonneg (pow_nonneg hLnn 4) hD0)
  -- rank-one term (MS20 (c)), using 4 K L k λ ≤ 1 and gainSum ≥ 0
  have hl : localLambda b.δ N = scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 := rfl
  rw [hl] at hlam
  have hc : 0 ≤ logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u :=
    mul_nonneg (mul_nonneg (mul_nonneg hLnn (div_nonneg (sq_nonneg _) (sq_nonneg _))) hk0) hGn
  have hD1 : K3 * logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u ≤
      Kc * logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u := by
    have := mul_le_mul_of_nonneg_right hKc3 hc
    linarith
  have hD2 : 4 * Kc * logScale N * (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * gainSum b es u
      ≤ 1 * gainSum b es u :=
    mul_le_mul_of_nonneg_right hlam hGn
  ring_nf at hRad hExtL hIntL hA hB hC hE' hD1 hD2 ⊢
  linarith [hRad, hExtL, hIntL, hA, hB, hC, hE', hD1, hD2]

/-- (MS21) The pointwise inequality, with (MS20) proved in `Slices.lean`. -/
theorem slice_pointwise (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      4 * K * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/4) * gainSum b es u - K * logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N + extY b es u / bumpW b.δ N ^ 2 +
          impY b es u / bumpW b.δ N ^ 3 + scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2)) ≤
        mixedDerivSum χ b es u := by
  exact slice_pointwise_of_internal χ hχ Cocc (slice_internal_lower χ hχ Cocc)

end RepulsiveChaos.MixedSplit
