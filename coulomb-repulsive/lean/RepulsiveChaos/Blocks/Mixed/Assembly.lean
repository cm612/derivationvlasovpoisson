module
public import RepulsiveChaos.Blocks.Mixed.Exchange
public import RepulsiveChaos.Blocks.Mixed.Pointwise
public import RepulsiveChaos.Blocks.MixedScale

/-! Assembly of the mixed integral inequality (MS27) from the pointwise inequality (MS21, `slice_pointwise`,
a hypothesis of the `_of_slice` forms, proved in `Mixed/Pointwise.lean`), the exchange (MS23), the error integrands (MS24),
the endpoint bound (`mixed_endpoint_and_rows`) and the smallness conditions (MS25). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set Filter Topology
open Classical

/-- Entry times lie in `[0,t]` (MS15 with `u = t`). -/
lemma ms27_entry_mem {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t : ℝ}
    (hes : EntryTraceValid b es) (hlen0 : 0 ≤ b.len) (ht : t ∈ Icc 0 b.len) (i : Fin N) :
    entryTime b es t i ∈ Icc 0 t := by
  unfold entryTime
  split_ifs with hi
  · have hmem := mem_blockActive_iff_enterMoment b es hes hlen0 i
    exact ⟨hmem.1.1, ((hmem.2 t ht).1 hi).2⟩
  · exact ⟨le_rfl, ht.1⟩

/-- (MS27, conditional form: `slice_pointwise` (MS21) is a hypothesis until `Mixed/Slices.lean` exists;
the frozen `mixed_integral_inequality` is the wrapper once it does). -/
theorem mixed_integral_inequality_of_slice (δ σ Cstar C₀ Cocc Cext : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : σ ≤ 1) (hocc : 0 < Cocc)
    (hSP : ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ),
      MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      4 * K * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/4) * gainSum b es u - K * logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N +
          extY b es u / bumpW b.δ N ^ 2 + impY b es u / bumpW b.δ N ^ 3 +
          scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2)) ≤
        mixedDerivSum χ b es u) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ →
      b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b → RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      mixedImpulse b es t ≤ C*logScale N^K*
        ((scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N + (scatterS δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N +
          (scatterS δ N)^2*blockExterior b es t/(bumpW δ N)^2 + (scatterS δ N)^2*blockImpulse b es t/(bumpW δ N)^3 +
          (scatterS δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW δ N)^2)) := by
  obtain ⟨Ks, hKs1, hSP'⟩ := hSP
  obtain ⟨C₁, hC₁, N₁, hend⟩ := mixed_endpoint_and_rows δ σ Cstar C₀ Cocc χ hχ hδ hδ' hocc
  obtain ⟨N₂, hsmall⟩ := mixed_small_scales δ Cstar C₀ Ks hδ hδ'
  refine ⟨80 * C₁ + 40 * Ks, by linarith, 4, max N₁ N₂, fun N hN hN2 b hδb hσb hCst hC0b hgood hlen0 hlenH
    es hes t ht hcard hreg hpack => ?_⟩
  rw [← hδb]
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hS : MixedSetting b es t Cocc :=
    { two_le := hN2
      delta_pos := by rw [hδb]; exact hδ
      delta_le := by rw [hδb]; exact hδ'
      sigma_le := by rw [hσb]; exact hσ
      good := by rw [hδb, hσb]; exact hgood
      len_nonneg := hlen0
      len_le := hlenH
      valid := hes
      t_mem := ht
      card_le := hcard
      packing := hpack }
  have hSc := scalesOK b.δ hS.delta_pos hS.delta_le N hN2
  have hε : 0 < coreRadius b.δ N := hSc.1
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hSc.2.1
  have hW : 0 < bumpW b.δ N := hSc.2.2.2.2.2.1
  have hL1 : 1 < logScale N := hSc.2.2.2.2.2.2.2
  have hLpos : 0 ≤ logScale N := by linarith
  have ht0 : 0 ≤ t := ht.1
  have htl : t ≤ b.len := ht.2
  have htH : t ≤ blockH N := le_trans htl hlenH
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hs0 : 0 ≤ scatterS b.δ N := Real.sqrt_nonneg _
  have hk0 : (0:ℝ) ≤ (blockBudget b : ℝ) := Nat.cast_nonneg _
  -- endpoint bounds (stated with `δ`, rewritten to `b.δ`)
  obtain ⟨hTest, hRows⟩ := hend N hN1 hN2 b hδb hσb hCst hC0b hgood hlen0 hlenH es hes t ht hcard hpack
  rw [← hδb] at hTest hRows
  -- smallness conditions
  obtain ⟨hsm1, hsm2⟩ := hsmall N hN2' hN2
  rw [← hδb, ← hC0b] at hsm1
  rw [← hδb, ← hCst] at hsm2
  have hk_def : (blockBudget b : ℝ) = (⌈b.Cstar * likelihoodScale b.δ N⌉₊ : ℝ) := rfl
  have hC1 : 4 * Ks * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N := by linarith
  have hd0 : b.C₀ * blockH N ≤ bumpW b.δ N / 4 := by
    by_cases hX : 0 ≤ b.C₀ * blockH N
    · have hKL : 1 ≤ Ks * logScale N := by nlinarith
      have h4 : 1 ≤ 4 * Ks * logScale N := by nlinarith
      have := le_mul_of_one_le_left hX h4
      linarith
    · linarith
  have hk2 : 4 * Ks * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 := by
    rw [hk_def]; exact hsm2
  -- exchange and error integrands
  have hEx := mixedTest_exchange χ hχ hS
  have hDI := hEx.1
  have hErr := error_integrands hS
  have hExtI := hErr.1
  have hImpI := hErr.2.1
  have hMixI := hErr.2.2.1
  have hExtLe := hErr.2.2.2.1
  have hImpEq := hErr.2.2.2.2.1
  have hMixEq := hErr.2.2.2.2.2
  have hMixNonneg : ∀ u, 0 ≤ mixedY b es u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ i j
  have hImpNonneg : ∀ u, 0 ≤ impY b es u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (physicalPairForce_nonneg _ _ _ i j) (norm_nonneg _)
  have hExtNonneg : ∀ u, 0 ≤ extY b es u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ i j
  have hI0 : 0 ≤ blockImpulse b es t := by
    have : 0 ≤ ∫ u in Icc 0 t, impY b es u :=
      setIntegral_nonneg measurableSet_Icc (fun u _ => hImpNonneg u)
    rw [hImpEq] at this
    exact this
  have hE0 : 0 ≤ blockExterior b es t := by
    have : 0 ≤ ∫ u in Icc 0 t, extY b es u :=
      setIntegral_nonneg measurableSet_Icc (fun u _ => hExtNonneg u)
    exact le_trans this hExtLe
  -- the pointwise inequality a.e. on [0,t]
  have hpt : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), mixedY b es u ≤
      (40 * (scatterS b.δ N) ^ 2) * mixedDerivSum χ b es u +
        (40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) +
          40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * impY b es u) := by
    filter_upwards [regTime_ae b es htl, ae_restrict_mem measurableSet_Icc] with u hr hu
    have hslice := hSP' b es t hS hC1 hd0 hk2 u hu hr
    have hY := mixedY_le_gain hS hd0 hu hr
    have hg : gainSum b es u ≤ 4 * mixedDerivSum χ b es u + 4 * (Ks * (logScale N) ^ 4 *
        ((blockBudget b : ℝ) / (groupRadius N) + extY b es u / (bumpW b.δ N) ^ 2 + impY b es u / (bumpW b.δ N) ^ 3 + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2))) := by
      linarith
    calc mixedY b es u ≤ 10 * (scatterS b.δ N) ^ 2 * gainSum b es u := hY
      _ ≤ 10 * (scatterS b.δ N) ^ 2 * (4 * mixedDerivSum χ b es u + 4 * (Ks * (logScale N) ^ 4 *
          ((blockBudget b : ℝ) / (groupRadius N) + extY b es u / (bumpW b.δ N) ^ 2 + impY b es u / (bumpW b.δ N) ^ 3 + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)))) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (40 * (scatterS b.δ N) ^ 2) * mixedDerivSum χ b es u +
        (40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) +
          40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * impY b es u) := by
          ring
  have hconst : IntegrableOn (fun _ : ℝ => 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)))
      (Icc 0 t) := integrableOn_const (measure_Icc_lt_top (μ := volume)).ne enorm_ne_top
  have hEint : IntegrableOn (fun u => 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * impY b es u) (Icc 0 t) :=
    (hconst.add (hExtI.const_mul _)).add (hImpI.const_mul _)
  have hint := integrate_le_of_ae_le hMixNonneg hDI hEint hpt
  have hIntE : ∫ u in Icc 0 t, (40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * impY b es u) =
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) * t +
        40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * (∫ u in Icc 0 t, extY b es u) +
        40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * (∫ u in Icc 0 t, impY b es u) := by
    have hF1 : IntegrableOn (fun u => 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) +
        40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u) (Icc 0 t) := hconst.add (hExtI.const_mul _)
    have hF2 : IntegrableOn (fun u => 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * impY b es u) (Icc 0 t) :=
      hImpI.const_mul _
    have hF3 : IntegrableOn (fun u => 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * extY b es u) (Icc 0 t) :=
      hExtI.const_mul _
    rw [integral_add hF1 hF2, integral_add hconst hF3]
    simp only [integral_const_mul]
    rw [setIntegral_const, Real.volume_real_Icc_of_le ht0]
    simp only [smul_eq_mul, sub_zero]
    ring
  rw [hIntE, hMixEq, hImpEq] at hint
  -- the endpoint bounds for the exchanged integral
  have hTB : |mixedTest χ b es t| ≤ C₁ * logScale N ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / bumpW b.δ N :=
    hTest t ⟨ht0, le_rfl⟩
  have hrowabs : |mixedRows χ b es t| ≤ (scatterS b.δ N) ^ 2 * ∑ i ∈ blockActive b es t,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
        (let x := (blockPath b (entryTime b es t i) i).1 - continuedPosition b es (entryTime b es t i) j
         let v := (blockPath b (entryTime b es t i) i).2 - (blockInitial b j).2
         |χ (‖x‖ / groupRadius N) * inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)|) := by
    unfold mixedRows
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rfl
  have hRB := hRows (entryTime b es t) (ms27_entry_mem hes hlen0 ht)
  have hRB' : |mixedRows χ b es t| ≤ C₁ * logScale N ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / bumpW b.δ N :=
    le_trans hrowabs hRB
  have hsD : (scatterS b.δ N) ^ 2 * ∫ u in Icc 0 t, mixedDerivSum χ b es u ≤
      2 * (C₁ * logScale N ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / bumpW b.δ N) := by
    have hEq := hEx.2
    linarith [le_abs_self (mixedTest χ b es t), neg_le_abs (mixedRows χ b es t)]
  -- final arithmetic
  have hA0 : 0 ≤ 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) := by positivity
  have hA1 : 0 ≤ 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 := by positivity
  have hA2 : 0 ≤ 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 := by positivity
  have hstep1 : 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) * t ≤
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) * (blockH N) :=
    mul_le_mul_of_nonneg_left htH hA0
  have hstep2 : 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * (∫ u in Icc 0 t, extY b es u) ≤
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * (blockExterior b es t) :=
    mul_le_mul_of_nonneg_left (by simpa using hExtLe) hA1
  have hbound : mixedImpulse b es t ≤ 80 * (C₁ * (logScale N) ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / (bumpW b.δ N)) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) * (blockH N) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * (blockExterior b es t) + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * (blockImpulse b es t) := by
    have hB : 40 * (scatterS b.δ N) ^ 2 * (∫ u in Icc 0 t, mixedDerivSum χ b es u) ≤ 80 * (C₁ * (logScale N) ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / (bumpW b.δ N)) := by
      have := hsD
      have hBB : 80 * (C₁ * (logScale N) ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / (bumpW b.δ N)) = 40 * (2 * (C₁ * (logScale N) ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / (bumpW b.δ N))) := by ring
      rw [hBB]
      nlinarith
    linarith
  have hP : 0 ≤ (logScale N) ^ 4 := pow_nonneg hLpos 4
  have hX1 : 0 ≤ ((scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N) := div_nonneg (mul_nonneg (sq_nonneg _) hk0) hW.le
  have hX2 : 0 ≤ ((scatterS b.δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hk0) hH0) hgR.le
  have hX3 : 0 ≤ ((scatterS b.δ N)^2*blockExterior b es t/(bumpW b.δ N)^2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hE0) (sq_nonneg _)
  have hX4 : 0 ≤ ((scatterS b.δ N)^2*blockImpulse b es t/(bumpW b.δ N)^3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hI0) (pow_nonneg hW.le 3)
  have hX5 : 0 ≤ ((scatterS b.δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW b.δ N)^2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs0 4) (sq_nonneg _)) hH0)
      (mul_nonneg hgR.le (sq_nonneg _))
  have hD : 0 ≤ 40 * Ks * (logScale N) ^ 4 * ((scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N) + 80 * C₁ * (logScale N) ^ 4 * (((scatterS b.δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N) + ((scatterS b.δ N)^2*blockExterior b es t/(bumpW b.δ N)^2) + ((scatterS b.δ N)^2*blockImpulse b es t/(bumpW b.δ N)^3) + ((scatterS b.δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW b.δ N)^2))) := by
    have a1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 40 * Ks) hP) hX1
    have a2 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 80 * C₁) hP)
      (add_nonneg (add_nonneg (add_nonneg hX2 hX3) hX4) hX5)
    linarith
  have hid : (80 * C₁ + 40 * Ks) * (logScale N) ^ 4 * (((scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N) + ((scatterS b.δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N) + ((scatterS b.δ N)^2*blockExterior b es t/(bumpW b.δ N)^2) + ((scatterS b.δ N)^2*blockImpulse b es t/(bumpW b.δ N)^3) + ((scatterS b.δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW b.δ N)^2))) =
      80 * (C₁ * (logScale N) ^ 4 * (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) / (bumpW b.δ N)) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 * ((blockBudget b : ℝ) / (groupRadius N) + (scatterS b.δ N) ^ 2 * (blockBudget b : ℝ) ^ 2 / ((groupRadius N) * (bumpW b.δ N) ^ 2)) * (blockH N) +
      40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 2 * (blockExterior b es t) + 40 * (scatterS b.δ N) ^ 2 * Ks * (logScale N) ^ 4 / (bumpW b.δ N) ^ 3 * (blockImpulse b es t) +
      (40 * Ks * (logScale N) ^ 4 * ((scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N) + 80 * C₁ * (logScale N) ^ 4 * (((scatterS b.δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N) + ((scatterS b.δ N)^2*blockExterior b es t/(bumpW b.δ N)^2) + ((scatterS b.δ N)^2*blockImpulse b es t/(bumpW b.δ N)^3) + ((scatterS b.δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW b.δ N)^2)))) := by
    field_simp
    ring
  linarith [hbound, hD, hid]

/-- (MI6, conditional form: the statement of `mixed_impulse_bound_assembly` with the hypothesis `slice_pointwise`
(MS21) until `Mixed/Slices.lean` provides it; the MS27 bound plus `mixed_scale_arith`). -/
theorem mixed_impulse_bound_assembly_of_slice (δ σ Cstar C₀ Cocc Cext Cwork : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hocc : 0 < Cocc) (hext : 0 < Cext) (hw : 0 < Cwork)
    (hSP : ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ),
      MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      4 * K * logScale N * (blockBudget b : ℝ) * localLambda b.δ N ≤ 1 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/4) * gainSum b es u - K * logScale N ^ 4 * ((blockBudget b : ℝ) / groupRadius N +
          extY b es u / bumpW b.δ N ^ 2 + impY b es u / bumpW b.δ N ^ 3 +
          scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2)) ≤
        mixedDerivSum χ b es u) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      mixedImpulse b es t ≤ blockBudget b*blockH N →
      RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      blockExterior b es t ≤ Cext*blockBudget b*blockH N →
      blockImpulse b es t ≤ Cwork*(blockBudget b:ℝ)^2*bumpW δ N*scatterS δ N →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      let lam := localLambda δ N
      mixedImpulse b es t ≤ C*logScale N^K*k*blockH N*
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N) := by
  obtain ⟨C27, hC27, K, N₀, hmain⟩ := mixed_integral_inequality_of_slice δ σ Cstar C₀ Cocc Cext χ hχ hδ hδ'
    (by linarith) hocc hSP
  refine ⟨C27 * (1 + Cext + Cwork), mul_pos hC27 (by linarith), K, N₀, fun N hN hN2 b hδb hσb hCst hC0 hgood
    hlen0 hlenH es hes t ht hcard hmix hreg hpack hEb hPb => ?_⟩
  dsimp only
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hSc := scalesOK δ hδ hδ' N hN2
  have hε : 0 < coreRadius δ N := hSc.1
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hSc.2.1
  have hW : 0 < bumpW δ N := hSc.2.2.2.2.2.1
  have hL0 : 0 ≤ logScale N := ms25_nonneg N (by omega)
  have hs : 0 < scatterS δ N := by
    unfold scatterS
    exact Real.sqrt_pos.2 (div_pos (inv_pos.2 hN0) hε)
  have hH : 0 < blockH N := by
    unfold blockH spacingD
    exact Real.sqrt_pos.2 (Real.rpow_pos_of_pos hN0 _)
  have hk : (0:ℝ) < (blockBudget b : ℝ) := by
    have hpos : 0 < b.Cstar * likelihoodScale b.δ N := by
      rw [hCst]
      unfold likelihoodScale
      exact mul_pos hCs (Real.rpow_pos_of_pos hN0 _)
    have : 0 < blockBudget b := Nat.ceil_pos.2 hpos
    exact_mod_cast this
  have hmain' := hmain N hN hN2 b hδb hσb hCst hC0 hgood hlen0 hlenH es hes t ht hcard hreg hpack
  have hsa := RepulsiveChaos.mixed_scale_arith (scatterS δ N) (bumpW δ N) (blockH N) (groupRadius N)
    (blockBudget b : ℝ) (blockExterior b es t) (blockImpulse b es t) Cext Cwork hext.le hw.le hs hW hH hgR hk
    hEb hPb
  have hlam : localLambda δ N = scatterS δ N ^ 2 / bumpW δ N ^ 2 := rfl
  rw [hlam]
  have hCL : 0 ≤ C27 * logScale N ^ K := mul_nonneg hC27.le (pow_nonneg hL0 K)
  refine le_trans hmain' ((mul_le_mul_of_nonneg_left hsa hCL).trans (le_of_eq ?_))
  ring

/-- (MS27) The integrated inequality. -/
theorem mixed_integral_inequality (δ σ Cstar C₀ Cocc Cext : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : σ ≤ 1) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b → RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      mixedImpulse b es t ≤ C*logScale N^K*
        ((scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N + (scatterS δ N)^2*(blockBudget b:ℝ)*blockH N/groupRadius N +
          (scatterS δ N)^2*blockExterior b es t/(bumpW δ N)^2 + (scatterS δ N)^2*blockImpulse b es t/(bumpW δ N)^3 +
          (scatterS δ N)^4*(blockBudget b:ℝ)^2*blockH N/(groupRadius N*(bumpW δ N)^2)) := by
  exact mixed_integral_inequality_of_slice δ σ Cstar C₀ Cocc Cext χ hχ hδ hδ' hσ hocc (slice_pointwise χ hχ Cocc)

/-- (MI6) The mixed impulse bound of `Blocks/Impulse.lean`. -/
theorem mixed_impulse_bound_assembly (δ σ Cstar C₀ Cocc Cext Cwork : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hocc : 0 < Cocc) (hext : 0 < Cext) (hw : 0 < Cwork) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      mixedImpulse b es t ≤ blockBudget b*blockH N →
      RegularOccupation b es t Cocc →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      blockExterior b es t ≤ Cext*blockBudget b*blockH N →
      blockImpulse b es t ≤ Cwork*(blockBudget b:ℝ)^2*bumpW δ N*scatterS δ N →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      let lam := localLambda δ N
      mixedImpulse b es t ≤ C*logScale N^K*k*blockH N*
        (s^2/(W*blockH N)+(1+k*lam)*s^2/groupRadius N+lam+k*lam*s/blockH N) := by
  exact mixed_impulse_bound_assembly_of_slice δ σ Cstar C₀ Cocc Cext Cwork χ hχ hδ hδ' hσ hσ' hCs hC₀ hocc hext hw
    (slice_pointwise χ hχ Cocc)

end RepulsiveChaos.MixedSplit
