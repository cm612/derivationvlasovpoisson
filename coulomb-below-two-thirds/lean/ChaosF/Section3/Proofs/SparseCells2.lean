module

public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 3: the second family of cells (continued from `SparseCells`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma st_K_le {C₁ ν : ℝ} (hν : 0 < ν) {N : ℕ}
    (hN : ⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)⌉₊ + 2 ≤ N) :
    C₁ ^ 4 + 2 * C₁ ^ 3 ≤ (N : ℝ) ^ (ν / 2) := by
  have hY : (max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)⌉₊ ≤ N))
  have hmax : 0 ≤ max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : ((max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)) ^ (ν / 2) = max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 := by
    rw [← Real.rpow_mul hmax, show (2 : ℝ) / ν * (ν / 2) = 1 by field_simp, Real.rpow_one]
  have h2 : max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 ≤ (N : ℝ) ^ (ν / 2) := by
    rw [← h1]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hmax _) hY (by linarith)
  exact (le_max_left _ _).trans h2

/-- **Cell estimate, second family.** Applies `sc_cell` to the slab `[a, T2]`, `a = n H_V`, with `H = H_V`. -/
theorem st_line2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ (n : ℕ) (V : ℝ) (q : Phase), P.IsSize N V → P.R1 N / logScale N ^ 5 < V → V ≤ 2 * P.R0 N →
      IsLattice V q → (n : ℝ) * P.HV N V ≤ tf →
      let a := (n : ℝ) * P.HV N V
      let T := st_T2 P A entry γ tf V n q
      (∫ t in a..T, ∑ i ∈ near A (P.HV N V) a t (10 * V) q (γ t),
          ∑ j ∈ (near A (P.HV N V) a t (10 * V) q (γ t)).filter (fun j => i < j),
            pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
        C * logScale N ^ m' * Real.sqrt (charge N / P.ε) * V *
          (P.crowd N V * budget c₀ ζ P.ε A (P.HV N V) a V q γ f a T) ∧
      (∫ t in a..T, ∑ i ∈ near A (P.HV N V) a t (10 * V) q (γ t),
          ∑ j ∈ (near A (P.HV N V) a t (10 * V) q (γ t)).filter (fun j => i < j ∧ V / 2 ≤ ‖(γ t i).2 - (γ t j).2‖),
            pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖) ≤
        C * logScale N ^ m' * Real.sqrt (charge N / P.ε) ^ 2 *
          (P.crowd N V * budget c₀ ζ P.ε A (P.HV N V) a V q γ f a T) ∧
      (∫ t in a..T, ∑ i ∈ near A (P.HV N V) a t (10 * V) q (γ t),
          ∑ j ∈ (near A (P.HV N V) a t (10 * V) q (γ t)).erase i,
            ∑ l ∈ (near A (P.HV N V) a t (10 * V) q (γ t)).erase i,
              mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) * pairF ζ P.ε (γ t) i l) ≤
        C * logScale N ^ m' * V * (P.crowd N V * budget c₀ ζ P.ε A (P.HV N V) a V q γ f a T) := by
  obtain ⟨_, h7⟩ := sn_7 ν c C₁ m hν.le
  set m7 : ℕ := ⌈9 * ν + 23 * (m : ℝ) + 3⌉₊ with hm7
  obtain ⟨c₀, C, hc₀, hC, m', N₀', hL⟩ :=
    sc_cell ζ hζ (ν / 2) (C₀ + 1) (by positivity) (by linarith) (m + m7 + 1)
      (hLA (ν / 2) (C₀ + 1) (by positivity) (by linarith) (m + m7 + 1))
  refine ⟨c₀, C, hc₀, hC, m', max N₀' (max ⌈C₀⌉₊ (⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)⌉₊ + 2)), ?_⟩
  intro N hN hN2 P hPν hA tf htf A entry γ f hG n V q hV hR2 hV2R0 hq hna
  intro a T
  set M : ℕ := m + m7 + 1 with hMdef
  have hMm : m ≤ M := by omega
  have hM7 : m7 ≤ M := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hNN0 : N₀' ≤ N := le_trans (le_max_left _ _) hN
  have hNC : ⌈C₀⌉₊ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNK : ⌈(max (C₁ ^ 4 + 2 * C₁ ^ 3) 1 : ℝ) ^ ((2 : ℝ) / ν)⌉₊ + 2 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hC0N : C₀ ≤ N := (Nat.le_ceil C₀).trans (by exact_mod_cast hNC)
  have hKN := st_K_le hν hNK
  have hsmall : (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-P.ν) ≤ (N : ℝ) ^ (-(ν / 2)) := by
    rw [hPν]
    calc (C₁ ^ 4 + 2 * C₁ ^ 3) * (N : ℝ) ^ (-ν) ≤ (N : ℝ) ^ (ν / 2) * (N : ℝ) ^ (-ν) :=
          mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (-(ν / 2)) := by
          rw [← Real.rpow_add hN0]; congr 1; ring
  obtain ⟨hp, hk1, hε, hH, hWr, hW⟩ := hA.pos
  have hR1 : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hR1R0 : P.R1 N ≤ P.R0 N := by
    have h := R0_ge (N := N) P c hN0 hW hA.W_R0
    have h2 : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (2 * P.ν + c) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [sn_R1]
    calc (N : ℝ) ^ P.ν * P.W ≤ (N : ℝ) ^ (2 * P.ν + c) * P.W := mul_le_mul_of_nonneg_right h2 hW.le
      _ ≤ P.R0 N := h
  have hR0 : 0 < P.R0 N := lt_of_lt_of_le hR1 hR1R0
  have hVlo := sp_size_bounds P N hWr hV
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVlo.1
  have hR0max : P.R0 N ≤ P.Rmax N := by
    rw [sn_Rmax]
    exact le_mul_of_one_le_left hR0.le (Real.one_le_rpow hN1 (by linarith))
  have hVRmax : V ≤ 2 * P.Rmax N := by linarith
  have hb7 := h7 N hN2 P hPν hA V hVlo.1 hVRmax
  have hHV0 : 0 < P.HV N V := HV_pos (N := N) P V hH hR1 hV0
  have hHVH : P.HV N V ≤ P.H := HV_le (N := N) P V hH
  have hH1 : P.HV N V ≤ 1 := hHVH.trans hA.H_one
  have hbd : ∀ x ∈ ({P.ε, P.HV N V, V, P.crowd N V} : Set ℝ),
      (N : ℝ) ^ (-(M : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (M : ℝ) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h <;> rw [h]
    · exact st_pow_bound hMm hN1 (hA.poly P.ε (by simp))
    · exact st_pow_bound hM7 hN1 (hb7 (P.HV N V) (by simp))
    · exact st_pow_bound hM7 hN1 (hb7 V (by simp))
    · exact st_pow_bound hM7 hN1 (hb7 (P.crowd N V) (by simp))
  have hcharge : charge N / P.ε * P.crowd N V / V ^ 2 ≤ (N : ℝ) ^ (-(ν / 2)) := by
    have hs2 := sn_2 P N hN2 hc.le (by rw [hPν]; exact hν.le) hA hV0 hVlo.1 hV2R0
    rw [Real.sq_sqrt (div_nonneg (st_charge_nonneg N) hε.le)] at hs2
    exact hs2.trans hsmall
  have hcr : 0 ≤ P.crowd N V :=
    crowd_nonneg P hN0 (sn_sup_pos P N hN2 hp hW) hR0 hW hV0.le
  have hb0 : 0 ≤ budget c₀ ζ P.ε A (P.HV N V) a V q γ f a a := by
    unfold budget budgetE budgetD budgetB
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    positivity
  have hL1 : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith [st_logScale_one hN2]) _
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hHV0.le
  have hTge : a ≤ T := st_T2_ge P A entry γ tf V n q hHV0.le
  have hTle : T ≤ min (a + P.HV N V) tf := st_T2_le P A entry γ tf V n q hHV0.le hna
  have hTtf : T ≤ tf := hTle.trans (min_le_right _ _)
  have hT3 : T ≤ a + 3 * P.HV N V := by
    have := hTle.trans (min_le_left _ _)
    linarith
  rcases hTge.eq_or_lt with h0 | hpos
  · have h0' : a = T := h0
    rw [← h0']
    simp only [intervalIntegral.integral_same]
    refine ⟨?_, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) (Real.sqrt_nonneg _)) hV0.le)
        (mul_nonneg hcr hb0)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) (sq_nonneg _)) (mul_nonneg hcr hb0)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hL1) hV0.le) (mul_nonneg hcr hb0)
  · have hsys := sc_isSystem_sub hG.system (Set.Icc_subset_Icc ha0 hTtf)
    have hpolyM : ∀ i ∈ A, ∀ t ∈ Icc a T, ‖γ t i‖ ≤ (N : ℝ) ^ (M : ℝ) := fun i hi t ht =>
      (hG.poly i hi t ⟨ha0.trans ht.1, ht.2.trans hTtf⟩).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast (by omega : m ≤ M)))
    have hexfM : (∫ t in a..T, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (M : ℝ) := by
      have hk : P.k ≤ (N : ℝ) ^ (m : ℝ) := (hA.poly _ (by simp)).2
      have hk0 : 0 ≤ P.k := by linarith
      have hpm : 0 ≤ (N : ℝ) ^ (m : ℝ) := Real.rpow_nonneg hN0.le _
      have h1 : C₀ * P.k * P.H ≤ (N : ℝ) * (N : ℝ) ^ (m : ℝ) := by
        calc C₀ * P.k * P.H ≤ C₀ * P.k := mul_le_of_le_one_right (mul_nonneg hC₀ hk0) hA.H_one
          _ ≤ C₀ * (N : ℝ) ^ (m : ℝ) := mul_le_mul_of_nonneg_left hk hC₀
          _ ≤ (N : ℝ) * (N : ℝ) ^ (m : ℝ) := mul_le_mul_of_nonneg_right hC0N hpm
      have h2 : (N : ℝ) * (N : ℝ) ^ (m : ℝ) = (N : ℝ) ^ ((m : ℝ) + 1) := by
        rw [Real.rpow_add_one hN0.ne']; ring
      have h3 : (N : ℝ) ^ ((m : ℝ) + 1) ≤ (N : ℝ) ^ (M : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          have : (m : ℝ) + 1 ≤ M := by exact_mod_cast (by omega : m + 1 ≤ M)
          exact this)
      have hI := st_int_le htf.1 hG.system ha0 hpos.le hTtf
      linarith [hG.exterior]
    have hcnt : ∀ t ∈ Ico a T, ((near A (P.HV N V) a t (bigRadius N V) q (γ t)).card : ℝ) ≤
        (C₀ + 1) * logScale N ^ M * P.crowd N V := by
      intro t ht
      have ht' : t ∈ Icc ((n : ℝ) * P.HV N V) ((n : ℝ) * P.HV N V + P.HV N V) :=
        ⟨ht.1, ht.2.le.trans (by linarith [hTle.trans (min_le_left _ _)])⟩
      have ht0 : t ∈ Icc (0 : ℝ) tf := ⟨ha0.trans ht.1, ht.2.le.trans hTtf⟩
      have hnot := st_T2_lt P A entry γ tf V n q ht
      have hc1 := sl_count2 ζ P A entry γ f tf C₀ m hG V hV hR2 q hq n t ht' ht0 hnot
      have hLM1 : 1 ≤ logScale N ^ M := one_le_pow₀ (st_logScale_one hN2)
      have hpos' : 0 ≤ (C₀ + 1) * P.crowd N V := mul_nonneg (by linarith) hcr
      calc ((near A (P.HV N V) a t (bigRadius N V) q (γ t)).card : ℝ)
          ≤ (C₀ + 1) * P.crowd N V := hc1
        _ ≤ (C₀ + 1) * logScale N ^ M * P.crowd N V := by
            nlinarith [mul_nonneg hpos' (sub_nonneg.2 hLM1)]
    exact hL N hNN0 hN2 P.ε (P.HV N V) V a a T (P.crowd N V) hbd hH1 le_rfl hpos
      (by linarith [hT3]) hcharge A γ f hsys hpolyM hexfM q hcnt

end ChaosF.Proofs
