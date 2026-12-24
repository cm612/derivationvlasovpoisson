module

public import ChaosF.Section3.Proofs.SparseSum2

/-! # Part F, Section 3: the D-part of the first-family cells (`ss_Dloc`), the B-part and the exponential count (`ss_B`, `ss_exp`, `ss_loc`)

Continues `SparseSum2`: the cut-off integrands `ssG0`, `ssG`, the pointwise bound of the D-part of a cell (`ss_pwc`) and its sum
over the centres (`ss_Dloc`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `3 ≤ L²` for `N ≥ 4`. -/
lemma ss_L2 {N : ℕ} (hN : 4 ≤ N) : 3 ≤ logScale N ^ 2 := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 2 ≤ logScale N := by
    show 2 ≤ Real.log (2 * N)
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  nlinarith

/-- The D-part integrand of the cell of centre `q` and size `V` at time `t`. -/
noncomputable def ssG0 {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (V : ℝ) (q : Phase) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ (i ∈ near A P.H 0 t (bigRadius N V) q (γ t) ∨
      j ∈ near A P.H 0 t (bigRadius N V) q (γ t))),
    pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) V / V ^ 2

lemma ssG0_nonneg {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (V : ℝ) (q : Phase) (t : ℝ) (hV : 0 < V) (hH : 0 < P.H) :
    0 ≤ ssG0 ζ P A entry γ V q t := by
  unfold ssG0
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hF : 0 ≤ pairF ζ P.ε (γ t) i j := mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
  exact div_nonneg (mul_nonneg hF (le_min (sm_relSize_nonneg hH _ _) hV.le)) (sq_nonneg _)

/-- The D-part integrand with the level cut-off `L⁴ V`. -/
noncomputable def ssG {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (V : ℝ) (t : ℝ) (i j : Fin N) : ℝ :=
  if pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V then
    4 * logScale N ^ 4 * (pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
      pairLevel P A entry γ t i j ^ 2)
  else 0

lemma ssG_nonneg {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (V t : ℝ) (i j : Fin N) (hL0 : 0 ≤ logScale N) (hWr : 0 < P.Wr) (hH : 0 < P.H)
    (hR : 0 < P.R1 N) : 0 ≤ ssG ζ P A entry γ V t i j := by
  unfold ssG
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0 4))
      (sparseTerm_nonneg ζ P A entry γ t i j hWr hH hR)
  · exact le_refl 0

lemma ss_sumG {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (V t : ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (if i < j then ssG ζ P A entry γ V t i j else 0) =
      4 * logScale N ^ 4 * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
          pairLevel P A entry γ t i j ^ 2 := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold ssG
  by_cases h1 : i < j <;> by_cases h2 : pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V <;> simp [h1, h2]

/-- Pointwise: the D-part of a cell at time `t` is at most the cut-off sum of the pairs touching it. -/
lemma ss_pwc {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m) (hN : 4 ≤ N) (tf V : ℝ) (q : Phase) (h0 : 0 ≤ tf)
    (htf : tf ≤ 2 * P.H) (hV : 0 < V) (t : ℝ) (ht0 : 0 ≤ t) :
    (if t < st_T1 P A entry γ tf V q then ssG0 ζ P A entry γ V q t else 0) ≤
      ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ (i ∈ near A P.H 0 t (bigRadius N V) q (γ t) ∨
        j ∈ near A P.H 0 t (bigRadius N V) q (γ t)) then ssG ζ P A entry γ V t i j else 0) := by
  have hL := ss_L2 hN
  have hN2 : 2 ≤ N := by omega
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hWr := hA.pos.2.2.2.2.1
  have hH := hA.pos.2.2.2.1
  have hR := R1_pos (N := N) P hN2 hA.pos.2.2.2.2.2
  split_ifs with ht
  · unfold ssG0
    simp only [Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    split_ifs with hQ
    · have hPl2 : pairLevel P A entry γ t i j ≤ 2 * logScale N ^ 2 * V := by
        unfold pairLevel
        rcases hQ.2 with h | h
        · exact (min_le_left _ _).trans (ss_K P A entry γ c C₁ m hA hN2 hL tf V q (γ t i) t h0 htf hV
            ⟨ht0, ht⟩ (Finset.mem_filter.1 h).2)
        · exact (min_le_right _ _).trans (ss_K P A entry γ c C₁ m hA hN2 hL tf V q (γ t j) t h0 htf hV
            ⟨ht0, ht⟩ (Finset.mem_filter.1 h).2)
      have hPl0 : 0 < pairLevel P A entry γ t i j := by
        unfold pairLevel
        exact lt_of_lt_of_le hWr (le_min (sl_ge P A entry γ t _ hWr hH hR) (sl_ge P A entry γ t _ hWr hH hR))
      have hle : pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V := hPl2.trans (ss_L4 hL hV)
      unfold ssG
      rw [if_pos hle]
      have hF : 0 ≤ pairF ζ P.ε (γ t) i j := mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
      exact ss_pair_bound hF (sm_relSize_nonneg hH _ _) hPl0 hPl2 hV hL1
    · simp
  · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact ssG_nonneg ζ P A entry γ V t i j hL0 hWr hH hR
    · exact le_refl 0

/-- **Item 4, `ss_Dloc`**: the D-parts of the first-family cells of one size, summed over the centres. -/
lemma ss_Dloc (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (C₀ C₁ c : ℝ) (m : ℕ) (hc : 0 < c) (M₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N → ∀ (P : Params) (tf : ℝ) (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (V : ℝ),
      P.Admissible N c C₁ m → tf ∈ Icc (0 : ℝ) (2 * P.H) → Given ζ P A entry γ f tf C₀ m → P.IsSize N V →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) ≤
        C * logScale N ^ 16 * sparseSum ζ P A entry γ tf (logScale N ^ 4 * V) := by
  obtain ⟨Cs, hCs, hcnt⟩ := ss_cnt
  refine ⟨8 * Cs * 100 ^ 6, mul_pos (mul_pos (by norm_num) hCs) (by norm_num), ?_⟩
  intro N hN P tf A entry γ f V hA htf hG hV
  have hN2 : 2 ≤ N := by omega
  have hL := ss_L2 hN
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have h0 : 0 ≤ tf := htf.1
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hR := R1_pos (N := N) P hN2 hA.pos.2.2.2.2.2
  have hVWr : P.Wr ≤ V := by
    obtain ⟨l, rfl, -⟩ := hV
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hV0 : 0 < V := lt_of_lt_of_le hWr hVWr
  set S := st_ctr V ((N : ℝ) ^ M₀) with hS
  set Ψ : Phase → ℝ → ℝ := fun q => Set.indicator (Set.Iio (st_T1 P A entry γ tf V q)) (ssG0 ζ P A entry γ V q)
    with hΨdef
  have hΨpt : ∀ q t, Ψ q t = if t < st_T1 P A entry γ tf V q then ssG0 ζ P A entry γ V q t else 0 := by
    intro q t
    simp only [hΨdef, Set.indicator_apply, Set.mem_Iio]
  have hΨnn : ∀ q t, 0 ≤ Ψ q t := by
    intro q t
    rw [hΨpt]
    split_ifs
    · exact ssG0_nonneg ζ P A entry γ V q t hV0 hH
    · exact le_refl 0
  have hΨint : ∀ q, IntegrableOn (Ψ q) (Icc 0 tf) := fun q =>
    (by
      have hG0 : IntegrableOn (ssG0 ζ P A entry γ V q) (Icc 0 tf) := by
        unfold ssG0
        exact sci_D_int hζ.smooth.continuousOn hε hG.system P.H 0 V (bigRadius N V) q
      exact hG0.indicator measurableSet_Iio)
  have hIntΨ : ∀ q, IntervalIntegrable (Ψ q) volume 0 tf := fun q =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (hΨint q)
  have hbud : ∀ q ∈ S, budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) ≤
      ∫ t in (0 : ℝ)..tf, Ψ q t := by
    intro q _
    have hT0 : 0 ≤ st_T1 P A entry γ tf V q := st_T1_nonneg P A entry γ tf V q h0
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ st_T1 P A entry γ tf V q := by
      rw [ae_iff]
      have e : {x : ℝ | ¬ x ≠ st_T1 P A entry γ tf V q} = {st_T1 P A entry γ tf V q} := by
        ext x; simp
      rw [e]; exact measure_singleton _
    have e1 : (∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, ssG0 ζ P A entry γ V q t) =
        ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, Ψ q t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with x hx hxI
      rw [Set.uIoc_of_le hT0] at hxI
      rw [hΨdef]
      exact (Set.indicator_of_mem (show x ∈ Set.Iio (st_T1 P A entry γ tf V q) from
        lt_of_le_of_ne hxI.2 hx) _).symm
    calc budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q)
        = ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, ssG0 ζ P A entry γ V q t := rfl
      _ = ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, Ψ q t := e1
      _ ≤ ∫ t in (0 : ℝ)..tf, Ψ q t :=
          intervalIntegral.integral_mono_interval (le_refl 0) hT0 (st_T1_le P A entry γ tf V q h0)
            (ae_of_all _ fun t => hΨnn q t) (hIntΨ q)
  have hsumI : ∑ q ∈ S, budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) ≤
      ∫ t in (0 : ℝ)..tf, ∑ q ∈ S, Ψ q t :=
    calc ∑ q ∈ S, budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q)
        ≤ ∑ q ∈ S, ∫ t in (0 : ℝ)..tf, Ψ q t := Finset.sum_le_sum hbud
      _ = ∫ t in (0 : ℝ)..tf, ∑ q ∈ S, Ψ q t :=
          (intervalIntegral.integral_finsetSum fun q _ => hIntΨ q).symm
  have hpt : ∀ t ∈ Icc (0 : ℝ) tf, ∑ q ∈ S, Ψ q t ≤
      8 * Cs * 100 ^ 6 * logScale N ^ 16 *
        ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
          pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
            pairLevel P A entry γ t i j ^ 2 := by
    intro t ht
    have hKc : ∀ i ∈ A, ((S.filter (fun q => i ∈ near A P.H 0 t (bigRadius N V) q (γ t))).card : ℝ) ≤
        Cs * (100 * logScale N ^ 2) ^ 6 := by
      intro i hi
      have e : S.filter (fun q => i ∈ near A P.H 0 t (bigRadius N V) q (γ t)) =
          S.filter (fun q => ‖mark P.H 0 t (γ t i) - q‖ ≤ bigRadius N V) :=
        Finset.filter_congr fun q _ => by
          simp only [near, Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
      rw [e]
      exact hcnt N hN2 M₀ V _ hV0
    have h1 : ∑ q ∈ S, Ψ q t ≤ ∑ q ∈ S, ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ (i ∈ near A P.H 0 t (bigRadius N V) q (γ t) ∨
        j ∈ near A P.H 0 t (bigRadius N V) q (γ t)) then ssG ζ P A entry γ V t i j else 0) :=
      Finset.sum_le_sum fun q _ => by
        rw [hΨpt]
        exact ss_pwc ζ P A entry γ c C₁ m hA hN tf V q h0 htf.2 hV0 t ht.1
    have h2 := ss_or S A (fun q => near A P.H 0 t (bigRadius N V) q (γ t)) hKc
      (fun i j => ssG ζ P A entry γ V t i j)
      (fun i j => ssG_nonneg ζ P A entry γ V t i j hL0 hWr hH hR)
    calc ∑ q ∈ S, Ψ q t ≤ _ := h1
      _ ≤ 2 * (Cs * (100 * logScale N ^ 2) ^ 6) *
            ∑ i ∈ A, ∑ j ∈ A, (if i < j then ssG ζ P A entry γ V t i j else 0) := h2
      _ = 2 * (Cs * (100 * logScale N ^ 2) ^ 6) * (4 * logScale N ^ 4 *
            ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
              pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
                pairLevel P A entry γ t i j ^ 2) := by rw [ss_sumG]
      _ = _ := by ring
  have hSint : IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
          pairLevel P A entry γ t i j ^ 2) (Icc 0 tf) :=
    sm_D hζ P A entry γ f tf c C₁ m hA hN2 hL h0 htf.2 hG.system _
  have hIntL : IntervalIntegrable (fun t => ∑ q ∈ S, Ψ q t) volume 0 tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr ?_
    have := integrable_finsetSum' (μ := volume.restrict (Icc 0 tf)) S
      (f := fun q t => Ψ q t) (fun q _ => hΨint q)
    show Integrable _ (volume.restrict (Icc 0 tf))
    convert this using 1
    funext t
    simp only [Finset.sum_apply]
  have hIntR : IntervalIntegrable (fun t => 8 * Cs * 100 ^ 6 * logScale N ^ 16 *
      ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
        pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
          pairLevel P A entry γ t i j ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).mpr (hSint.const_mul _)
  calc ∑ q ∈ S, budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q)
      ≤ ∫ t in (0 : ℝ)..tf, ∑ q ∈ S, Ψ q t := hsumI
    _ ≤ ∫ t in (0 : ℝ)..tf, 8 * Cs * 100 ^ 6 * logScale N ^ 16 *
        ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ logScale N ^ 4 * V),
          pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
            pairLevel P A entry γ t i j ^ 2 :=
        intervalIntegral.integral_mono_on h0 hIntL hIntR fun t ht => hpt t ht
    _ = 8 * Cs * 100 ^ 6 * logScale N ^ 16 * sparseSum ζ P A entry γ tf (logScale N ^ 4 * V) :=
        intervalIntegral.integral_const_mul _ _

/-- **Item 5, `ss_B`**: the B-part of the first-family cells of one size, summed over the centres, is at most the
budget sum `calL` at the size `L⁴ V`. -/
lemma ss_B (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (M₀ : ℕ) (hN : 2 ≤ N) (hWr : 0 < P.Wr) (hε : 0 < P.ε) (h0 : 0 ≤ tf)
    (V : ℝ) (hV : P.IsSize N V) :
    ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) ≤
      calL ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) := by
  have hV0 : 0 < V := ss_pos P N V V hWr ((ss_mem P N V V hWr).2 ⟨hV, le_refl V⟩)
  have hL1 : 1 ≤ logScale N ^ 4 := one_le_pow₀ (st_logScale_one hN)
  have hmem : V ∈ ss_sizes P N (logScale N ^ 4 * V) :=
    (ss_mem P N _ V hWr).2 ⟨hV, le_mul_of_one_le_left hV0.le hL1⟩
  unfold calL
  exact Finset.single_le_sum (f := fun V' => ∑ q ∈ st_ctr V' ((N : ℝ) ^ M₀),
      budgetB ζ P.ε A P.H 0 V' q γ f 0 (st_T1 P A entry γ tf V' q))
    (fun V' hV' => Finset.sum_nonneg fun q _ =>
      budgetB_nonneg hε (ss_pos P N _ V' hWr hV') (st_T1_nonneg P A entry γ tf V' q h0)) hmem

/-- **Item 6, `ss_exp`**: the number of centres of one size is at most `C N^{6(M₀+m)}`, so the sum of the constant
terms `exp(-c₀ L²)` is at most one for `N` large. -/
lemma ss_exp (c₀ : ℝ) (hc₀ : 0 < c₀) (M₀ m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Wr V : ℝ), 0 < Wr → (N : ℝ) ^ (-(m : ℝ)) ≤ Wr → Wr ≤ V →
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), Real.exp (-c₀ * logScale N ^ 2) ≤ 1 := by
  obtain ⟨C, hC, hsb⟩ := sb_count
  set K : ℝ := (((M₀ + m) * 6 : ℕ) : ℝ) with hKdef
  set Λ : ℝ := max 1 ((K + |Real.log (64 * C)| + 1) / c₀) with hΛdef
  refine ⟨⌈Real.exp Λ⌉₊ + 2, fun N hN hN2 Wr V hWr hWrN hWV => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  -- the logarithmic size
  have hlogN : Real.log N ≤ logScale N := by
    show Real.log N ≤ Real.log (2 * N)
    exact Real.log_le_log hNpos (by linarith)
  have hexpN : Real.exp Λ ≤ N := by
    have h1 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (show ⌈Real.exp Λ⌉₊ ≤ N by omega)
    exact (Nat.le_ceil _).trans h1
  have hΛL : Λ ≤ logScale N := by
    show Λ ≤ Real.log (2 * N)
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hL1 : 1 ≤ logScale N := hΛ1.trans hΛL
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hcL : K + |Real.log (64 * C)| + 1 ≤ c₀ * logScale N := by
    have h1 : (K + |Real.log (64 * C)| + 1) / c₀ ≤ Λ := le_max_right _ _
    rw [div_le_iff₀ hc₀] at h1
    nlinarith
  have hkey : Real.log (64 * C) + K * logScale N - c₀ * logScale N ^ 2 ≤ 0 := by
    have hA : (K + |Real.log (64 * C)| + 1 - K) * logScale N ≤ (c₀ * logScale N - K) * logScale N :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hB : |Real.log (64 * C)| + 1 ≤ (|Real.log (64 * C)| + 1) * logScale N := by
      nlinarith [abs_nonneg (Real.log (64 * C))]
    have hl := le_abs_self (Real.log (64 * C))
    nlinarith
  -- the count of centres
  set ρ : ℝ := (N : ℝ) ^ M₀ / V + 1 with hρdef
  have hV0 : 0 < V := lt_of_lt_of_le hWr hWV
  have hNm : (N : ℝ) ^ (-(m : ℝ)) = (((N : ℝ) ^ m))⁻¹ := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast]
  have hprod : 1 ≤ (N : ℝ) ^ m * Wr := by
    have h1 := mul_le_mul_of_nonneg_left (hNm ▸ hWrN) (le_of_lt (pow_pos hNpos m))
    rw [mul_inv_cancel₀ (pow_pos hNpos m).ne'] at h1
    exact h1
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ (N : ℝ) ^ M₀ / V := by positivity
    linarith
  have hρX : ρ ≤ 2 * (N : ℝ) ^ (M₀ + m) := by
    have h1 : (N : ℝ) ^ M₀ / V ≤ (N : ℝ) ^ M₀ * (N : ℝ) ^ m := by
      have h2 : (N : ℝ) ^ M₀ / Wr ≤ (N : ℝ) ^ M₀ * (N : ℝ) ^ m := by
        rw [div_le_iff₀ hWr]
        nlinarith [mul_le_mul_of_nonneg_left hprod (pow_nonneg hNpos.le M₀)]
      have h3 : (N : ℝ) ^ M₀ / V ≤ (N : ℝ) ^ M₀ / Wr :=
        div_le_div_of_nonneg_left (by positivity) hWr hWV
      linarith
    have h4 : (N : ℝ) ^ (M₀ + m) = (N : ℝ) ^ M₀ * (N : ℝ) ^ m := pow_add _ _ _
    have h5 : 1 ≤ (N : ℝ) ^ (M₀ + m) := one_le_pow₀ (by linarith)
    rw [hρdef]
    linarith
  have hcard : ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) ≤ C * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 := by
    have hsub := hsb V ρ (st_ctr V ((N : ℝ) ^ M₀)) hV0 hρ1
      (fun c hc => ((st_mem hV0 c).1 hc).1) 0
    have hfilt : (st_ctr V ((N : ℝ) ^ M₀)).filter (fun q => ‖(0 : Phase) - q‖ ≤ ρ * V) =
        st_ctr V ((N : ℝ) ^ M₀) := by
      apply Finset.filter_true_of_mem
      intro q hq
      have hqn : ‖q‖ ≤ (N : ℝ) ^ M₀ := ((st_mem hV0 q).1 hq).2
      have hρV : ρ * V = (N : ℝ) ^ M₀ + V := by
        rw [hρdef]; field_simp
      rw [hρV, zero_sub, norm_neg]
      linarith
    rw [hfilt] at hsub
    refine hsub.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hρX 6) hC.le
  have hX6 : ((N : ℝ) ^ (M₀ + m)) ^ 6 = (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) := by rw [← pow_mul]
  have hpow : C * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 = (64 * C) * (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) := by
    rw [← hX6]; ring
  have hXexp : (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) ≤ Real.exp (K * logScale N) := by
    have hpos : (0 : ℝ) < (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) := pow_pos hNpos _
    calc (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) = Real.exp (Real.log ((N : ℝ) ^ (((M₀ + m) * 6 : ℕ)))) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp (K * logScale N) := by
          apply Real.exp_le_exp.2
          rw [Real.log_pow, hKdef]
          exact mul_le_mul_of_nonneg_left hlogN (by positivity)
  have he : (64 * C) * Real.exp (K * logScale N) * Real.exp (-c₀ * logScale N ^ 2) =
      Real.exp (Real.log (64 * C) + K * logScale N - c₀ * logScale N ^ 2) := by
    rw [show Real.log (64 * C) + K * logScale N - c₀ * logScale N ^ 2 =
      Real.log (64 * C) + (K * logScale N) + (-c₀ * logScale N ^ 2) by ring, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity)]
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((st_ctr V ((N : ℝ) ^ M₀)).card : ℝ) * Real.exp (-c₀ * logScale N ^ 2)
      ≤ C * (2 * (N : ℝ) ^ (M₀ + m)) ^ 6 * Real.exp (-c₀ * logScale N ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = (64 * C) * (N : ℝ) ^ (((M₀ + m) * 6 : ℕ)) * Real.exp (-c₀ * logScale N ^ 2) := by rw [hpow]
    _ ≤ (64 * C) * Real.exp (K * logScale N) * Real.exp (-c₀ * logScale N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXexp (mul_nonneg (by norm_num) hC.le))
          (Real.exp_nonneg _)
    _ = Real.exp (Real.log (64 * C) + K * logScale N - c₀ * logScale N ^ 2) := he
    _ ≤ 1 := Real.exp_le_one_iff.2 hkey

/-- **Item 7, `ss_loc`**: the budgets `Φ` of the first-family cells of one size, summed over the centres. -/
lemma ss_loc (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (C₀ C₁ c c₀ : ℝ) (m M₀ : ℕ) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.Admissible N c C₁ m →
      ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
        (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m → ∀ V : ℝ, P.IsSize N V →
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
          C * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V)) := by
  obtain ⟨C0, hC0, hcard0⟩ := ss_card0 ζ C₀ C₁ c m hc
  obtain ⟨CE, hCE, hE⟩ := ss_E ζ C₀ C₁ c m hc hC₀
  obtain ⟨CD, hCD, hD⟩ := ss_Dloc ζ hζ C₀ C₁ c m hc M₀
  obtain ⟨N₁, hX⟩ := ss_exp c₀ hc₀ M₀ m
  refine ⟨C0 + CE + CD + 1, by linarith, N₁ + 4, fun N hN hN4 P hA tf htf A entry γ f hG V hV => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN' : N₁ ≤ N := by omega
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hR : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have h0 : 0 ≤ tf := htf.1
  have hk1 : 1 ≤ P.k := hA.pos.2.1
  have hk0 : 0 ≤ P.k := by linarith
  have hVWr : P.Wr ≤ V := by
    obtain ⟨l, rfl, -⟩ := hV
    exact le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num))
  have hWrN : (N : ℝ) ^ (-(m : ℝ)) ≤ P.Wr := (hA.poly P.Wr (by simp)).1
  have h1 := hcard0 N hN2 P M₀ tf A entry γ f V hA htf hG hV
  have h2 := hE N hN2 P M₀ tf A entry γ f V hA htf hG hV
  have h3 := hD N hN4 P tf A entry γ f V hA htf hG hV
  have h4 := ss_B ζ P A entry γ f tf M₀ hN2 hWr hε h0 V hV
  have h5 := hX N hN' hN2 P.Wr V hWr hWrN hVWr
  have hsplit : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q =
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ((near A P.H 0 0 (bigRadius N V) q (γ 0)).card : ℝ) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetE A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetD ζ P.ε A P.H 0 V q γ 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), budgetB ζ P.ε A P.H 0 V q γ f 0 (st_T1 P A entry γ tf V q) +
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), Real.exp (-c₀ * logScale N ^ 2) := by
    simp only [ssPhi1, budget, Finset.sum_add_distrib]
  have hSx : 0 ≤ sparseSum ζ P A entry γ tf (logScale N ^ 4 * V) :=
    sparseSum_nonneg ζ P A entry γ tf _ hWr hH hR h0
  have hCl : 0 ≤ calL ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) :=
    calL_nonneg ζ P A entry γ f tf M₀ _ hWr hε h0
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL12 : logScale N ^ 12 ≤ logScale N ^ 16 := pow_le_pow_right₀ hL1 (by norm_num)
  have hM1 : 1 ≤ logScale N ^ 16 := one_le_pow₀ hL1
  have hMk : 1 ≤ logScale N ^ 16 * P.k := one_le_mul_of_one_le_of_one_le hM1 hk1
  have e1 : C0 * logScale N ^ 12 * P.k ≤ C0 * logScale N ^ 16 * P.k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL12 hC0.le) hk0
  have e2 : CE * logScale N ^ 12 * P.k ≤ CE * logScale N ^ 16 * P.k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL12 hCE.le) hk0
  have e4 : calL ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) ≤
      logScale N ^ 16 * calL ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) :=
    le_mul_of_one_le_left hCl hM1
  have hcalZ : calZ ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) =
      sparseSum ζ P A entry γ tf (logScale N ^ 4 * V) + calL ζ P A entry γ f tf M₀ (logScale N ^ 4 * V) := rfl
  rw [hsplit, hcalZ]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
  have hpos1 : 0 ≤ C0 * (logScale N ^ 16 * sparseSum ζ P A entry γ tf (logScale N ^ 4 * V)) :=
    mul_nonneg hC0.le (mul_nonneg (by positivity) hSx)
  nlinarith [mul_nonneg hC0.le (mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hSx),
    mul_nonneg hCE.le (mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hSx),
    mul_nonneg hCD.le (mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hk0),
    mul_nonneg (add_nonneg (add_nonneg hC0.le hCE.le) hCD.le) (mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hCl),
    mul_nonneg hCD.le (mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hCl),
    mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hk0,
    mul_nonneg (by positivity : (0 : ℝ) ≤ logScale N ^ 16) hSx, hsum, hE, hcard0]

end ChaosF.Proofs
