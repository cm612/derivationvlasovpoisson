module

public import ChaosF.Section3.Proofs.SparseDlow4

/-! # Part F, Section 3: the chain for `sd_low`, first part (mass bound, swap of the cell sums) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Step 1: the transported marks and the radius `R₁` are at most `N^{M₀}` once `M₀ ≥ 2m + ⌈ν⌉ + 3`. -/
lemma sd_mass {c C₁ : ℝ} {m : ℕ} (P : Params) (hA : P.Admissible N c C₁ m) (hN : 5 ≤ N)
    (z : Phase) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hz : ‖z‖ ≤ (N : ℝ) ^ (m : ℝ)) (M₀ : ℕ)
    (hM : 2 * m + ⌈P.ν⌉₊ + 3 ≤ M₀) :
    ‖mark P.H 0 t z‖ + 2 * P.R1 N ≤ (N : ℝ) ^ M₀ := by
  obtain ⟨hp, hk, hε, hH, hWr, hW⟩ := hA.pos
  have hH1 := hA.H_one
  have hHl := (hA.poly P.H (by simp)).1
  have hWu := (hA.poly P.W (by simp)).2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNm : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  rw [hNm] at hHl
  rw [Real.rpow_natCast] at hz hWu
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hN0 m
  have hHinv : P.H⁻¹ ≤ (N : ℝ) ^ m := by
    have h := inv_anti₀ (inv_pos.2 hXpos) hHl
    rwa [inv_inv] at h
  have hmark := sd_mark_norm P.H t ((N : ℝ) ^ m) hH hH1 hXpos.le ht0 ht2 z hz
  have hmark2 : 3 * (N : ℝ) ^ m / P.H ≤ 3 * ((N : ℝ) ^ m * (N : ℝ) ^ m) := by
    calc 3 * (N : ℝ) ^ m / P.H = 3 * (N : ℝ) ^ m * P.H⁻¹ := by ring
      _ ≤ 3 * (N : ℝ) ^ m * (N : ℝ) ^ m := mul_le_mul_of_nonneg_left hHinv (by positivity)
      _ = 3 * ((N : ℝ) ^ m * (N : ℝ) ^ m) := by ring
  have hR1 : P.R1 N = (N : ℝ) ^ P.ν * P.W := rfl
  have hY : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ ⌈P.ν⌉₊ := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil P.ν)
    rwa [Real.rpow_natCast] at h
  have hR1le : P.R1 N ≤ (N : ℝ) ^ ⌈P.ν⌉₊ * (N : ℝ) ^ m := by
    rw [hR1]
    exact mul_le_mul hY hWu hW.le (by positivity)
  set K : ℕ := 2 * m + ⌈P.ν⌉₊ with hKdef
  have e1 : (N : ℝ) ^ m * (N : ℝ) ^ m ≤ (N : ℝ) ^ K := by
    rw [← pow_add]; exact pow_le_pow_right₀ hN1 (by omega)
  have e2 : (N : ℝ) ^ ⌈P.ν⌉₊ * (N : ℝ) ^ m ≤ (N : ℝ) ^ K := by
    rw [← pow_add]; exact pow_le_pow_right₀ hN1 (by omega)
  have e3 : (N : ℝ) ^ K * 5 ≤ (N : ℝ) ^ M₀ := by
    have h1 : (N : ℝ) ^ K * 5 ≤ (N : ℝ) ^ K * N :=
      mul_le_mul_of_nonneg_left hN5 (by positivity)
    have h2 : (N : ℝ) ^ (K + 1) ≤ (N : ℝ) ^ M₀ := pow_le_pow_right₀ hN1 (by omega)
    rw [pow_succ] at h2
    linarith
  linarith

/-- Pointwise nonnegativity of one cell term. -/
lemma sd_cell_nonneg (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf V : ℝ) (q : Phase) (hH : 0 ≤ P.H) (t : ℝ) : 0 ≤ sdCellTerm ζ P A entry γ tf V q t := by
  unfold sdCellTerm
  split_ifs
  · unfold sdW sdX
    refine mul_nonneg (div_nonneg zero_le_four (sq_nonneg _)) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (norm_nonneg _)
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (sd_pairF_nonneg ζ _ _ _ _) (div_nonneg (norm_nonneg _) hH)
  · exact le_rfl

/-- A finite sum of interval integrable functions (as a lambda). -/
lemma sd_ii_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext t
  simp [Finset.sum_apply]

/-- Step 2: the integral of the `u ≤ K` part is at most the sum over the cells of `4/V² ∫(sdW + sdX)`. -/
lemma sd_swap_int (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0)) (P : Params) (N : ℕ) (hN : 4 ≤ N)
    {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) (hν : 0 ≤ P.ν) (hc : 0 ≤ c)
    (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (tf R M : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f)
    (hR1 : R ≤ P.R1 N) (hM : ∀ t ∈ Icc 0 tf, ∀ e ∈ A, ‖mark P.H 0 t (γ t e)‖ + 2 * P.R1 N ≤ M) :
    sdLow ζ P A entry γ tf R ≤
      ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M,
        4 / V ^ 2 * ((∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) := by
  obtain ⟨hp, hk, hε, hH, hWr, hW⟩ := hA.pos
  have hH0 : (0 : ℝ) ≤ P.H := hH.le
  set S : Set ℝ := ⋃ V ∈ ss_sizes P N (2 * R), ⋃ q ∈ st_ctr V M, {st_T1 P A entry γ tf V q} with hS
  have hSfin : S.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun V _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun q _ => Set.finite_singleton _
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S :=
    measure_eq_zero_iff_ae_notMem.mp (hSfin.measure_zero volume)
  have hU : ∀ V q, IntervalIntegrable (fun t => sdCellTerm ζ P A entry γ tf V q t) volume 0 tf := by
    intro V q
    have hg := ((sd_W_int hζ hε hsys P.H V q h0).add
      (sd_X_int hζ hε hsys P.H V q h0 hH)).const_mul (4 / V ^ 2)
    unfold sdCellTerm
    exact sd_ite_ii h0 hg
  have hUs : ∀ V, IntervalIntegrable
      (fun t => ∑ q ∈ st_ctr V M, sdCellTerm ζ P A entry γ tf V q t) volume 0 tf :=
    fun V => sd_ii_sum _ _ _ _ fun q _ => hU V q
  have hUss : IntervalIntegrable
      (fun t => ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M, sdCellTerm ζ P A entry γ tf V q t)
      volume 0 tf :=
    sd_ii_sum _ _ _ _ fun V _ => hUs V
  have hUint : ∫ t in (0 : ℝ)..tf, ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M,
        sdCellTerm ζ P A entry γ tf V q t =
      ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M,
        4 / V ^ 2 * ((∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdW ζ P A entry γ V q t) +
          ∫ t in (0 : ℝ)..st_T1 P A entry γ tf V q, sdX ζ P A entry γ V q t) := by
    rw [intervalIntegral.integral_finsetSum fun V _ => hUs V]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [intervalIntegral.integral_finsetSum fun q _ => hU V q]
    exact Finset.sum_congr rfl fun q _ =>
      sd_cell_int ζ hζ P A entry γ f tf V q hε hH h0 hsys
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..tf, ∑ V ∈ ss_sizes P N (2 * R), ∑ q ∈ st_ctr V M,
      sdCellTerm ζ P A entry γ tf V q t :=
    intervalIntegral.integral_nonneg h0 fun t _ =>
      Finset.sum_nonneg fun V _ => Finset.sum_nonneg fun q _ =>
        sd_cell_nonneg ζ P A entry γ tf V q hH0 t
  unfold sdLow
  by_cases hG : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      pairLevel P A entry γ t i j ≤ R ∧ relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
      pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2)
      volume 0 tf
  · rw [← hUint]
    refine intervalIntegral.integral_mono_ae_restrict h0 hG hUss ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t htS ht
    exact sd_pt ζ P N hN hA hν hc A entry γ tf R M t h0 htf ht hR1 (fun e he => hM t ht e he)
      (fun V hV q hq hteq => htS (Set.mem_iUnion₂.2 ⟨V, hV,
        Set.mem_iUnion₂.2 ⟨q, hq, Set.mem_singleton_iff.2 hteq⟩⟩))
  · rw [intervalIntegral.integral_undef hG, ← hUint]
    exact hnn

end ChaosF.Proofs
