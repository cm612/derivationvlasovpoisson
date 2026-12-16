module

public import CoulombCutoff.Short.S2Log.Score
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S2Log.FieldError

/-!
# The centred form of the derivative (`eq:centred`)

Realises `eq:centred` (rev4 (2.3), R4.2.4), node A.S2.6: `λ̇ = 𝓡 + O(1)` with
`𝓡 = -(1/N) ∑_{i<j} U^{K_ε}_t(z_i, z_j)`.

Lean form (proof: sum by pairs, the centring of `Centring.lean`, and the field error of
`FieldError.lean`; the constant is `C (C₀ + C + C₀)` with `C₀` the constant of `selfField_sub_cutoff_le`): a deterministic statement for *every* configuration `Z` (the paper's "each
projection occurs `N - 1` times and `‖E_t - K_ε * ρ_t‖_∞ ≲ ε²`, `N ε² ≤ 1`"): the right-hand
side of `eq:score`, `-∑ ψ_t(z_i) · ΔF_i`, differs from `Rcal (∇_v log f) ...` by at most `C₁`,
with `C₁` depending only on `ω, c', C` (the bounds of `eq:bounds`).  Sign: `+𝓡`, as in the
paper (the sign differs in Remark 7, Q3).
-/

@[expose] public section

namespace CoulombCutoff

open Finset

/-- Summation by pairs: `∑_i ∑_{j ≠ i} g i j = ∑_{i<j} (g i j + g j i)`. -/
lemma sum_erase_eq_sum_Ioi {N : ℕ} (g : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, g i j = ∑ i, ∑ j ∈ Ioi i, (g i j + g j i) := by
  have h1 : ∀ i : Fin N, ∑ j ∈ univ.erase i, g i j = ∑ j ∈ Ioi i, g i j + ∑ j ∈ Iio i, g i j := by
    intro i
    have : univ.erase i = Ioi i ∪ Iio i := by
      ext j; simp [eq_comm]
    rw [this, sum_union]
    exact Finset.disjoint_left.2 fun j hj hj' => by
      simp only [mem_Ioi, mem_Iio] at hj hj'
      exact absurd (lt_trans hj' hj) (lt_irrefl _)
  have h2 : ∑ i, ∑ j ∈ Iio i, g i j = ∑ i, ∑ j ∈ Ioi i, g j i := by
    refine sum_comm' ?_
    intro x y; simp
  simp_rw [h1, sum_add_distrib, h2]

/-- `N ε² ≤ 1` for `ε = N^{-51/100}`. -/
lemma card_mul_shortCutoff_sq_le {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * shortCutoff N ^ 2 ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold shortCutoff
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  calc (N : ℝ) * (N : ℝ) ^ (-(51 / 100 : ℝ) * ((2 : ℕ) : ℝ)) =
      (N : ℝ) ^ (1 + -(51 / 100 : ℝ) * ((2 : ℕ) : ℝ)) := by
        rw [Real.rpow_add hN0, Real.rpow_one]
    _ ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)

/-- `ε = N^{-51/100} ≤ 1`. -/
lemma shortCutoff_le_one_of_one_le {N : ℕ} (hN : 1 ≤ N) : shortCutoff N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)

/-- `N^{-51/100} > 0`. -/
lemma shortCutoff_pos_of_one_le {N : ℕ} (hN : 1 ≤ N) : 0 < shortCutoff N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact Real.rpow_pos_of_pos hN0 _


/-- rev4 `eq:centred` (R4.2.4; A.S2.6): `|-∑_i ψ_t(z_i) · ΔF_i - 𝓡(t, Z)| ≤ C₁` for every
`Z ∈ Config N`, `N ≥ 2`, when `VPBounds ω f t c' C` holds. -/
theorem score_defect_sub_Rcal_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ c' > 0, ∀ C : ℝ, ∃ C₁ : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ),
      VPBounds ω f t c' C → ∀ N : ℕ, 2 ≤ N → ∀ Z : Config N,
        |-(∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i)) -
            Rcal (score f) ω f N t Z| ≤ C₁ := by
  intro ω hω c' hc' C
  obtain ⟨C₀, hC₀⟩ := selfField_sub_cutoff_le ω hω c' hc' C
  refine ⟨C * max C₀ 0 + C * (C + max C₀ 0), ?_⟩
  intro f t hb N hN Z
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε : 0 < shortCutoff N := shortCutoff_pos_of_one_le hN1
  have hε1 : shortCutoff N ≤ 1 := shortCutoff_le_one_of_one_le hN1
  have hNε := card_mul_shortCutoff_sq_le hN1
  have hC := hb.C_pos
  set ε := shortCutoff N with hεdef
  set K := maxCutoffKernel ω ε with hK
  have hKodd : ∀ x, K (-x) = -K x := by intro x; simp [hK, maxCutoffKernel]
  have hKm : Measurable K := (continuous_maxCutoffKernel_of_pos ω hε).measurable
  have hKb : ∃ CQ : ℝ, ∀ x, ‖K x‖ ≤ CQ := ⟨(ε ^ 2)⁻¹, norm_maxCutoffKernel_le hω hε⟩
  set A : Pos → Pos := fun x => ∫ y, spatialDensity f t y • K (x - y) with hA
  have hpi2 : ∀ w, projSecond (vlasovMeasure f t) (hQ (score f t) K) w =
      inner ℝ (score f t w) (A w.1) := fun w => projSecond_hQ_score hb hc' hKodd hKm hKb w
  have hpi1 : ∀ w, projFirst (vlasovMeasure f t) (hQ (score f t) K) w =
      inner ℝ (score f t w) (A w.1) := fun w =>
    (projFirst_hQ_eq_projSecond _ hKodd w).trans (hpi2 w)
  have hint0 := projFirst_projSecond_hQ_score hb hc' hKodd hKm hKb
  set ψ : Fin N → Pos := fun i => score f t (Z i) with hψ
  set c : Fin N → ℝ := fun i => inner ℝ (ψ i) (A (Z i).1) with hc
  set P : Fin N → Fin N → ℝ := fun i j => inner ℝ (ψ i) (K ((Z i).1 - (Z j).1)) with hP
  have hU : ∀ i j, UQ (vlasovMeasure f t) (score f t) K (Z i) (Z j) =
      (P i j + P j i) - c j - c i := by
    intro i j
    unfold UQ
    rw [hpi1, hpi2, hint0]
    simp only [hQ, hP, hc, hψ, inner_sub_left]
    have : K ((Z j).1 - (Z i).1) = - K ((Z i).1 - (Z j).1) := by
      rw [← hKodd, neg_sub]
    rw [this, inner_neg_right]
    ring
  -- the sums
  have hR : Rcal (score f) ω f N t Z = -(N : ℝ)⁻¹ * ((∑ i, ∑ j ∈ Ioi i, (P i j + P j i)) -
      ∑ i, ∑ j ∈ Ioi i, (c i + c j)) := by
    unfold Rcal
    change -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Ioi i, UQ (vlasovMeasure f t) (score f t) K (Z i) (Z j) = _
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hU]
    ring
  have hS3 : ∑ i, ∑ j ∈ Ioi i, (c i + c j) = ((N : ℝ) - 1) * ∑ i, c i := by
    rw [← sum_erase_eq_sum_Ioi (fun i _ => c i)]
    simp only [sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hN1, Nat.cast_one, mul_sum]
  have hS1 : ∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i) =
      (N : ℝ)⁻¹ * (∑ i, ∑ j ∈ univ.erase i, P i j) -
        ∑ i, inner ℝ (ψ i) (selfField ω f t (Z i).1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [forceDefect, particleForce, inner_sub_right, inner_smul_right, inner_sum, hP, hψ]
    rfl
  have hS2 := sum_erase_eq_sum_Ioi P
  set E : Fin N → Pos := fun i => selfField ω f t (Z i).1 with hE
  have key : -(∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i)) -
      Rcal (score f) ω f N t Z =
      (∑ i, inner ℝ (ψ i) (E i - A (Z i).1)) + (N : ℝ)⁻¹ * ∑ i, c i := by
    rw [hS1, hR, hS3, ← hS2]
    have : ∑ i, inner ℝ (ψ i) (E i - A (Z i).1) = ∑ i, inner ℝ (ψ i) (E i) - ∑ i, c i := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sub_right]
    rw [this]
    field_simp
    ring
  have hM0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hψb : ∀ i, ‖ψ i‖ ≤ C := fun i => hb.norm_score_le _
  have hEA : ∀ i, ‖E i - A (Z i).1‖ ≤ max C₀ 0 * ε ^ 2 := by
    intro i
    refine (hC₀ f t hb ε hε hε1 (Z i).1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hb1 : ∀ i, |inner ℝ (ψ i) (E i - A (Z i).1)| ≤ C * (max C₀ 0 * ε ^ 2) := by
    intro i
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hψb i) (hEA i) (norm_nonneg _) hC.le
  have hb2 : ∀ i, |c i| ≤ C * (C + max C₀ 0) := by
    intro i
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    refine mul_le_mul (hψb i) ?_ (norm_nonneg _) hC.le
    have h1 : ‖A (Z i).1‖ ≤ ‖E i‖ + ‖E i - A (Z i).1‖ := by
      have := norm_sub_le (E i) (E i - A (Z i).1)
      simpa using this
    have h2 : ‖E i‖ ≤ C := hb.field_le _
    have h3 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h4 : max C₀ 0 * ε ^ 2 ≤ max C₀ 0 := mul_le_of_le_one_right hM0 h3
    linarith [hEA i]
  rw [key]
  have hs1 : |∑ i, inner ℝ (ψ i) (E i - A (Z i).1)| ≤ C * max C₀ 0 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun i _ => hb1 i).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (N : ℝ) * (C * (max C₀ 0 * ε ^ 2)) = C * max C₀ 0 * ((N : ℝ) * ε ^ 2) := by ring
      _ ≤ C * max C₀ 0 * 1 := mul_le_mul_of_nonneg_left hNε (by positivity)
      _ = _ := mul_one _
  have hs2 : |(N : ℝ)⁻¹ * ∑ i, c i| ≤ C * (C + max C₀ 0) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have : |∑ i, c i| ≤ N * (C * (C + max C₀ 0)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_card_nsmul _ _ _ fun i _ => hb2 i).trans ?_
      simp
    calc (N : ℝ)⁻¹ * |∑ i, c i| ≤ (N : ℝ)⁻¹ * (N * (C * (C + max C₀ 0))) :=
          mul_le_mul_of_nonneg_left this (inv_pos.2 hNpos).le
      _ = _ := by field_simp
  exact (abs_add_le _ _).trans (add_le_add hs1 hs2)

end CoulombCutoff
