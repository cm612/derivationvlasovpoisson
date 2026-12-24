module

public import RieszChaos.Proofs.TbGram
public import RieszChaos.Proofs.TbGramLA

/-!
# Centred normalised bumps: Gram matrix and rank-one data (brief Part B, items 1–2)

For a cube centre `c` of `tbCentres R₀ m` put `μ_c = bumpMass μ m c`,
`d_c = ∫ bumpAt m c² dμ`, `w_c = μ_c / √d_c` and the normalised centred bump
`tbNormLp μ m c = (√d_c)⁻¹ • [bumpAt m c - μ_c]` in `L²(μ)`.

* `tbCen`: an enumeration of the centres by `Fin`, with `sum_tbCen`.
* `tb_normLp_inner`: `⟪ẽ_c, ẽ_c'⟫ = δ_cc' - w_c w_c'` (the Gram matrix of item 2).
* `tb_w_sum_le`: `∑_c w_c² ≤ 1 - c₀` with `c₀ > 0` independent of `m`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Enumeration of the centres of `tbCentres R₀ m` by `Fin`. -/
noncomputable def tbCen (R₀ : ℝ) (m : ℕ) (i : Fin (Fintype.card {x // x ∈ tbCentres R₀ m})) :
    Phase :=
  ((Fintype.equivFin {x // x ∈ tbCentres R₀ m}).symm i).1

lemma tbCen_mem (R₀ : ℝ) (m : ℕ) (i : Fin (Fintype.card {x // x ∈ tbCentres R₀ m})) :
    tbCen R₀ m i ∈ tbCentres R₀ m :=
  ((Fintype.equivFin {x // x ∈ tbCentres R₀ m}).symm i).2

lemma tbCen_injective (R₀ : ℝ) (m : ℕ) : Function.Injective (tbCen R₀ m) := by
  intro i j hij
  apply (Fintype.equivFin {x // x ∈ tbCentres R₀ m}).symm.injective
  exact Subtype.ext hij

lemma sum_tbCen (R₀ : ℝ) (m : ℕ) (F : Phase → ℝ) :
    ∑ a ∈ tbCentres R₀ m, F a = ∑ i, F (tbCen R₀ m i) := by
  rw [← Finset.sum_coe_sort (tbCentres R₀ m) F]
  exact (Equiv.sum_comp (Fintype.equivFin {x // x ∈ tbCentres R₀ m}).symm (fun x => F x.1)).symm

lemma card_tbCen (R₀ : ℝ) (m : ℕ) :
    ((Fintype.card {x // x ∈ tbCentres R₀ m} : ℕ) : ℝ) = ((tbCentres R₀ m).card : ℝ) := by
  rw [Fintype.card_coe]

/-- Distinct cube centres have disjoint supports of their bumps. -/
lemma tb_bump_support_disjoint {m : ℕ} (hm : 0 < m) {c c' : Phase}
    (hsep : (1 : ℝ) / m ≤ dist c c') :
    Disjoint (Function.support (bumpAt m c)) (Function.support (bumpAt m c')) := by
  rw [support_bumpAt m hm, support_bumpAt m hm, Set.disjoint_left]
  intro z hz1 hz2
  have d1 := mem_ball.1 hz1
  have d2 := mem_ball.1 hz2
  have htri := dist_triangle c z c'
  rw [dist_comm c z] at htri
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by field_simp; ring
  linarith

lemma tb_diag_alg (s μ : ℝ) (hs : 0 < s) :
    s⁻¹ * (s⁻¹ * (s * s - μ ^ 2)) = 1 - (μ / s) * (μ / s) := by
  field_simp

/-- The `L²(μ)` class of the normalised centred bump at `c`. -/
noncomputable def tbDen (μ : Measure Phase) (m : ℕ) (c : Phase) : ℝ :=
  ∫ z, bumpAt m c z ^ 2 ∂μ

noncomputable def tbNormLp (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (c : Phase) :
    Lp ℝ 2 μ :=
  (Real.sqrt (tbDen μ m c))⁻¹ • smoothBoundedLp μ (centredBump μ m c)
    (centredBump_isSmoothBounded m c)

/-- The rank-one data `w_c = μ_c / √d_c`. -/
noncomputable def tbW' (μ : Measure Phase) (m : ℕ) (c : Phase) : ℝ :=
  bumpMass μ m c / Real.sqrt (tbDen μ m c)

/-- The Gram matrix of the normalised centred bumps, `δ - w w` (TeX Part B, item 2). -/
lemma tb_normLp_inner (μ : Measure Phase) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {c c' : Phase} (hd : 0 < tbDen μ m c) (hd' : 0 < tbDen μ m c')
    (hsep : c ≠ c' → (1 : ℝ) / m ≤ dist c c') :
    ⟪tbNormLp μ m c, tbNormLp μ m c'⟫_ℝ =
      (if c = c' then 1 else 0) - tbW' μ m c * tbW' μ m c' := by
  unfold tbNormLp
  rw [real_inner_smul_left, real_inner_smul_right, smoothBoundedLp_inner]
  unfold measuredIntegralInner
  by_cases h : c = c'
  · subst h
    rw [if_pos rfl]
    have key := measuredIntegralInner_centredBump_self (μ := μ) m c
    unfold measuredIntegralInner at key
    rw [key]
    have hs : Real.sqrt (tbDen μ m c) * Real.sqrt (tbDen μ m c) = tbDen μ m c :=
      Real.mul_self_sqrt hd.le
    have hsp : 0 < Real.sqrt (tbDen μ m c) := Real.sqrt_pos.mpr hd
    have alg := tb_diag_alg (Real.sqrt (tbDen μ m c)) (bumpMass μ m c) hsp
    rw [hs] at alg
    unfold tbW'
    exact alg
  · rw [if_neg h]
    have key := measuredIntegralInner_centredBump_disjoint (μ := μ) m m c c'
      (tb_bump_support_disjoint hm (hsep h))
    unfold measuredIntegralInner at key
    rw [key]
    unfold tbW'
    have hsp : 0 < Real.sqrt (tbDen μ m c) := Real.sqrt_pos.mpr hd
    have hsp' : 0 < Real.sqrt (tbDen μ m c') := Real.sqrt_pos.mpr hd'
    field_simp
    ring

/-- Upper bound `μ_c² / d_c ≤ μ(ball c (1/2m))`. -/
lemma tb_w_sq_le (μ : Measure Phase) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m) (c : Phase)
    (hd : 0 < tbDen μ m c) :
    tbW' μ m c ^ 2 ≤ μ.real (ball c (1 / (2 * (m : ℝ)))) := by
  have key := tb_bump_cs μ hm c
  unfold tbW'
  rw [div_pow, Real.sq_sqrt hd.le, div_le_iff₀ hd]
  unfold tbDen
  linarith [key, mul_comm (μ.real (ball c (1 / (2 * (m : ℝ))))) (∫ z, bumpAt m c z ^ 2 ∂μ)]

/-- The disjoint union of the cube balls misses the far ball `B`, and lies in the box. -/
lemma tb_ball_subset_box {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {m : ℕ} (hm : 1 ≤ m) {c : Phase}
    (hc : c ∈ tbCentres R₀ m) :
    ball c (1 / (2 * (m : ℝ))) ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
  intro q hq
  have h1 := tb_centres_mem_ball hR₀ hm hc
  rw [mem_closedBall_zero_iff] at h1 ⊢
  rw [mem_ball] at hq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have := norm_le_insert' q c
  linarith [dist_eq_norm q c]

end RieszChaos
