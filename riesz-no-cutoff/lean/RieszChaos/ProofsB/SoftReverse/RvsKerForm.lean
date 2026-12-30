module

public import RieszChaos.ProofsB.SoftReverse.RvsKerOp
public import RieszChaos.ProofsB.SoftReverse.RvsFinR

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

namespace RvsFeat

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

section Form

variable [IsProbabilityMeasure μ]

lemma erase_sum_eq {N : ℕ} (i : Fin N) (g : Fin N → ℝ) :
    ∑ j ∈ univ.erase i, g j = ∑ j, (if i = j then 0 else g j) := by
  rw [← Finset.sum_erase univ (a := i) (f := fun j => if i = j then (0 : ℝ) else g j)
    (by simp)]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [Ne.symm hji]

lemma Kh_centred (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (z : Ω) :
    ∫ w, F.Kh h z w ∂μ = 0 := by
  obtain ⟨C, -, hC⟩ := F.bdd
  have hei : Integrable F.e μ :=
    Integrable.of_bound F.meas.aestronglyMeasurable C (Eventually.of_forall hC)
  have hint : Integrable (fun w => h (F.e w)) μ := h.integrable_comp hei
  calc ∫ w, F.Kh h z w ∂μ = ∫ w, inner ℝ (F.e z) (h (F.e w)) ∂μ := rfl
    _ = inner ℝ (F.e z) (∫ w, h (F.e w) ∂μ) := integral_inner hint (F.e z)
    _ = inner ℝ (F.e z) (h (∫ w, F.e w ∂μ)) := by rw [h.integral_comp_comm hei]
    _ = 0 := by rw [F.mean, map_zero, inner_zero_right]

lemma Kh_symm (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric)
    (z w : Ω) : F.Kh h z w = F.Kh h w z := by
  have hA : ∀ u v : RvsV m, inner ℝ (h u) v = inner ℝ u (h v) := fun u v => hh u v
  show inner ℝ (F.e z) (h (F.e w)) = inner ℝ (F.e w) (h (F.e z))
  rw [← hA, real_inner_comm]

/-- **K6.** Second-moment bound for the particle quadratic form of `h`:
`∫ (½ N⁻¹ Σ_{i≠j} H(Z_i,Z_j) − rvsForm h univ (e ∘ Z))² dμ^N ≤ ε²/2`. -/
theorem rvs_ker_form (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) {H : Ω → Ω → ℝ}
    (hHm : Measurable (fun p : Ω × Ω => H p.1 p.2))
    (hHb : ∃ C : ℝ, ∀ x y, |H x y| ≤ C)
    (hHs : ∀ x y, H x y = H y x)
    (hHc : ∀ x, ∫ y, H x y ∂μ = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∫ p : Ω × Ω, (H p.1 p.2 - F.Kh h p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2)
    {N : ℕ} (hN : 0 < N) :
    ∫ Z : Fin N → Ω,
      ((1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i, H (Z i) (Z j))
        - rvsForm h univ (fun i => F.e (Z i))) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ε ^ 2 / 2 := by
  obtain ⟨CH, hCH⟩ := hHb
  obtain ⟨CK, hCK⟩ := F.Kh_bdd h
  set K : Ω → Ω → ℝ := fun x y => H x y - F.Kh h x y with hK_def
  have hKm : Measurable (fun p : Ω × Ω => K p.1 p.2) := hHm.sub (F.kernel_meas h)
  have hKb : ∃ C : ℝ, ∀ z z' : Ω, |K z z'| ≤ C := by
    refine ⟨CH + CK, fun z z' => ?_⟩
    have h1 := hCH z z'
    have h2 := hCK z z'
    have h3 : |F.Kh h z z'| ≤ CK := by
      rw [← Real.norm_eq_abs]; exact h2
    calc |K z z'| = |H z z' - F.Kh h z z'| := rfl
      _ ≤ |H z z'| + |F.Kh h z z'| := abs_sub _ _
      _ ≤ CH + CK := add_le_add h1 h3
  have hKs : ∀ z w, K z w = K w z := fun z w => by
    show H z w - F.Kh h z w = H w z - F.Kh h w z
    rw [hHs z w, F.Kh_symm h hh z w]
  have hKc : ∀ z, ∫ w, K z w ∂μ = 0 := by
    intro z
    obtain ⟨C, -, hC⟩ := F.bdd
    have hei : Integrable F.e μ :=
      Integrable.of_bound F.meas.aestronglyMeasurable C (Eventually.of_forall hC)
    have hHint : Integrable (fun w => H z w) μ :=
      Integrable.of_bound ((hHm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        CH (Eventually.of_forall fun w => hCH z w)
    have hKint : Integrable (fun w => F.Kh h z w) μ := by
      obtain ⟨C', hC'⟩ := F.Kh_bdd h
      exact Integrable.of_bound ((F.kernel_meas h).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C' (Eventually.of_forall fun w => by simpa using hC' z w)
    show ∫ w, (H z w - F.Kh h z w) ∂μ = 0
    rw [integral_sub hHint hKint, hHc z, F.Kh_centred h z, sub_zero]
  have hS : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have key := rvs_pair_l2 (μ := μ) (N := N) K hKm hKb hKs hKc univ hS
  -- integrability of the squared kernel on μ × μ
  obtain ⟨CK2, hCK2⟩ := hKb
  have hsq_int : Integrable (fun p : Ω × Ω => K p.1 p.2 ^ 2) (μ.prod μ) := by
    refine Integrable.of_bound ((hKm.pow_const 2)).aestronglyMeasurable (CK2 ^ 2)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hCK2 p.1 p.2) 2
    rwa [sq_abs] at this
  have hK2 : ∫ x, ∫ y, K x y ^ 2 ∂μ ∂μ ≤ ε ^ 2 := by
    rw [← integral_prod _ hsq_int]
    exact hε
  -- pointwise identification of the statistic
  have hpt : ∀ Z : Fin N → Ω,
      ((1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i, H (Z i) (Z j))
        - rvsForm h univ (fun i => F.e (Z i)))
      = (1 / 2 : ℝ) * ((univ : Finset (Fin N)).card : ℝ)⁻¹ *
          ∑ i ∈ univ, ∑ j ∈ univ, (if i = j then 0 else K (Z i) (Z j)) := by
    intro Z
    have e1 : ∑ i : Fin N, ∑ j ∈ univ.erase i, H (Z i) (Z j)
        - ∑ i : Fin N, ∑ j ∈ univ.erase i, inner ℝ (F.e (Z i)) (h (F.e (Z j)))
        = ∑ i ∈ univ, ∑ j ∈ univ, (if i = j then 0 else K (Z i) (Z j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib, erase_sum_eq i (fun j => H (Z i) (Z j) -
        inner ℝ (F.e (Z i)) (h (F.e (Z j))))]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij, if_neg hij]
        rfl
    unfold rvsForm
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [← e1]
    ring
  have hfun : ∫ Z : Fin N → Ω,
      ((1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.erase i, H (Z i) (Z j))
        - rvsForm h univ (fun i => F.e (Z i))) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ Z : Fin N → Ω,
      ((1 / 2 : ℝ) * ((univ : Finset (Fin N)).card : ℝ)⁻¹ *
          ∑ i ∈ univ, ∑ j ∈ univ, (if i = j then 0 else K (Z i) (Z j))) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) :=
    integral_congr_ae (Eventually.of_forall fun Z => by dsimp only; rw [hpt Z])
  rw [hfun]
  refine le_trans key ?_
  linarith

end Form

end RvsFeat

end RieszChaos.ProofsB
