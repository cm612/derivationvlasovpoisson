module

public import CoulombCutoff.Long.S4Pair.SecondMomentAux
public import CoulombCutoff.Long.S4Pair.SecondMomentLeafAux2

/-!
# rev3 §4.6: pieces of the leaves of `conditional_second_moment` (B.4.13)

Helpers for the three leaves `secmom_HDh_rows`, `secmom_vel_sq_omission` (`SecondMomentColAux`)
and `second_moment_sums_omission` (`SecondMoment`); no numbered statement is realised here.

* Conditioning on the coordinates outside a label set `J` under `μ^{⊗N}`
  (`smla_lintegral_cond`): for `G`, `φ(Z, ·)` depending only on `(z_i)_{i∉J}`,
  `E[G ∏_{j∈J} φ(Z, z_j)] = E[G ∏_{j∈J} ∫ φ(Z, ·) dμ]` (splitting `μ^{⊗N}` along `J`,
  `measurePreserving_piEquivPiSubtypeProd`, Tonelli, independence of the coordinates in `J`).
* `eq:mgf` conditional on the other labels (`smla_mgf_cond`): with the polynomial majorant
  `e^x ≤ 1 + x + x²` for `x ≤ 1` (positive everywhere, so all restrictions on `z_J` are dropped).
* Bernstein conditional on the other labels (`smla_bernstein_cond`).
* `H_{h^τ}`: supremum, rows, measurability (`smla_hDh_sup`, `smla_hDh_row`, `smla_hDh_measurable`).
* The colour sums (`eq:colours`): two-sided conditional tail (`smla_sum_tail`), Schur
  (`smla_schur`), columns (`smla_col_le`), the tail on an event (`smla_colour_tail`), its
  instances for `(h^τ, d)` and `(g^τ, C)` (`smla_tail_pos`, `smla_tail_vel`), the pair suprema
  (`smla_hg_sup`) and the numerics (`smla_exponents`, `smla_sums_numerics`).

`smla_vel_mean_sq` and `smla_hg_centred` are proved in `SecondMomentLeafAux2` (`smla2_vel_mean_sq`,
`smla2_hg_centred`) from the sorried leaves listed there.

Differs from the paper: the polynomial majorant is `1 + x + x²` (not `1 + x + 2x²`); the colour
sums use `λ = L^{κ/2}`, variance threshold `p L^{-κ}` and supremum threshold `L^{-κ/2}` (the
paper's `p L^{-8κ}`, `L^{-κ}` are stronger than needed).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Conditioning on the labels outside `J` -/

section generic

variable {α : Type*} [MeasurableSpace α]

/-- **Conditional factorisation under `μ^{⊗N}`**: if `G` and `φ(Z, ·)` depend only on the
coordinates of `Z` outside `J`, then `E[G ∏_{j∈J} φ(Z, z_j)] = E[G ∏_{j∈J} ∫ φ(Z, ·) dμ]`. -/
theorem smla_lintegral_cond (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (J : Finset (Fin N)) (G : (Fin N → α) → ℝ≥0∞) (φ : (Fin N → α) → α → ℝ≥0∞)
    (hG : Measurable G) (hφ : Measurable fun q : (Fin N → α) × α => φ q.1 q.2)
    (hGJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ J → Z i = Z' i) → G Z = G Z')
    (hφJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ J → Z i = Z' i) → φ Z = φ Z') :
    ∫⁻ Z, G Z * ∏ j ∈ J, φ Z (Z j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫⁻ Z, G Z * ∏ _j ∈ J, (∫⁻ z, φ Z z ∂μ) ∂(Measure.pi fun _ : Fin N => μ) := by
  classical
  obtain ⟨a⟩ : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) (fun j => j ∈ J) with he
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ J)
  have hmps : MeasurePreserving e.symm ((Measure.pi fun _ : {j // j ∈ J} => μ).prod
      (Measure.pi fun _ : {j // ¬ j ∈ J} => μ)) (Measure.pi fun _ : Fin N => μ) := by
    convert hmp.symm e
  have hsplit : ∀ F : (Fin N → α) → ℝ≥0∞, Measurable F →
      ∫⁻ Z, F Z ∂(Measure.pi fun _ : Fin N => μ) =
        ∫⁻ y, ∫⁻ x, F (e.symm (x, y)) ∂(Measure.pi fun _ : {j // j ∈ J} => μ)
          ∂(Measure.pi fun _ : {j // ¬ j ∈ J} => μ) := by
    intro F hF
    rw [← hmps.lintegral_comp hF]
    exact lintegral_prod_symm (μ := Measure.pi fun _ : {j // j ∈ J} => μ)
      (ν := Measure.pi fun _ : {j // ¬ j ∈ J} => μ) _ (hF.comp e.symm.measurable).aemeasurable
  have hout : ∀ (x : {j // j ∈ J} → α) (y : {j // ¬ j ∈ J} → α), ∀ i, i ∉ J →
      e.symm (x, y) i = e.symm (fun _ => a, y) i := by
    intro x y i hi
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hin : ∀ (x : {j // j ∈ J} → α) (y : {j // ¬ j ∈ J} → α) (j : {j // j ∈ J}),
      e.symm (x, y) j = x j := by
    intro x y j
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have hφZ : ∀ Z : Fin N → α, Measurable (φ Z) := fun Z =>
    hφ.comp (measurable_const.prodMk measurable_id)
  have hF1 : Measurable fun Z : Fin N → α => G Z * ∏ j ∈ J, φ Z (Z j) :=
    hG.mul (Finset.measurable_prod _ fun j _ =>
      hφ.comp (measurable_id.prodMk (measurable_pi_apply j)))
  have hF2 : Measurable fun Z : Fin N → α => G Z * ∏ j ∈ J, (∫⁻ z, φ Z z ∂μ) :=
    hG.mul (Finset.measurable_prod _ fun j _ => Measurable.lintegral_prod_right' (ν := μ) hφ)
  rw [hsplit _ hF1, hsplit _ hF2]
  refine lintegral_congr fun y => ?_
  set Zy := e.symm (fun _ => a, y) with hZy
  have hG' : ∀ x, G (e.symm (x, y)) = G Zy := fun x => hGJ _ _ (hout x y)
  have hφ' : ∀ x, φ (e.symm (x, y)) = φ Zy := fun x => hφJ _ _ (hout x y)
  have hL : ∀ x : {j // j ∈ J} → α,
      G (e.symm (x, y)) * ∏ j ∈ J, φ (e.symm (x, y)) (e.symm (x, y) j) =
        G Zy * ∏ j : {j // j ∈ J}, φ Zy (x j) := by
    intro x
    rw [hG', hφ', ← Finset.prod_coe_sort J]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hin]
  have hR : ∀ x : {j // j ∈ J} → α,
      G (e.symm (x, y)) * ∏ j ∈ J, (∫⁻ z, φ (e.symm (x, y)) z ∂μ) =
        G Zy * ∏ j ∈ J, (∫⁻ z, φ Zy z ∂μ) := by
    intro x
    rw [hG', hφ']
  simp_rw [hL, hR]
  rw [lintegral_const, measure_univ, mul_one]
  have hmprod : Measurable fun x : {j // j ∈ J} → α => ∏ j, φ Zy (x j) :=
    Finset.measurable_prod _ fun j _ => (hφZ Zy).comp (measurable_pi_apply j)
  rw [lintegral_const_mul (G Zy) hmprod]
  congr 1
  have hind : iIndepFun (fun (j : {j // j ∈ J}) (x : {j // j ∈ J} → α) => φ Zy (x j))
      (Measure.pi fun _ : {j // j ∈ J} => μ) :=
    iIndepFun_pi (μ := fun _ : {j // j ∈ J} => μ) (X := fun _ => φ Zy)
      (fun _ => (hφZ Zy).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
    (fun j => (hφZ Zy).comp (measurable_pi_apply j)), ← Finset.prod_coe_sort J]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (measurePreserving_eval (fun _ : {j // j ∈ J} => μ) j).lintegral_comp (hφZ Zy)

/-- `e^x ≤ 1 + x + x²` for `x ≤ 1`. -/
theorem smla_exp_le_poly {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  rcases le_or_gt x 0 with h | h
  · have := bernstein_exp_le_neg x h
    nlinarith [sq_nonneg x]
  · have h1 := bernstein_exp_le_geom x h.le (by linarith)
    have h2 : x ^ 2 / (2 * (1 - x / 3)) ≤ x ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    linarith

/-- `1 + x + x² > 0`. -/
theorem smla_poly_pos (x : ℝ) : 0 < 1 + x + x ^ 2 := by
  nlinarith [sq_nonneg (x + 1 / 2)]

/-- **`eq:mgf` conditional on the labels outside `J`** (rev3 L1428-1434): for
`X_j = Ψ(Z, z_j)`, `j ∈ J`, with `Ψ(Z, ·)` depending only on `(z_i)_{i∉J}`, bounded, and centred,
`P(∑_{j∈J} X_j ≥ s, |J| E|Ψ(Z, ·)|² ≤ v, X_j ≤ b) ≤ exp(-λ s + λ² v)` for `0 ≤ λ`, `λ b ≤ 1`.
Proof: on the event `e^{λ ∑ X_j} ≤ ∏ (1 + λ X_j + λ² X_j²)` (`smla_exp_le_poly`); the polynomial
majorant is positive, so the restrictions on `z_J` are dropped; Markov and the conditional
factorisation `smla_lintegral_cond`, `E(1 + λ X + λ² X²) = 1 + λ² E X² ≤ e^{λ² E X²}`. -/
theorem smla_mgf_cond (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (J : Finset (Fin N))
    (Ψ : (Fin N → α) → α → ℝ) (hΨ : Measurable fun q : (Fin N → α) × α => Ψ q.1 q.2)
    (hΨJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ J → Z i = Z' i) → Ψ Z = Ψ Z')
    (B : (Fin N → α) → ℝ) (hB : ∀ Z z, |Ψ Z z| ≤ B Z) (hcent : ∀ Z, ∫ z, Ψ Z z ∂μ = 0)
    {lam s v b : ℝ} (hlam : 0 ≤ lam) (hb : lam * b ≤ 1) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v ∧ (∀ j ∈ J, Ψ Z (Z j) ≤ b) ∧
          s ≤ ∑ j ∈ J, Ψ Z (Z j)} ≤
      ENNReal.ofReal (Real.exp (-(lam * s) + lam ^ 2 * v)) := by
  classical
  have hΨZ : ∀ Z, Measurable (Ψ Z) := fun Z => hΨ.comp (measurable_const.prodMk measurable_id)
  have hint : ∀ Z, Integrable (Ψ Z) μ := fun Z =>
    Integrable.of_bound (hΨZ Z).aestronglyMeasurable (B Z)
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB Z z)
  have hint2 : ∀ Z, Integrable (fun z => Ψ Z z ^ 2) μ := fun Z =>
    Integrable.of_bound ((hΨZ Z).pow_const 2).aestronglyMeasurable (B Z ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB Z z) 2)
  -- the indicator of the second-moment restriction
  set S : Set (Fin N → α) := {Z | (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v} with hS
  have hm2 : Measurable fun Z : Fin N → α => ∫ z, Ψ Z z ^ 2 ∂μ :=
    ((hΨ.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hSm : MeasurableSet S := measurableSet_le (measurable_const.mul hm2) measurable_const
  set G : (Fin N → α) → ℝ≥0∞ := S.indicator (fun _ => 1) with hGd
  have hG : Measurable G := measurable_const.indicator hSm
  have hGJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ J → Z i = Z' i) → G Z = G Z' := by
    intro Z Z' h
    simp only [hGd, hS, Set.indicator, Set.mem_ofPred_eq, hΨJ Z Z' h]
  set φ : (Fin N → α) → α → ℝ≥0∞ := fun Z z =>
    ENNReal.ofReal (1 + lam * Ψ Z z + (lam * Ψ Z z) ^ 2) with hφd
  have hφ : Measurable fun q : (Fin N → α) × α => φ q.1 q.2 := by
    simp only [hφd]
    exact ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_const.mul hΨ)).add
      ((measurable_const.mul hΨ).pow_const 2))
  have hφJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ J → Z i = Z' i) → φ Z = φ Z' := by
    intro Z Z' h
    simp only [hφd, hΨJ Z Z' h]
  have hFm : Measurable fun Z : Fin N → α => G Z * ∏ j ∈ J, φ Z (Z j) :=
    hG.mul (Finset.measurable_prod _ fun j _ =>
      hφ.comp (measurable_id.prodMk (measurable_pi_apply j)))
  -- the event is inside a superlevel set of `G ∏ φ`
  have hsub : {Z | (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v ∧ (∀ j ∈ J, Ψ Z (Z j) ≤ b) ∧
      s ≤ ∑ j ∈ J, Ψ Z (Z j)} ⊆
      {Z | ENNReal.ofReal (Real.exp (lam * s)) ≤ G Z * ∏ j ∈ J, φ Z (Z j)} := by
    intro Z ⟨h1, h2, h3⟩
    have hGZ : G Z = 1 := by simp only [hGd]; exact Set.indicator_of_mem h1 _
    simp only [Set.mem_ofPred_eq, hGZ, one_mul, hφd]
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (smla_poly_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (lam * s) ≤ Real.exp (∑ j ∈ J, lam * Ψ Z (Z j)) := by
          rw [← Finset.mul_sum]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hlam)
      _ = ∏ j ∈ J, Real.exp (lam * Ψ Z (Z j)) := Real.exp_sum _ _
      _ ≤ ∏ j ∈ J, (1 + lam * Ψ Z (Z j) + (lam * Ψ Z (Z j)) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
          exact smla_exp_le_poly ((mul_le_mul_of_nonneg_left (h2 j hj) hlam).trans hb)
  -- the integral
  have hfac := smla_lintegral_cond μ J G φ hG hφ hGJ hφJ
  have hone : ∀ Z, Z ∈ S → ∫⁻ z, φ Z z ∂μ ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * ∫ z, Ψ Z z ^ 2 ∂μ)) := by
    intro Z _
    have hA : Integrable (fun z => 1 + lam * Ψ Z z) μ :=
      (integrable_const 1).add ((hint Z).const_mul lam)
    have hB2 : Integrable (fun z => lam ^ 2 * Ψ Z z ^ 2) μ := (hint2 Z).const_mul (lam ^ 2)
    have hi : Integrable (fun z => 1 + lam * Ψ Z z + (lam * Ψ Z z) ^ 2) μ :=
      (hA.add hB2).congr (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
    simp only [hφd]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun z => (smla_poly_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : ∫ z, (1 + lam * Ψ Z z + (lam * Ψ Z z) ^ 2) ∂μ =
        1 + lam ^ 2 * ∫ z, Ψ Z z ^ 2 ∂μ := by
      have e2 : (fun z => 1 + lam * Ψ Z z + (lam * Ψ Z z) ^ 2) =
          fun z => (1 + lam * Ψ Z z) + lam ^ 2 * Ψ Z z ^ 2 := by funext z; ring
      have hC : Integrable (fun z => lam * Ψ Z z) μ := (hint Z).const_mul lam
      rw [e2, integral_add hA hB2, integral_add (integrable_const 1) hC,
        integral_const_mul, integral_const_mul, hcent Z]
      simp
    rw [e1]
    linarith [Real.add_one_le_exp (lam ^ 2 * ∫ z, Ψ Z z ^ 2 ∂μ)]
  have hbound : ∀ Z, G Z * ∏ j ∈ J, (∫⁻ z, φ Z z ∂μ) ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * v)) := by
    intro Z
    by_cases hZ : Z ∈ S
    · have hGZ : G Z = 1 := by simp only [hGd]; exact Set.indicator_of_mem hZ _
      rw [hGZ, one_mul]
      calc ∏ j ∈ J, (∫⁻ z, φ Z z ∂μ)
          ≤ ∏ _j ∈ J, ENNReal.ofReal (Real.exp (lam ^ 2 * ∫ z, Ψ Z z ^ 2 ∂μ)) :=
            Finset.prod_le_prod fun j _ => hone Z hZ
        _ = ENNReal.ofReal (Real.exp ((J.card : ℝ) * (lam ^ 2 * ∫ z, Ψ Z z ^ 2 ∂μ))) := by
            rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
              ← Real.exp_natCast_mul]
        _ ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * v)) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have := mul_le_mul_of_nonneg_left (show (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v from hZ)
              (sq_nonneg lam)
            nlinarith
    · have hGZ : G Z = 0 := by simp only [hGd]; exact Set.indicator_of_notMem hZ _
      rw [hGZ, zero_mul]
      exact zero_le
  have hlint : ∫⁻ Z, G Z * ∏ j ∈ J, φ Z (Z j) ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * v)) := by
    rw [hfac]
    refine (lintegral_mono fun Z => hbound Z).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hε0 : ENNReal.ofReal (Real.exp (lam * s)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hFm.aemeasurable hε0
    ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hlint _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq (by ring)))

/-- **Bernstein conditional on the labels outside `I`** (rev3 L1399-1401): for
`F(Z, ·) ∈ [0, b]` depending only on `(z_k)_{k∉I}`,
`P(∑_{i∈I} F(Z, z_i) ≥ 2(|I| ∫ F(Z, ·) dμ + t b)) ≤ e^{-t}`.  Proof: Chernoff at `1/b`, the
conditional factorisation `smla_lintegral_cond` and `E e^{X/b} ≤ e^{(e-1) E X/b}`
(`bernstein_mgf_le_of_nonneg`). -/
theorem smla_bernstein_cond (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    (I : Finset (Fin N)) (F : (Fin N → α) → α → ℝ)
    (hF : Measurable fun q : (Fin N → α) × α => F q.1 q.2)
    (hFI : ∀ Z Z' : Fin N → α, (∀ i, i ∉ I → Z i = Z' i) → F Z = F Z')
    {b : ℝ} (hb : 0 < b) (hF0 : ∀ Z z, F Z z ∈ Set.Icc (0 : ℝ) b) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | 2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + t * b) ≤ ∑ i ∈ I, F Z (Z i)} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  classical
  have hFZ : ∀ Z, Measurable (F Z) := fun Z => hF.comp (measurable_const.prodMk measurable_id)
  have hE0 : ∀ Z, 0 ≤ ∫ z, F Z z ∂μ := fun Z =>
    integral_nonneg fun z => (hF0 Z z).1
  have hmE : Measurable fun Z : Fin N → α => ∫ z, F Z z ∂μ :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  set G : (Fin N → α) → ℝ≥0∞ := fun Z =>
    ENNReal.ofReal (Real.exp (-(1 / b * (2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + t * b))))) with hGd
  have hG : Measurable G := by
    simp only [hGd]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_const.mul ((measurable_const.mul hmE).add
        measurable_const))).neg))
  have hGJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ I → Z i = Z' i) → G Z = G Z' := by
    intro Z Z' h
    simp only [hGd, hFI Z Z' h]
  set φ : (Fin N → α) → α → ℝ≥0∞ := fun Z z => ENNReal.ofReal (Real.exp (1 / b * F Z z))
    with hφd
  have hφ : Measurable fun q : (Fin N → α) × α => φ q.1 q.2 := by
    simp only [hφd]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hF))
  have hφJ : ∀ Z Z' : Fin N → α, (∀ i, i ∉ I → Z i = Z' i) → φ Z = φ Z' := by
    intro Z Z' h
    simp only [hφd, hFI Z Z' h]
  have hFm : Measurable fun Z : Fin N → α => G Z * ∏ i ∈ I, φ Z (Z i) :=
    hG.mul (Finset.measurable_prod _ fun j _ =>
      hφ.comp (measurable_id.prodMk (measurable_pi_apply j)))
  have hsub : {Z | 2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + t * b) ≤ ∑ i ∈ I, F Z (Z i)} ⊆
      {Z | 1 ≤ G Z * ∏ i ∈ I, φ Z (Z i)} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq, hGd, hφd] at hZ ⊢
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add,
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.one_le_exp_iff, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left hZ (by positivity : (0 : ℝ) ≤ 1 / b)
    linarith
  have hfac := smla_lintegral_cond μ I G φ hG hφ hGJ hφJ
  have hone : ∀ Z, ∫⁻ z, φ Z z ∂μ ≤
      ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) / b * ∫ z, F Z z ∂μ)) := by
    intro Z
    have hi : Integrable (fun z => Real.exp (1 / b * F Z z)) μ :=
      Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul (hFZ Z))).aestronglyMeasurable
        (Real.exp 1) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.2 ?_
          rw [one_div, inv_mul_le_iff₀ hb, mul_one]
          exact (hF0 Z z).2)
    simp only [hφd]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (bernstein_mgf_le_of_nonneg μ (F Z) b hb (hFZ Z)
      (Filter.Eventually.of_forall (hF0 Z)))
  have hbound : ∀ Z, G Z * ∏ i ∈ I, (∫⁻ z, φ Z z ∂μ) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro Z
    calc G Z * ∏ i ∈ I, (∫⁻ z, φ Z z ∂μ)
        ≤ G Z * ∏ _i ∈ I, ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) / b * ∫ z, F Z z ∂μ)) :=
          by gcongr with i; exact hone Z
      _ = ENNReal.ofReal (Real.exp (-(1 / b * (2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + t * b))) +
            (I.card : ℝ) * ((Real.exp 1 - 1) / b * ∫ z, F Z z ∂μ))) := by
          rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, hGd,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp (-t)) := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
          have hc : 0 ≤ (I.card : ℝ) * ∫ z, F Z z ∂μ := mul_nonneg (Nat.cast_nonneg _) (hE0 Z)
          have h1 : 1 / b * (2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + t * b)) =
              2 / b * ((I.card : ℝ) * ∫ z, F Z z ∂μ) + 2 * t := by
            field_simp
          have h2 : (I.card : ℝ) * ((Real.exp 1 - 1) / b * ∫ z, F Z z ∂μ) =
              (Real.exp 1 - 1) / b * ((I.card : ℝ) * ∫ z, F Z z ∂μ) := by ring
          rw [h1, h2]
          have h3 : (Real.exp 1 - 1) / b ≤ 2 / b := div_le_div_of_nonneg_right he hb.le
          have h4 := mul_le_mul_of_nonneg_right h3 hc
          linarith
  have hlint : ∫⁻ Z, G Z * ∏ i ∈ I, φ Z (Z i) ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (Real.exp (-t)) := by
    rw [hfac]
    refine (lintegral_mono fun Z => hbound Z).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hM := mul_meas_ge_le_lintegral₀ (μ := Measure.pi fun _ : Fin N => μ) hFm.aemeasurable 1
  rw [one_mul] at hM
  exact (measure_mono hsub).trans (hM.trans hlint)

end generic

/-! ### Numerics -/

/-- `log N ≤ p` for `N` large (`log N ≤ 1 + log² N ≼ L^{a/2}`, `p = L^a`). -/
theorem smla_log_le_pLong {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Real.log N ≤ pLong β κ N := by
  have ha : 0 < aExp β κ := by
    have := (aZero_bounds hβ).1; unfold aExp; linarith
  obtain ⟨Cl, hCl0, hCl⟩ := log_sq_le_lScale (σ := aExp β κ / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow (1 + Cl) (by positivity : 0 < aExp β κ / 2)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  have hδ1 : 1 ≤ lScale N ^ (aExp β κ / 2) := Real.one_le_rpow hL1 (by positivity)
  have h1 := hCl N hN1
  have h2 := hN₁ N (le_of_max_le_left hN)
  have hsq : lScale N ^ (aExp β κ / 2) * lScale N ^ (aExp β κ / 2) = pLong β κ N := by
    rw [← Real.rpow_add hL0, pLong]; ring_nf
  have h3 : Real.log N ≤ 1 + Real.log N ^ 2 := by nlinarith [sq_nonneg (Real.log N - 1 / 2)]
  rw [← hsq]
  nlinarith

/-- **Numerics of the velocity Bernstein step** (rev3 L1399-1401, `1 + a + 2κ < e`):
`p L^{κ/8} L ≤ L^σ/m` (`a ≤ 53/10 + 10κ`, `e ≥ 21/2 + 12κ`). -/
theorem smla_vel_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) :
    pLong β κ N * lScale N ^ (κ / 8) * lScale N ≤ lScale N ^ σ / mLong β κ N := by
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hL0 : 0 < lScale N := by linarith
  have ha := (aZero_bounds hβ).2
  have he : (21 + 3 * yExp β) / 2 ≤ eZero β := le_max_right _ _
  have hy : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
  have hlhs : pLong β κ N * lScale N ^ (κ / 8) * lScale N =
      lScale N ^ (aExp β κ + κ / 8 + 1) := by
    rw [pLong, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have hrhs : lScale N ^ σ / mLong β κ N = lScale N ^ (σ + eExp β κ) := by
    rw [mLong, Real.rpow_add hL0, Real.rpow_neg hL0.le, div_inv_eq_mul]
  rw [hlhs, hrhs]
  refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
  unfold aExp eExp
  linarith

/-- `2 e^{-2x} ≤ e^{-x}` for `x ≥ 1`. -/
theorem smla_two_exp_le {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.exp (-(2 * x)) ≤ Real.exp (-x) := by
  have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 2 * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp x
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [h1]
  have := Real.exp_pos (-x)
  nlinarith

/-! ### The velocity coefficients: the mean square of `a` (leaf) -/

/-- **Mean square of the velocity coefficient field for a fixed `K'`** (leaf; rev3 L1384-1399):
for `a(z) = ∑_{k∈K'} C(z, z_k)` (`C = cPairLong`), `N ∫ |a|² dμ_t ≤ C L^σ/m` outside an exception
of probability `≤ e^{-2 p L^{κ/8}}`.
Informal proof: let `D_1(z, y) = N C(z, y) - N ∫ C(z, y') dμ(y')` (centred in `y`).  The
subtracted mean is `O(L^σ m)`: `∫ (K_ε - K^m)(x - y) ρ_t(y) dy = E_t(x) - ∫ K^m(x - y) ρ_t(y) dy`
up to the field comparison of `g_t` with `f_t` (`|∫ K^m(x - ·) ρ| ≼ m`, `K^m` supported in
`B_{2m}` with `|K^m| ≼ |x|^{-2}`), `(N/(N-1) - 1) E_t = O(1/N)`, and `N ∫ A(z, y) dμ(y) = O(m)` by
`eq:bj` for `A` and the transport identity.  The row `L¹` norm of `D_1` is bounded and its squared
row norm `≼ 1/m` (`eq:bj` for `A`, direct integration of `|K_ε - K^m|² ≼ |x|^{-4}` over
`|x| ≥ m` for `Y`).  So `H_1(y, y') = ∫ D_1(z, y)·D_1(z, y') dμ(z)` is symmetric, separately
centred, with bounded row `L¹`, row `L²` norm `≼ 1/m^{1/2}` and supremum `≼ 1/m`; its operator
norm is bounded (Schur).  Then
`N ∫ |a|² dμ ≤ 2 N (C L^σ m)² + (2/N) ∑_{k,l∈K'} H_1(z_k, z_l)`, the diagonal is
`≤ (2/N) |K'| sup H_1 ≼ 1/m`, `N m³ ≪ 1` gives `N m² ≪ 1/m`, and the off-diagonal U-statistic is
`≼ 1/m` outside `e^{-q}`, `q = L^{a+2κ} ≥ 2 p L^{κ/8}`, by `eq:glz` (`glz_tail_exp`, with the
labels of `K'` reindexed by `Fin |K'|`).  Risk H (the field comparison, the kernel bounds of `H_1`,
`eq:glz` on the sub-family `K'`). -/
theorem smla_vel_mean_sq :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ K' : Finset (Fin N),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K',
              PairEnv.cPairLong ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z
                (Z k)‖ₑ ^ 2 ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
            ENNReal.ofReal (C * lScale N ^ σ / mLong β κ N)} ≤
        ENNReal.ofReal (Real.exp (-(2 * (pLong β κ N * lScale N ^ (κ / 8))))) :=
  smla2_vel_mean_sq

/-! ### `H_{h^τ}`: supremum, row integral, measurability -/

/-- The two orientations of a row `L¹` bound, as lower integrals. -/
theorem smla_rows_of_rowNormQ {μ : Measure Phase} {F : Phase → Phase → Pos} {N : ℕ} {R : ℝ}
    (h : ENNReal.ofReal N * rowNormQ 1 μ (fun z z' => ‖F z z'‖) ≤ ENNReal.ofReal R) :
    (∀ y, ENNReal.ofReal N * ∫⁻ z, ‖F y z‖ₑ ∂μ ≤ ENNReal.ofReal R) ∧
      (∀ z, ENNReal.ofReal N * ∫⁻ y, ‖F y z‖ₑ ∂μ ≤ ENNReal.ofReal R) := by
  refine ⟨fun y => le_trans ?_ h, fun z => le_trans ?_ h⟩
  · gcongr
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_iSup (fun z => eLpNorm (fun z' => ‖F z z'‖) 1 μ) y)
    refine le_trans (le_of_eq ?_) (lintegral_enorm_le_eLpNorm_one _ _)
    exact lintegral_congr fun z => (eNorm_norm _).symm
  · gcongr
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_iSup (fun z' => eLpNorm (fun z => ‖F z z'‖) 1 μ) z)
    refine le_trans (le_of_eq ?_) (lintegral_enorm_le_eLpNorm_one _ _)
    exact lintegral_congr fun y => (eNorm_norm _).symm

/-- **Supremum of `H_{h^τ}`** (rev3 L1408-1409: "the suprema are `≼ τ M`"):
`N ∫ |h^τ(y, z)| |h^τ(y', z)| dμ_t(z) ≤ sup |h^τ| · N ∫ |h^τ(y', ·)| dμ_t`, with
`|h^τ| ≼ M H + τ/N ≤ 2M` (`active_pair_h`, `H ≤ 1`, `τ ≤ 1 ≤ M`) and `N ‖h^τ‖_{row,1} ≼ τ`
(`rowg_bound`, `l = τ`).  (The expression is `PairEnv.HDh` of `SecondMomentColAux`.) -/
theorem smla_hDh_sup : PairDet fun N σ C e t =>
    ∀ y y' : Phase, (N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N (tauLong e.β e.κ N) t y z‖ₑ *
        ‖e.hP N (tauLong e.β e.κ N) t y' z‖ₑ ∂(e.mu t) ≤
      ENNReal.ofReal (C * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Ch, Nh, hh⟩ := active_pair_h ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos (σ / 2)
    (by positivity)
  obtain ⟨Cr, Nr, hr⟩ := rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  refine ⟨2 * |Ch| * Cr, max (max Nh Nr) 1, fun f φ N Kε ob hS hN t ht y y' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNh, hNr⟩, hN1⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτ
  set M := MLong β N with hM
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hτ1 : τ ≤ 1 := pg_tau_le_one hD.β_mem hD.κ_mem.1 hN1
  have hM1 : 1 ≤ M := pg_one_le_MLong hD.β_mem.1 hN1
  have hL0 : 0 < lScale N := lScale_pos' hN1
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set S : ℝ := 2 * |Ch| * lScale N ^ (σ / 2) * M with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hhS : ∀ z, ‖e.hP N τ t y z‖ ≤ S := by
    intro z
    have h := hh f φ N Kε ob hS hNh t ht y z |Ch| (le_abs_self _)
    have hH := e.Hvis_le_one hN1 t y z
    have hH0 := e.Hvis_nonneg hN1 t y z
    have h1 : M * e.Hvis N t y z + τ / N ≤ 2 * M := by
      have ha : M * e.Hvis N t y z ≤ M := by nlinarith
      have hb : τ / N ≤ M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hL : 0 ≤ |Ch| * lScale N ^ (σ / 2) := by positivity
    calc ‖e.hP N τ t y z‖ ≤ ‖e.hP N τ t y z‖ + ‖e.hP N τ t z y‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ |Ch| * lScale N ^ (σ / 2) * (M * e.Hvis N t y z + τ / N) := h
      _ ≤ |Ch| * lScale N ^ (σ / 2) * (2 * M) := mul_le_mul_of_nonneg_left h1 hL
      _ = S := by rw [hSdef]; ring
  obtain ⟨-, h2, -⟩ := hr f φ N Kε ob hS hNr t ht τ (Or.inr rfl)
  have hrow := (smla_rows_of_rowNormQ h2).1 y'
  have hL2 : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hL0]; ring_nf
  calc (N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N τ t y z‖ₑ * ‖e.hP N τ t y' z‖ₑ ∂(e.mu t)
      ≤ (N : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal S * ‖e.hP N τ t y' z‖ₑ ∂(e.mu t) := by
        gcongr with z
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hhS z)
    _ = ENNReal.ofReal S * (ENNReal.ofReal N * ∫⁻ z, ‖e.hP N τ t y' z‖ₑ ∂(e.mu t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal (Cr * lScale N ^ (σ / 2) * τ) := by gcongr
    _ = ENNReal.ofReal (2 * |Ch| * Cr * lScale N ^ σ * (τ * M)) := by
        rw [← ENNReal.ofReal_mul hS0, hSdef, ← hL2]
        ring_nf

/-- **Row integral of `H_{h^τ}`** (rev3 L1408-1410: "the row integrals multiplied by `N` are
`≼ τ²`"): by Tonelli, `N ∫ H_{h^τ}(y, y') dμ_t(y') = ∫ N |h^τ(y, z)| (N ∫ |h^τ(y', z)| dμ_t(y'))
dμ_t(z)`, both factors `≤ N ‖h^τ‖_{row,1} ≼ τ` (`rowg_bound`, `l = τ`, both orientations), as
`hDg_row_long`. -/
theorem smla_hDh_row : PairDet fun N σ C e t =>
    ∀ y : Phase, ENNReal.ofReal N * ∫⁻ y', (N : ℝ≥0∞) * ∫⁻ z,
        ‖e.hP N (tauLong e.β e.κ N) t y z‖ₑ * ‖e.hP N (tauLong e.β e.κ N) t y' z‖ₑ ∂(e.mu t)
        ∂(e.mu t) ≤
      ENNReal.ofReal (C * lScale N ^ σ * tauLong e.β e.κ N ^ 2) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cr, Nr, hr⟩ := rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  refine ⟨|Cr| * |Cr|, max Nr 1, fun f φ N Kε ob hS hN t ht y => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNr, hN1⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτ
  have hL0 : 0 < lScale N := lScale_pos' hN1
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hmeas : Measurable (fun p : Phase × Phase => e.hP N τ t p.1 p.2) :=
    clr_hP_measurable hD hS ht
  obtain ⟨-, h2, -⟩ := hr f φ N Kε ob hS hNr t ht τ (Or.inr rfl)
  set R : ℝ := |Cr| * lScale N ^ (σ / 2) * τ with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have h2' : ENNReal.ofReal N * rowNormQ 1 (e.mu t) (fun z z' => ‖e.hP N τ t z z'‖) ≤
      ENNReal.ofReal R :=
    h2.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ lScale N ^ (σ / 2) * τ := by positivity
      rw [hR]; nlinarith [le_abs_self Cr]))
  obtain ⟨hrow1, hrow2⟩ := smla_rows_of_rowNormQ h2'
  have hG : Measurable (fun p : Phase × Phase => ‖e.hP N τ t p.1 p.2‖ₑ) := hmeas.eNorm
  have hsf : SFinite (e.mu t) := PairEnv.mu_sfinite e t
  have hswap := tonelli_row_aux (e.mu t) (fun a b => ‖e.hP N τ t a b‖ₑ) hG y
  have hNn : ENNReal.ofReal N = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N), hswap]
  have h3 : (N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N τ t y z‖ₑ * ∫⁻ y', ‖e.hP N τ t y' z‖ₑ ∂(e.mu t)
      ∂(e.mu t) ≤ (∫⁻ z, ‖e.hP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    calc (N : ℝ≥0∞) * (‖e.hP N τ t y z‖ₑ * ∫⁻ y', ‖e.hP N τ t y' z‖ₑ ∂(e.mu t))
        = ‖e.hP N τ t y z‖ₑ * ((N : ℝ≥0∞) * ∫⁻ y', ‖e.hP N τ t y' z‖ₑ ∂(e.mu t)) := by ring
      _ ≤ _ := by gcongr; rw [← hNn]; exact hrow2 z
  calc ENNReal.ofReal N * ((N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N τ t y z‖ₑ *
        ∫⁻ y', ‖e.hP N τ t y' z‖ₑ ∂(e.mu t) ∂(e.mu t))
      ≤ ENNReal.ofReal N * ((∫⁻ z, ‖e.hP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R) := by
        gcongr
    _ = (ENNReal.ofReal N * ∫⁻ z, ‖e.hP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R := by ring
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal R := by gcongr; exact hrow1 y
    _ = ENNReal.ofReal (|Cr| * |Cr| * lScale N ^ σ * τ ^ 2) := by
        rw [← ENNReal.ofReal_mul hR0]
        congr 1
        have hL2 : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
          rw [← Real.rpow_add hL0]; ring_nf
        rw [hR, ← hL2]
        ring

/-- `(y, y') ↦ H_{h^τ}(y, y')` is measurable at a fixed `t ∈ [0, T]` (Tonelli,
`Measurable.lintegral_prod_right'`, and `clr_hP_measurable`). -/
theorem smla_hDh_measurable {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable fun p : Phase × Phase =>
      (N : ℝ≥0∞) * ∫⁻ z, ‖(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ :
          PairEnv).hP N (tauLong β κ N) t p.1 z‖ₑ *
        ‖(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ :
          PairEnv).hP N (tauLong β κ N) t p.2 z‖ₑ
        ∂((⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).mu t) := by
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hsf : SFinite (e.mu t) := PairEnv.mu_sfinite e t
  have hm := clr_hP_measurable hD hS ht
  refine Measurable.const_mul ?_ _
  refine Measurable.lintegral_prod_right' (ν := e.mu t)
    (f := fun q : (Phase × Phase) × Phase =>
      ‖e.hP N (tauLong β κ N) t q.1.1 q.2‖ₑ * ‖e.hP N (tauLong β κ N) t q.1.2 q.2‖ₑ) ?_
  exact (hm.comp (measurable_fst.fst.prodMk measurable_snd)).eNorm.mul
    (hm.comp (measurable_fst.snd.prodMk measurable_snd)).eNorm

/-! ### The colour sums: generic pieces -/

/-- **Two-sided conditional `eq:mgf` for a colour sum** (rev3 L1405-1434): for disjoint `I, J`,
a bounded centred measurable `D`, coefficients `a(Z)_i` (`i ∈ I`) depending only on the labels
outside `J`, and `X_j = ∑_{i∈I} D(z_i, z_j)·a_i`, the event `|∑_{j∈J} X_j| ≥ s`,
`|J| E|X|² ≤ v`, `|X_j| ≤ b` has probability `≤ 2 exp(-λ s + λ² v)` (`smla_mgf_cond` for `±X`). -/
theorem smla_sum_tail (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (I J : Finset (Fin N)) (hIJ : Disjoint I J) (D : Phase → Phase → Pos)
    (hDm : Measurable fun q : Phase × Phase => D q.1 q.2) {S : ℝ} (hS : ∀ y z, ‖D y z‖ ≤ S)
    (hc : ∀ y, ∫ z, D y z ∂μ = 0) (a : Config N → Fin N → Pos)
    (ham : ∀ i, Measurable fun Z : Config N => a Z i)
    (haJ : ∀ Z Z' : Config N, (∀ i, i ∉ J → Z i = Z' i) → ∀ i ∈ I, a Z i = a Z' i)
    {lam s v b : ℝ} (hlam : 0 ≤ lam) (hb : lam * b ≤ 1) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | (J.card : ℝ) * ∫ z, (∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i)) ^ 2 ∂μ ≤ v ∧
          (∀ j ∈ J, |∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (a Z i)| ≤ b) ∧
          s ≤ |∑ j ∈ J, ∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (a Z i)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam * s) + lam ^ 2 * v)) := by
  classical
  set Ψ : Config N → Phase → ℝ := fun Z z => ∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i) with hΨd
  have hDz : ∀ y, Measurable (D y) := fun y => by
    have h1 : Measurable fun z : Phase => ((y, z) : Phase × Phase) :=
      measurable_const.prodMk measurable_id
    have h2 := hDm.comp h1
    exact h2
  have hΨ : Measurable fun q : Config N × Phase => Ψ q.1 q.2 := by
    refine Finset.measurable_sum I fun i _ => ?_
    have h1 : Measurable fun q : Config N × Phase => ((q.1 i, q.2) : Phase × Phase) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have h2 := hDm.comp h1
    have h3 : Measurable fun q : Config N × Phase => a q.1 i := (ham i).comp measurable_fst
    exact h2.inner h3
  have hΨJ : ∀ Z Z' : Config N, (∀ i, i ∉ J → Z i = Z' i) → Ψ Z = Ψ Z' := by
    intro Z Z' h
    funext z
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.disjoint_left.1 hIJ hi), haJ Z Z' h i hi]
  set B : Config N → ℝ := fun Z => S * ∑ i ∈ I, ‖a Z i‖ with hBd
  have hB : ∀ Z z, |Ψ Z z| ≤ B Z := by
    intro Z z
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    show _ ≤ S * ∑ i ∈ I, ‖a Z i‖
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hS _ _) (norm_nonneg _)
  have hcent : ∀ Z, ∫ z, Ψ Z z ∂μ = 0 := by
    intro Z
    have hint : ∀ i ∈ I, Integrable (fun z => inner ℝ (D (Z i) z) (a Z i)) μ := by
      intro i _
      have hDi : Integrable (D (Z i)) μ :=
        Integrable.of_bound (hDz (Z i)).aestronglyMeasurable S
          (Filter.Eventually.of_forall fun z => hS _ _)
      have := (integral_inner (𝕜 := ℝ) hDi (a Z i))
      exact (hDi.const_inner (𝕜 := ℝ) (a Z i)).congr
        (Filter.Eventually.of_forall fun z => real_inner_comm _ _)
    simp only [hΨd]
    rw [integral_finsetSum I hint]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hDi : Integrable (D (Z i)) μ :=
      Integrable.of_bound (hDz (Z i)).aestronglyMeasurable S
        (Filter.Eventually.of_forall fun z => hS _ _)
    simp_rw [real_inner_comm (a Z i)]
    rw [integral_inner hDi, hc, inner_zero_right]
  -- the two signs
  have Hp := smla_mgf_cond μ J Ψ hΨ hΨJ B hB hcent (s := s) (v := v) hlam hb
  have hΨn : Measurable fun q : Config N × Phase => (fun Z z => -Ψ Z z) q.1 q.2 := hΨ.neg
  have Hn := smla_mgf_cond μ J (fun Z z => -Ψ Z z) hΨn
    (fun Z Z' h => by simp only [hΨJ Z Z' h]) B (fun Z z => by rw [abs_neg]; exact hB Z z)
    (fun Z => by rw [integral_neg, hcent, neg_zero]) (s := s) (v := v) hlam hb
  have hsub : {Z : Config N | (J.card : ℝ) * ∫ z, (∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i)) ^ 2 ∂μ ≤ v ∧
      (∀ j ∈ J, |∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (a Z i)| ≤ b) ∧
      s ≤ |∑ j ∈ J, ∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (a Z i)|} ⊆
      {Z | (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v ∧ (∀ j ∈ J, Ψ Z (Z j) ≤ b) ∧
          s ≤ ∑ j ∈ J, Ψ Z (Z j)} ∪
        {Z | (J.card : ℝ) * ∫ z, (-Ψ Z z) ^ 2 ∂μ ≤ v ∧ (∀ j ∈ J, -Ψ Z (Z j) ≤ b) ∧
          s ≤ ∑ j ∈ J, -Ψ Z (Z j)} := by
    rintro Z ⟨h1, h2, h3⟩
    have h1' : (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂μ ≤ v := h1
    have h1n : (J.card : ℝ) * ∫ z, (-Ψ Z z) ^ 2 ∂μ ≤ v := by simpa only [neg_sq] using h1'
    rcases le_abs'.1 h3 with h | h
    · right
      refine ⟨h1n, fun j hj => (neg_le_abs _).trans (h2 j hj), ?_⟩
      rw [Finset.sum_neg_distrib]; linarith
    · left
      exact ⟨h1', fun j hj => (le_abs_self _).trans (h2 j hj), h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add Hp Hn).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- **Schur's bound for the second moment of a colour sum** (rev3 L1414-1418):
`N ∫ |∑_{i∈I} D_i·a_i|² dμ ≤ max_{i∈I} ∑_{i'∈I} H_D(i, i') · ∑_{i∈I} |a_i|²`, with
`H_D(i, i') = N ∫ |D_i| |D_{i'}| dμ` (`|a_i||a_{i'}| ≤ (|a_i|² + |a_{i'}|²)/2`, `H_D` symmetric). -/
theorem smla_schur {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (I : Finset ι) (D : ι → α → Pos) (hD : ∀ i, Measurable (D i)) {S : ℝ}
    (hS : ∀ i z, ‖D i z‖ ≤ S) (a : ι → Pos) {Nr R : ℝ} (hNr : 0 ≤ Nr) (hR0 : 0 ≤ R)
    (hR : ∀ i ∈ I, ∑ i' ∈ I, ENNReal.ofReal Nr * ∫⁻ z, ‖D i z‖ₑ * ‖D i' z‖ₑ ∂μ ≤
      ENNReal.ofReal R) :
    Nr * ∫ z, (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2 ∂μ ≤ R * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  classical
  have hS0 : ∀ i z, 0 ≤ S := fun i z => (norm_nonneg _).trans (hS i z)
  have hDn : ∀ i, Integrable (fun z => ‖D i z‖) μ := fun i =>
    Integrable.of_bound (hD i).norm.aestronglyMeasurable S
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_norm]; exact hS i z)
  have hKi : ∀ i i', Integrable (fun z => ‖D i z‖ * ‖D i' z‖) μ := fun i i' =>
    Integrable.of_bound ((hD i).norm.mul (hD i').norm).aestronglyMeasurable (S * S)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_norm]
        exact mul_le_mul (hS i z) (hS i' z) (norm_nonneg _) (by
          rcases isEmpty_or_nonempty α with h | ⟨⟨z0⟩⟩
          · exact (h.false z).elim
          · exact hS0 i z0))
  set K : ι → ι → ℝ := fun i i' => ∫ z, ‖D i z‖ * ‖D i' z‖ ∂μ with hKd
  have hK0 : ∀ i i', 0 ≤ K i i' := fun i i' =>
    integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hKs : ∀ i i', K i i' = K i' i := fun i i' => by
    simp only [hKd, mul_comm]
  -- the row hypothesis in real form
  have hRr : ∀ i ∈ I, ∑ i' ∈ I, Nr * K i i' ≤ R := by
    intro i hi
    have h := hR i hi
    have e1 : ∀ i', ENNReal.ofReal Nr * ∫⁻ z, ‖D i z‖ₑ * ‖D i' z‖ₑ ∂μ =
        ENNReal.ofReal (Nr * K i i') := by
      intro i'
      rw [ENNReal.ofReal_mul hNr, hKd, ofReal_integral_eq_lintegral_ofReal (hKi i i')
        (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      congr 1
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp_rw [e1] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun i' _ => mul_nonneg hNr (hK0 i i')] at h
    exact (ENNReal.ofReal_le_ofReal_iff hR0).1 h
  -- pointwise
  have hpt : ∀ z, (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2 ≤
      ∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ * ‖a i'‖ * (‖D i z‖ * ‖D i' z‖) := by
    intro z
    have h1 : |∑ i ∈ I, inner ℝ (D i z) (a i)| ≤ ∑ i ∈ I, ‖D i z‖ * ‖a i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        abs_real_inner_le_norm _ _)
    have h2 : (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2 ≤ (∑ i ∈ I, ‖D i z‖ * ‖a i‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans (le_of_eq ?_)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hint2 : Integrable (fun z => ∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ * ‖a i'‖ * (‖D i z‖ * ‖D i' z‖)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      (hKi i i').const_mul _
  have hΨm : Measurable fun z => ∑ i ∈ I, inner ℝ (D i z) (a i) :=
    Finset.measurable_sum I fun i _ => (hD i).inner measurable_const
  have hint1 : Integrable (fun z => (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2) μ :=
    hint2.mono' (hΨm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  have hstep : ∫ z, (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2 ∂μ ≤
      ∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ * ‖a i'‖ * K i i' := by
    refine (integral_mono hint1 hint2 hpt).trans (le_of_eq ?_)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
      (hKi i i').const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => (hKi i i').const_mul _]
    exact Finset.sum_congr rfl fun i' _ => integral_const_mul _ _
  -- symmetrisation
  have hsym : ∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ * ‖a i'‖ * K i i' ≤
      ∑ i ∈ I, ‖a i‖ ^ 2 * ∑ i' ∈ I, K i i' := by
    have h1 : ∀ i i', ‖a i‖ * ‖a i'‖ * K i i' ≤ (‖a i‖ ^ 2 + ‖a i'‖ ^ 2) / 2 * K i i' :=
      fun i i' => mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a i‖ - ‖a i'‖)])
        (hK0 i i')
    have h2 : ∑ i ∈ I, ∑ i' ∈ I, (‖a i‖ ^ 2 + ‖a i'‖ ^ 2) / 2 * K i i' =
        ∑ i ∈ I, ‖a i‖ ^ 2 * ∑ i' ∈ I, K i i' := by
      have h3 : ∑ i ∈ I, ∑ i' ∈ I, ‖a i'‖ ^ 2 * K i i' =
          ∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ ^ 2 * K i i' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by rw [hKs]
      have h4 : ∑ i ∈ I, ∑ i' ∈ I, (‖a i‖ ^ 2 + ‖a i'‖ ^ 2) / 2 * K i i' =
          (∑ i ∈ I, ∑ i' ∈ I, ‖a i‖ ^ 2 * K i i' +
            ∑ i ∈ I, ∑ i' ∈ I, ‖a i'‖ ^ 2 * K i i') / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i' _ => by ring
      rw [h4, h3]
      simp_rw [Finset.mul_sum]
      ring
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => h1 i i').trans h2.le
  calc Nr * ∫ z, (∑ i ∈ I, inner ℝ (D i z) (a i)) ^ 2 ∂μ
      ≤ Nr * ∑ i ∈ I, ‖a i‖ ^ 2 * ∑ i' ∈ I, K i i' :=
        mul_le_mul_of_nonneg_left (hstep.trans hsym) hNr
    _ = ∑ i ∈ I, ‖a i‖ ^ 2 * ∑ i' ∈ I, Nr * K i i' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ => by ring
    _ ≤ ∑ i ∈ I, ‖a i‖ ^ 2 * R :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hRr i hi) (sq_nonneg _)
    _ = R * ∑ i ∈ I, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Tail of a colour sum on an event** (rev3 L1405-1434): on an event `E` on which the sampled
rows of `H_D` over `I` are `≤ R`, `∑_{i∈I} |a_i|² ≤ Q`, `|a_i| ≤ a_max` and the columns
`∑_{i∈I} |D(z_i, z_j)|` (`j ∈ J`) are `≤ c`, with `a_i = ∑_{k∈K'} B'(z_i, z_k)`,
`P(E, |∑_{j∈J} X_j| ≥ s) ≤ 2 exp(-λ s + λ² v)` for `R Q ≤ v`, `a_max c ≤ b`, `λ b ≤ 1`
(`smla_sum_tail`, Schur `smla_schur`, `|J| ≤ N`). -/
theorem smla_colour_tail (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (I J K' : Finset (Fin N)) (hIJ : Disjoint I J) (hKJ : Disjoint K' J) (D B' : Phase → Phase → Pos)
    (hDm : Measurable fun q : Phase × Phase => D q.1 q.2)
    (hBm : Measurable fun q : Phase × Phase => B' q.1 q.2) {S : ℝ} (hS : ∀ y z, ‖D y z‖ ≤ S)
    (hc : ∀ y, ∫ z, D y z ∂μ = 0) (E : Set (Config N)) {R Q amax colc lam s v b : ℝ}
    (hR0 : 0 ≤ R) (hamax0 : 0 ≤ amax)
    (hRow : ∀ Z ∈ E, ∀ i ∈ I, ∑ i' ∈ I, ENNReal.ofReal N * ∫⁻ z, ‖D (Z i) z‖ₑ * ‖D (Z i') z‖ₑ ∂μ ≤
      ENNReal.ofReal R)
    (hQ : ∀ Z ∈ E, ∑ i ∈ I, ‖∑ k ∈ K', B' (Z i) (Z k)‖ ^ 2 ≤ Q)
    (hamax : ∀ Z ∈ E, ∀ i ∈ I, ‖∑ k ∈ K', B' (Z i) (Z k)‖ ≤ amax)
    (hcol : ∀ Z ∈ E, ∀ j ∈ J, ∑ i ∈ I, ‖D (Z i) (Z j)‖ ≤ colc)
    (hv : R * Q ≤ v) (hbb : amax * colc ≤ b) (hlam : 0 ≤ lam) (hb : lam * b ≤ 1) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | Z ∈ E ∧
          s ≤ |∑ j ∈ J, ∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (∑ k ∈ K', B' (Z i) (Z k))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam * s) + lam ^ 2 * v)) := by
  classical
  set a : Config N → Fin N → Pos := fun Z i => ∑ k ∈ K', B' (Z i) (Z k) with had
  have ham : ∀ i, Measurable fun Z : Config N => a Z i := by
    intro i
    refine Finset.measurable_sum K' fun k _ => ?_
    have h1 : Measurable fun Z : Config N => ((Z i, Z k) : Phase × Phase) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    have h2 := hBm.comp h1
    exact h2
  have haJ : ∀ Z Z' : Config N, (∀ i, i ∉ J → Z i = Z' i) → ∀ i ∈ I, a Z i = a Z' i := by
    intro Z Z' h i hi
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h i (Finset.disjoint_left.1 hIJ hi), h k (Finset.disjoint_left.1 hKJ hk)]
  have hDz : ∀ y, Measurable (D y) := fun y => by
    have h1 : Measurable fun z : Phase => ((y, z) : Phase × Phase) :=
      measurable_const.prodMk measurable_id
    have h2 := hDm.comp h1
    exact h2
  have hT := smla_sum_tail μ I J hIJ D hDm hS hc a ham haJ (s := s) (v := v) hlam hb
  refine (measure_mono ?_).trans hT
  rintro Z ⟨hZ, hs⟩
  refine ⟨?_, fun j hj => ?_, hs⟩
  · -- the variance
    have hJN : (J.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin N)
    have h0 : 0 ≤ ∫ z, (∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i)) ^ 2 ∂μ :=
      integral_nonneg fun z => sq_nonneg _
    have hSc := smla_schur μ I (fun i => D (Z i)) (fun i => hDz (Z i)) (fun i z => hS (Z i) z)
      (fun i => a Z i) (Nat.cast_nonneg N) hR0 (hRow Z hZ)
    calc (J.card : ℝ) * ∫ z, (∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i)) ^ 2 ∂μ
        ≤ N * ∫ z, (∑ i ∈ I, inner ℝ (D (Z i) z) (a Z i)) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hJN h0
      _ ≤ R * ∑ i ∈ I, ‖a Z i‖ ^ 2 := hSc
      _ ≤ R * Q := mul_le_mul_of_nonneg_left (hQ Z hZ) hR0
      _ ≤ v := hv
  · -- the supremum
    have ham0 : ∀ i ∈ I, ‖a Z i‖ ≤ amax := hamax Z hZ
    calc |∑ i ∈ I, inner ℝ (D (Z i) (Z j)) (a Z i)|
        ≤ ∑ i ∈ I, ‖D (Z i) (Z j)‖ * ‖a Z i‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
      _ ≤ ∑ i ∈ I, ‖D (Z i) (Z j)‖ * amax :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ham0 i hi) (norm_nonneg _)
      _ = amax * ∑ i ∈ I, ‖D (Z i) (Z j)‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ amax * colc := mul_le_mul_of_nonneg_left (hcol Z hZ j hj) hamax0
      _ ≤ b := hbb

/-- Exponent facts for `β ∈ [1/2, 14/25]` (`y ∈ [0, 63/25]`): `2y ≤ a_0`, `2y + e_0 ≤ 4a_0`,
`max(a_*, 2y) + 2y ≤ e_0`, `max(0, 9y/10 - 21/10) + 2y ≤ a_0` (rev3 L1418-1434). -/
theorem smla_exponents {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    2 * yExp β ≤ aZero β ∧ 2 * yExp β + eZero β ≤ 4 * aZero β ∧
    max (aStar β) (2 * yExp β) + 2 * yExp β ≤ eZero β ∧
    max 0 (9 * yExp β / 10 - 21 / 10) + 2 * yExp β ≤ aZero β := by
  obtain ⟨h1, h2⟩ := hβ
  have hy0 : 0 ≤ yExp β := by unfold yExp; linarith
  have hy1 : yExp β ≤ 63 / 25 := by unfold yExp; linarith
  have ha1 : aStar β ≤ aZero β := le_max_left _ _
  have ha2 : (29 * yExp β - 21) / 10 ≤ aZero β := le_max_right _ _
  have he2 : (21 + 3 * yExp β) / 2 ≤ eZero β := le_max_right _ _
  have has : aStar β = (42 + 4 * yExp β) / 11 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total (yExp β) (7 / 3) with h | h
    · linarith
    · linarith
  · have : eZero β ≤ 4 * aZero β - 2 * yExp β := by
      refine max_le (by linarith) ?_
      rcases le_total (yExp β) (7 / 3) with h | h
      · linarith
      · linarith
    linarith
  · have : max (aStar β) (2 * yExp β) ≤ eZero β - 2 * yExp β :=
      max_le (by linarith) (by linarith)
    linarith
  · have : max 0 (9 * yExp β / 10 - 21 / 10) ≤ aZero β - 2 * yExp β := by
      refine max_le ?_ (by linarith)
      rcases le_total (yExp β) (7 / 3) with h | h
      · linarith
      · linarith
    linarith

/-- `C L^x ≤ L^y` from `C ≤ L^δ` and `x + δ ≤ y` (`L ≥ 1`). -/
theorem smla_num_absorb {L C x y δ : ℝ} (hL1 : 1 ≤ L) (hC : C ≤ L ^ δ) (hxy : x + δ ≤ y) :
    C * L ^ x ≤ L ^ y := by
  have hL0 : 0 < L := by linarith
  calc C * L ^ x ≤ L ^ δ * L ^ x := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL0.le _)
    _ = L ^ (δ + x) := (Real.rpow_add hL0 _ _).symm
    _ ≤ L ^ y := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

/-- The final tail numerics: with `λ = L^{κ/2}`, `p ≥ 1` and `L^{κ/8} ≥ 3`,
`4 exp(-λ p L^{-κ/4} + λ² p L^{-κ}) ≤ exp(-p L^{κ/8})`. -/
theorem smla_num_tail {κ L p : ℝ} (hL0 : 0 < L) (hp1 : 1 ≤ p) (hX3 : 3 ≤ L ^ (κ / 8)) :
    4 * Real.exp (-(L ^ (κ / 2) * (p * L ^ (-(κ / 4)))) + (L ^ (κ / 2)) ^ 2 * (p * L ^ (-κ))) ≤
      Real.exp (-(p * L ^ (κ / 8))) := by
  set X := L ^ (κ / 8) with hXd
  have e1 : L ^ (κ / 2) * L ^ (-(κ / 4)) = X * X := by
    rw [hXd, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
  have e2 : (L ^ (κ / 2)) ^ 2 * L ^ (-κ) = 1 := by
    rw [sq, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf; exact Real.rpow_zero _
  have hq1 : L ^ (κ / 2) * (p * L ^ (-(κ / 4))) = p * (X * X) := by rw [mul_left_comm, e1]
  have hq2 : (L ^ (κ / 2)) ^ 2 * (p * L ^ (-κ)) = p := by rw [mul_left_comm, e2, mul_one]
  rw [hq1, hq2]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le
  have hX : 5 ≤ X * X - X - 1 := by
    have h1 := mul_nonneg (sub_nonneg.2 hX3) (show (0 : ℝ) ≤ X + 2 by linarith)
    have h2 : X * X - X - 1 - 5 = (X - 3) * (X + 2) := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ p by linarith)
  calc 4 * Real.exp (-(p * (X * X)) + p)
      ≤ Real.exp 2 * Real.exp (-(p * (X * X)) + p) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp (2 + (-(p * (X * X)) + p)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(p * X)) := by
        refine Real.exp_le_exp.2 ?_
        have h6 : p * (X * X - X - 1) = p * (X * X) - p * X - p := by ring
        linarith

/-- The variance numerics (rev3 L1418-1424), at one `N ≥ 1` with `2 (K+1)² ≤ L^{κ/4}`:
`K L^σ p τ M ≤ p L^{-κ}` and `(K + D_0) L^σ τ³ M · K L^σ/m ≤ p L^{-κ}` (`σ ≤ κ/8`). -/
theorem smla_num_var {β κ σ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    (hσκ : σ ≤ κ / 8) {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN0 : 1 ≤ N)
    (hK2 : 2 * (K + 1) ^ 2 ≤ lScale N ^ (κ / 4)) :
    K * lScale N ^ σ * (pLong β κ N * tauLong β κ N * MLong β N) ≤
        pLong β κ N * lScale N ^ (-κ) ∧
      (K + D0Long κ N) * lScale N ^ σ * (tauLong β κ N ^ 3 * MLong β N) *
          (K * lScale N ^ σ / mLong β κ N) ≤ pLong β κ N * lScale N ^ (-κ) := by
  have hKa : K ≤ 2 * (K + 1) ^ 2 := by nlinarith
  have hKb : (K + 1) * K ≤ 2 * (K + 1) ^ 2 := by nlinarith
  obtain ⟨F1, F2, -, -⟩ := smla_exponents hβ
  have hτ0 : 0 < tauLong β κ N := tauLong_pos' β κ hN0
  have hMge : 1 ≤ MLong β N := pg_one_le_MLong hβ.1 hN0
  have hm0 : 0 < mLong β κ N := mLong_pos' β κ hN0
  have hM : MLong β N = lScale N ^ (2 * yExp β) := MLong_eq_lScale_rpow β hN0
  have hL1 : 1 ≤ lScale N := lScale_one_le hN0
  have hL0 : 0 < lScale N := by linarith
  have hD01 : 1 ≤ D0Long κ N := Real.one_le_rpow hL1 (by positivity)
  have hLσ : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hp : pLong β κ N = lScale N ^ aExp β κ := rfl
  have hτ : tauLong β κ N = lScale N ^ (-gammaExp β κ) := rfl
  have hD0 : D0Long κ N = lScale N ^ (κ / 4) := rfl
  have ha : aExp β κ = aZero β + 10 * κ := rfl
  have hg : gammaExp β κ = aZero β + 9 * κ := rfl
  have he : eExp β κ = eZero β + 12 * κ := rfl
  have hminv : (mLong β κ N)⁻¹ = lScale N ^ eExp β κ := by
    show (lScale N ^ (-eExp β κ))⁻¹ = _
    rw [Real.rpow_neg hL0.le, inv_inv]
  constructor
  · calc K * lScale N ^ σ * (pLong β κ N * tauLong β κ N * MLong β N)
        = K * lScale N ^ (σ + aExp β κ + -gammaExp β κ + 2 * yExp β) := by
          rw [hp, hτ, hM]; simp only [Real.rpow_add hL0]; ring
      _ ≤ lScale N ^ (aExp β κ + -κ) :=
          smla_num_absorb hL1 (hKa.trans hK2) (by rw [ha, hg]; linarith)
      _ = pLong β κ N * lScale N ^ (-κ) := by rw [hp, Real.rpow_add hL0]
  · have hKD : K + D0Long κ N ≤ (K + 1) * D0Long κ N := by nlinarith
    calc (K + D0Long κ N) * lScale N ^ σ * (tauLong β κ N ^ 3 * MLong β N) *
          (K * lScale N ^ σ / mLong β κ N)
        ≤ (K + 1) * D0Long κ N * lScale N ^ σ * (tauLong β κ N ^ 3 * MLong β N) *
            (K * lScale N ^ σ / mLong β κ N) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKD hLσ) (by positivity)) (by positivity)
      _ = ((K + 1) * K) * lScale N ^ (κ / 4 + σ + -gammaExp β κ + -gammaExp β κ +
            -gammaExp β κ + 2 * yExp β + σ + eExp β κ) := by
          rw [div_eq_mul_inv, hminv, hD0, hτ, hM]; simp only [Real.rpow_add hL0]; ring
      _ ≤ lScale N ^ (aExp β κ + -κ) :=
          smla_num_absorb hL1 (hKb.trans hK2) (by rw [ha, hg, he]; linarith)
      _ = pLong β κ N * lScale N ^ (-κ) := by rw [hp, Real.rpow_add hL0]

/-- The supremum numerics (rev3 L1425-1427), at one `N ≥ 1` with `2 (K+1)² ≤ L^{κ/4}`:
`K L^σ m M_1 · K L^σ (M D_0 + τ) ≤ L^{-κ/2}` and `K L^σ D_0 A_* · K L^σ (τ M D_0 + τ²) ≤ L^{-κ/2}`
(`σ ≤ κ/8`). -/
theorem smla_num_sup {β κ σ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    (hσκ : σ ≤ κ / 8) {K : ℝ} (hK : 0 ≤ K) {N : ℕ} (hN0 : 1 ≤ N)
    (hK2 : 2 * (K + 1) ^ 2 ≤ lScale N ^ (κ / 4)) :
    K * lScale N ^ σ * (mLong β κ N * M1Long β N) *
          (K * lScale N ^ σ * (MLong β N * D0Long κ N + tauLong β κ N)) ≤
        lScale N ^ (-(κ / 2)) ∧
      K * lScale N ^ σ * (D0Long κ N * AStarLong β κ N) *
          (K * lScale N ^ σ * (tauLong β κ N * MLong β N * D0Long κ N + tauLong β κ N ^ 2)) ≤
        lScale N ^ (-(κ / 2)) := by
  have hKc : 2 * K ^ 2 ≤ 2 * (K + 1) ^ 2 := by nlinarith
  obtain ⟨-, -, F3, F4⟩ := smla_exponents hβ
  have hτ1 : tauLong β κ N ≤ 1 := pg_tau_le_one hβ hκ hN0
  have hτ0 : 0 < tauLong β κ N := tauLong_pos' β κ hN0
  have hMge : 1 ≤ MLong β N := pg_one_le_MLong hβ.1 hN0
  have hm0 : 0 < mLong β κ N := mLong_pos' β κ hN0
  have hM : MLong β N = lScale N ^ (2 * yExp β) := MLong_eq_lScale_rpow β hN0
  have hL1 : 1 ≤ lScale N := lScale_one_le hN0
  have hL0 : 0 < lScale N := by linarith
  have hD01 : 1 ≤ D0Long κ N := Real.one_le_rpow hL1 (by positivity)
  have hLσ : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hM10 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  have hA0 : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  have hτ : tauLong β κ N = lScale N ^ (-gammaExp β κ) := rfl
  have hm : mLong β κ N = lScale N ^ (-eExp β κ) := rfl
  have hM1 : M1Long β N = lScale N ^ max (aStar β) (2 * yExp β) := rfl
  have hD0 : D0Long κ N = lScale N ^ (κ / 4) := rfl
  have hA : AStarLong β κ N = lScale N ^ (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) := rfl
  have hg : gammaExp β κ = aZero β + 9 * κ := rfl
  have he : eExp β κ = eZero β + 12 * κ := rfl
  have hMD : 1 ≤ MLong β N * D0Long κ N := one_le_mul_of_one_le_of_one_le hMge hD01
  constructor
  · have hs : MLong β N * D0Long κ N + tauLong β κ N ≤ 2 * (MLong β N * D0Long κ N) := by
      linarith
    calc K * lScale N ^ σ * (mLong β κ N * M1Long β N) *
          (K * lScale N ^ σ * (MLong β N * D0Long κ N + tauLong β κ N))
        ≤ K * lScale N ^ σ * (mLong β κ N * M1Long β N) *
            (K * lScale N ^ σ * (2 * (MLong β N * D0Long κ N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
            (by positivity)
      _ = (2 * K ^ 2) * lScale N ^ (σ + -eExp β κ + max (aStar β) (2 * yExp β) + σ +
            2 * yExp β + κ / 4) := by
          rw [hm, hM1, hM, hD0]; simp only [Real.rpow_add hL0]; ring
      _ ≤ lScale N ^ (-(κ / 2)) := smla_num_absorb hL1 (hKc.trans hK2) (by rw [he]; linarith)
  · have hτMD : tauLong β κ N ≤ tauLong β κ N * (MLong β N * D0Long κ N) :=
      le_mul_of_one_le_right hτ0.le hMD
    have hτ2 : tauLong β κ N ^ 2 ≤ tauLong β κ N := by
      rw [sq]; exact mul_le_of_le_one_left hτ0.le hτ1
    have hs : tauLong β κ N * MLong β N * D0Long κ N + tauLong β κ N ^ 2 ≤
        2 * (tauLong β κ N * MLong β N * D0Long κ N) := by
      rw [mul_assoc (tauLong β κ N)]; linarith
    calc K * lScale N ^ σ * (D0Long κ N * AStarLong β κ N) *
          (K * lScale N ^ σ * (tauLong β κ N * MLong β N * D0Long κ N + tauLong β κ N ^ 2))
        ≤ K * lScale N ^ σ * (D0Long κ N * AStarLong β κ N) *
            (K * lScale N ^ σ * (2 * (tauLong β κ N * MLong β N * D0Long κ N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
            (by positivity)
      _ = (2 * K ^ 2) * lScale N ^ (σ + κ / 4 + (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) +
            σ + -gammaExp β κ + 2 * yExp β + κ / 4) := by
          rw [hD0, hA, hτ, hM]; simp only [Real.rpow_add hL0]; ring
      _ ≤ lScale N ^ (-(κ / 2)) := smla_num_absorb hL1 (hKc.trans hK2) (by rw [hg]; linarith)

/-- **Numerics of the colour sums** (rev3 L1418-1434), for `σ ≤ κ/8` and a constant `K ≥ 0`, for
`N` large: the variances `K L^σ p τ M` and `(K + D_0) L^σ τ³ M · K L^σ/m` are `≤ p L^{-κ}`; the
suprema `K L^σ m M_1 · K L^σ (M D_0 + τ)` and `K L^σ D_0 A_* · K L^σ (τ M D_0 + τ²)` are
`≤ L^{-κ/2}`; with `λ = L^{κ/2}`, `λ L^{-κ/2} ≤ 1` and
`4 exp(-λ p L^{-κ/4} + λ² p L^{-κ}) ≤ exp(-p L^{κ/8})`. -/
theorem smla_sums_numerics {β κ σ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    (hσκ : σ ≤ κ / 8) {K : ℝ} (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * lScale N ^ σ * (pLong β κ N * tauLong β κ N * MLong β N) ≤
        pLong β κ N * lScale N ^ (-κ) ∧
      (K + D0Long κ N) * lScale N ^ σ * (tauLong β κ N ^ 3 * MLong β N) *
          (K * lScale N ^ σ / mLong β κ N) ≤ pLong β κ N * lScale N ^ (-κ) ∧
      K * lScale N ^ σ * (mLong β κ N * M1Long β N) *
          (K * lScale N ^ σ * (MLong β N * D0Long κ N + tauLong β κ N)) ≤
        lScale N ^ (-(κ / 2)) ∧
      K * lScale N ^ σ * (D0Long κ N * AStarLong β κ N) *
          (K * lScale N ^ σ * (tauLong β κ N * MLong β N * D0Long κ N + tauLong β κ N ^ 2)) ≤
        lScale N ^ (-(κ / 2)) ∧
      lScale N ^ (κ / 2) * lScale N ^ (-(κ / 2)) ≤ 1 ∧
      4 * Real.exp (-(lScale N ^ (κ / 2) * (pLong β κ N * lScale N ^ (-(κ / 4)))) +
          (lScale N ^ (κ / 2)) ^ 2 * (pLong β κ N * lScale N ^ (-κ))) ≤
        Real.exp (-(pLong β κ N * lScale N ^ (κ / 8))) := by
  obtain ⟨N1, h1⟩ := eventually_le_lScale_rpow (2 * (K + 1) ^ 2) (show 0 < κ / 4 by positivity)
  obtain ⟨N2, h2⟩ := eventually_le_lScale_rpow 3 (show 0 < κ / 8 by positivity)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN0⟩ := hN
  have hL0 : 0 < lScale N := lScale_pos' hN0
  have hp1 : 1 ≤ pLong β κ N := Real.one_le_rpow (lScale_one_le hN0) (by
    have := (aZero_bounds hβ).1
    show 0 ≤ aZero β + 10 * κ
    linarith)
  obtain ⟨V1, V2⟩ := smla_num_var hβ hκ hσκ hK hN0 (h1 N hN1)
  obtain ⟨S1, S2⟩ := smla_num_sup hβ hκ hσκ hK hN0 (h1 N hN1)
  refine ⟨V1, V2, S1, S2, ?_, smla_num_tail hL0 hp1 (h2 N hN2)⟩
  rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]

/-- **Column sums towards a sampled centre** (rev3 L1425-1427): for `I ⊆ 𝒢`, `j ∉ I`,
`x_i ≤ c (A H_i + B/N)` and `∑_{i∈𝒢, i≠j} H_i ≤ D_0`, `∑_{i∈I} x_i ≤ c (A D_0 + B)`. -/
theorem smla_col_le {N : ℕ} (G I : Finset (Fin N)) (hIG : I ⊆ G) {j : Fin N} (hj : j ∉ I)
    (x H : Fin N → ℝ) {c A B D0 : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : ∀ i, 0 ≤ H i) (hx : ∀ i ∈ I, x i ≤ c * (A * H i + B / N))
    (hcol : ∑ i ∈ G.erase j, H i ≤ D0) : ∑ i ∈ I, x i ≤ c * (A * D0 + B) := by
  have hIs : I ⊆ G.erase j := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hj (h ▸ hi), hIG hi⟩
  have h1 : ∑ i ∈ I, H i ≤ D0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hIs fun i _ _ => hH i).trans hcol
  have h2 : (I.card : ℝ) * (B / N) ≤ B := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; simp [hB]
    · have hc' : (I.card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      calc (I.card : ℝ) * (B / N) ≤ N * (B / N) :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = B := by field_simp
  calc ∑ i ∈ I, x i ≤ ∑ i ∈ I, c * (A * H i + B / N) := Finset.sum_le_sum hx
    _ = c * (A * ∑ i ∈ I, H i + (I.card : ℝ) * (B / N)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ c * (A * D0 + B) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        have := mul_le_mul_of_nonneg_left h1 hA
        linarith

/-- **Pointwise bounds `|h^τ| ≼ M`, `|g^τ| ≼ τ M`** (rev3 L1219-1224, `active_pair_h`,
`active_pair_g` with `H ≤ 1`, `τ ≤ 1 ≤ M`). -/
theorem smla_hg_sup : PairDet fun N σ C e t => 0 ≤ C ∧ ∀ y z : Phase,
    ‖e.hP N (tauLong e.β e.κ N) t y z‖ ≤ C * lScale N ^ σ * MLong e.β N ∧
    ‖e.gP N (tauLong e.β e.κ N) t y z‖ ≤
      C * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Ch, Nh, hh⟩ := active_pair_h ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos σ hσ
  obtain ⟨Cgg, Ng, hg⟩ := active_pair_g ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos σ hσ
  refine ⟨2 * (|Ch| + |Cgg|), max (max Nh Ng) 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNh, hNg⟩, hN1⟩ := hN
  refine ⟨by positivity, fun y z => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτ
  set M := MLong β N with hM
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hτ1 : τ ≤ 1 := pg_tau_le_one hD.β_mem hD.κ_mem.1 hN1
  have hM1 : 1 ≤ M := pg_one_le_MLong hD.β_mem.1 hN1
  have hL0 : 0 < lScale N := lScale_pos' hN1
  have hLσ : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hH := e.Hvis_le_one hN1 t y z
  have hH0 := e.Hvis_nonneg hN1 t y z
  have h1 := hh f φ N Kε ob hS hNh t ht y z |Ch| (le_abs_self _)
  have h2 := hg f φ N Kε ob hS hNg t ht y z |Cgg| (le_abs_self _)
  have hτN : τ / N ≤ τ := div_le_self hτ0.le hNr1
  have hτ2N : τ ^ 2 / N ≤ τ * M := by
    refine (div_le_self (by positivity) hNr1).trans ?_
    nlinarith
  constructor
  · have e1 : M * e.Hvis N t y z + τ / N ≤ 2 * M := by nlinarith
    calc ‖e.hP N τ t y z‖ ≤ ‖e.hP N τ t y z‖ + ‖e.hP N τ t z y‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ |Ch| * lScale N ^ σ * (M * e.Hvis N t y z + τ / N) := h1
      _ ≤ |Ch| * lScale N ^ σ * (2 * M) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 2 * (|Ch| + |Cgg|) * lScale N ^ σ * M := by
          have : 0 ≤ lScale N ^ σ * M := by positivity
          nlinarith [abs_nonneg Cgg]
  · have e1 : τ * M * e.Hvis N t y z + τ ^ 2 / N ≤ 2 * (τ * M) := by
      have : τ * M * e.Hvis N t y z ≤ τ * M := by
        have : 0 ≤ τ * M := by positivity
        nlinarith
      linarith
    calc ‖e.gP N τ t y z‖ ≤ ‖e.gP N τ t y z‖ + ‖e.gP N τ t z y‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ |Cgg| * lScale N ^ σ * (τ * M * e.Hvis N t y z + τ ^ 2 / N) := h2
      _ ≤ |Cgg| * lScale N ^ σ * (2 * (τ * M)) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 2 * (|Ch| + |Cgg|) * lScale N ^ σ * (τ * M) := by
          have : 0 ≤ lScale N ^ σ * (τ * M) := by positivity
          nlinarith [abs_nonneg Ch]

/-- `0 ≤ M` (`M = (N ε²)⁻¹`). -/
theorem smla_MLong_nonneg (β : ℝ) (N : ℕ) : 0 ≤ MLong β N := by
  unfold MLong
  exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))

/-- **Positions: tail of the colour sum for `(h^τ, d)`** (rev3 L1405-1427, `D = h^τ`), on an event
`E` on which the columns of `V` over `𝒢` are `≤ D_0` (row condition (2) of `𝒢`), the coefficient
bounds `|a_i| ≤ K L^σ m M_1`, `∑_{i∈I}|a_i|² ≤ 1` hold and the sampled rows of `H_{h^τ}` are
`≤ K L^σ p τ M`; `|h^τ(y, z)| ≤ K L^σ (M H(y, z) + τ/N)` (`active_pair_h`). -/
theorem smla_tail_pos (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) [IsProbabilityMeasure (e.mu t)]
    (I J K' G : Finset (Fin N)) (hIJ : Disjoint I J) (hKJ : Disjoint K' J) (hIG : I ⊆ G)
    (hDm : Measurable fun q : Phase × Phase => e.hP N (tauLong e.β e.κ N) t q.1 q.2)
    (hBm : Measurable fun q : Phase × Phase => e.dik N t q.1 q.2) {S : ℝ}
    (hS : ∀ y z, ‖e.hP N (tauLong e.β e.κ N) t y z‖ ≤ S)
    (hc : ∀ y, ∫ z, e.hP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0) {σ K : ℝ} (hK : 0 ≤ K)
    (hact : ∀ y z, ‖e.hP N (tauLong e.β e.κ N) t y z‖ ≤
      K * lScale N ^ σ * (MLong e.β N * e.Hvis N t y z + tauLong e.β e.κ N / N))
    (E : Set (Config N))
    (hE : ∀ Z ∈ E, (∀ k, ∑ i ∈ G.erase k, e.Vvis N t (Z i) (Z k) ≤ D0Long e.κ N) ∧
      (∀ i, ‖∑ k ∈ K', e.dik N t (Z i) (Z k)‖ ≤
        K * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N)) ∧
      ∑ i ∈ I, ‖∑ k ∈ K', e.dik N t (Z i) (Z k)‖ ^ 2 ≤ 1 ∧
      (∀ i, ∑ i', (N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N (tauLong e.β e.κ N) t (Z i) z‖ₑ *
          ‖e.hP N (tauLong e.β e.κ N) t (Z i') z‖ₑ ∂(e.mu t) ≤
        ENNReal.ofReal (K * lScale N ^ σ *
          (pLong e.β e.κ N * tauLong e.β e.κ N * MLong e.β N))))
    {lam s v b : ℝ} (hlam : 0 ≤ lam) (hb : lam * b ≤ 1)
    (hv : K * lScale N ^ σ * (pLong e.β e.κ N * tauLong e.β e.κ N * MLong e.β N) ≤ v)
    (hbb : K * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N) *
      (K * lScale N ^ σ * (MLong e.β N * D0Long e.κ N + tauLong e.β e.κ N)) ≤ b) :
    Measure.pi (fun _ : Fin N => e.mu t)
        {Z | Z ∈ E ∧ s ≤ |∑ j ∈ J, ∑ i ∈ I, inner ℝ (e.hP N (tauLong e.β e.κ N) t (Z i) (Z j))
          (∑ k ∈ K', e.dik N t (Z i) (Z k))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam * s) + lam ^ 2 * v)) := by
  classical
  have hL0 : 0 < lScale N := lScale_pos' hN
  have hLσ : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hτ0 : 0 < tauLong e.β e.κ N := tauLong_pos' e.β e.κ hN
  have hM0 : 0 ≤ MLong e.β N := smla_MLong_nonneg e.β N
  have hp0 : 0 ≤ pLong e.β e.κ N := Real.rpow_nonneg hL0.le _
  have hm0 : 0 ≤ mLong e.β e.κ N := (mLong_pos' e.β e.κ hN).le
  have hM10 : 0 ≤ M1Long e.β N := Real.rpow_nonneg hL0.le _
  have hc0 : 0 ≤ K * lScale N ^ σ := mul_nonneg hK hLσ
  refine smla_colour_tail (e.mu t) I J K' hIJ hKJ (fun y z => e.hP N (tauLong e.β e.κ N) t y z)
    (fun y z => e.dik N t y z) hDm hBm hS hc E
    (R := K * lScale N ^ σ * (pLong e.β e.κ N * tauLong e.β e.κ N * MLong e.β N)) (Q := 1)
    (amax := K * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N))
    (colc := K * lScale N ^ σ * (MLong e.β N * D0Long e.κ N + tauLong e.β e.κ N))
    (by positivity) (by positivity) ?_ (fun Z hZ => (hE Z hZ).2.2.1)
    (fun Z hZ i _ => (hE Z hZ).2.1 i) ?_ (by rw [mul_one]; exact hv) hbb hlam hb
  · intro Z hZ i _
    have h := (hE Z hZ).2.2.2 i
    rw [ENNReal.ofReal_natCast]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ I)).trans h
  · intro Z hZ j hj
    have hjI : j ∉ I := Finset.disjoint_right.1 hIJ hj
    refine smla_col_le G I hIG hjI (fun i => ‖e.hP N (tauLong e.β e.κ N) t (Z i) (Z j)‖)
      (fun i => e.Vvis N t (Z i) (Z j)) hc0 hM0 hτ0.le
      (fun i => e.Vvis_nonneg hN t _ _) (fun i _ => ?_) ((hE Z hZ).1 j)
    refine (hact _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    have hHV : e.Hvis N t (Z i) (Z j) ≤ e.Vvis N t (Z i) (Z j) :=
      le_add_of_nonneg_right (le_min zero_le_one (e.Zstar_nonneg hN t _ _))
    have := mul_le_mul_of_nonneg_left hHV hM0
    linarith

/-- **Velocities: tail of the colour sum for `(g^τ, C)`** (rev3 L1405-1427, `D = g^τ`), on an
event `E` on which the columns of `V` over `𝒢` are `≤ D_0` and the rows of `H_{g^τ}` over `𝒢` are
`≤ D_0 L^σ τ³ M` (row conditions (2), (4) of `𝒢`) and the coefficient bounds
`|a_i| ≤ K L^σ D_0 A_*`, `∑_{i∈I}|a_i|² ≤ K L^σ/m` hold; `sup H_{g^τ} ≤ K L^σ τ³ M`
(`hDg_sup_long`), `|g^τ(y, z)| ≤ K L^σ (τ M H(y, z) + τ²/N)` (`active_pair_g`). -/
theorem smla_tail_vel (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) [IsProbabilityMeasure (e.mu t)]
    (I J K' G : Finset (Fin N)) (hIJ : Disjoint I J) (hKJ : Disjoint K' J) (hIG : I ⊆ G)
    (hDm : Measurable fun q : Phase × Phase => e.gP N (tauLong e.β e.κ N) t q.1 q.2)
    (hBm : Measurable fun q : Phase × Phase => e.cPairLong N t q.1 q.2) {S : ℝ}
    (hS : ∀ y z, ‖e.gP N (tauLong e.β e.κ N) t y z‖ ≤ S)
    (hc : ∀ y, ∫ z, e.gP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0) {σ K : ℝ} (hK : 0 ≤ K)
    (hact : ∀ y z, ‖e.gP N (tauLong e.β e.κ N) t y z‖ ≤
      K * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * e.Hvis N t y z +
        tauLong e.β e.κ N ^ 2 / N))
    (hdg : ∀ y y', e.HDg N t y y' ≤
      ENNReal.ofReal (K * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N)))
    (E : Set (Config N))
    (hE : ∀ Z ∈ E, (∀ k, ∑ i ∈ G.erase k, e.Vvis N t (Z i) (Z k) ≤ D0Long e.κ N) ∧
      (∀ i ∈ G, ∑ i' ∈ G.erase i, e.HDg N t (Z i) (Z i') ≤
        ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N))) ∧
      (∀ i ∈ I, ‖∑ k ∈ K', e.cPairLong N t (Z i) (Z k)‖ ≤
        K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) ∧
      ∑ i ∈ I, ‖∑ k ∈ K', e.cPairLong N t (Z i) (Z k)‖ ^ 2 ≤ K * lScale N ^ σ / mLong e.β e.κ N)
    {lam s v b : ℝ} (hlam : 0 ≤ lam) (hb : lam * b ≤ 1)
    (hv : (K + D0Long e.κ N) * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N) *
      (K * lScale N ^ σ / mLong e.β e.κ N) ≤ v)
    (hbb : K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) *
      (K * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * D0Long e.κ N +
        tauLong e.β e.κ N ^ 2)) ≤ b) :
    Measure.pi (fun _ : Fin N => e.mu t)
        {Z | Z ∈ E ∧ s ≤ |∑ j ∈ J, ∑ i ∈ I, inner ℝ (e.gP N (tauLong e.β e.κ N) t (Z i) (Z j))
          (∑ k ∈ K', e.cPairLong N t (Z i) (Z k))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(lam * s) + lam ^ 2 * v)) := by
  classical
  have hL0 : 0 < lScale N := lScale_pos' hN
  have hLσ : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hτ0 : 0 < tauLong e.β e.κ N := tauLong_pos' e.β e.κ hN
  have hM0 : 0 ≤ MLong e.β N := smla_MLong_nonneg e.β N
  have hD00 : 0 ≤ D0Long e.κ N := Real.rpow_nonneg hL0.le _
  have hA0 : 0 ≤ AStarLong e.β e.κ N := Real.rpow_nonneg hL0.le _
  have hc0 : 0 ≤ K * lScale N ^ σ := mul_nonneg hK hLσ
  have hT0 : 0 ≤ tauLong e.β e.κ N ^ 3 * MLong e.β N := by positivity
  refine smla_colour_tail (e.mu t) I J K' hIJ hKJ (fun y z => e.gP N (tauLong e.β e.κ N) t y z)
    (fun y z => e.cPairLong N t y z) hDm hBm hS hc E
    (R := (K + D0Long e.κ N) * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N))
    (Q := K * lScale N ^ σ / mLong e.β e.κ N)
    (amax := K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N))
    (colc := K * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * D0Long e.κ N +
      tauLong e.β e.κ N ^ 2))
    (by positivity) (by positivity) ?_ (fun Z hZ => (hE Z hZ).2.2.2)
    (fun Z hZ i hi => (hE Z hZ).2.2.1 i hi) ?_ hv hbb hlam hb
  · intro Z hZ i hi
    have hiG : i ∈ G := hIG hi
    have hsub : I ⊆ insert i (G.erase i) := fun i' hi' => by
      rcases eq_or_ne i' i with h | h
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hIG hi'⟩)
    have hnot : i ∉ G.erase i := fun h => (Finset.mem_erase.1 h).1 rfl
    rw [ENNReal.ofReal_natCast]
    calc ∑ i' ∈ I, (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N (tauLong e.β e.κ N) t (Z i) z‖ₑ *
            ‖e.gP N (tauLong e.β e.κ N) t (Z i') z‖ₑ ∂(e.mu t)
        = ∑ i' ∈ I, e.HDg N t (Z i) (Z i') := rfl
      _ ≤ ∑ i' ∈ insert i (G.erase i), e.HDg N t (Z i) (Z i') :=
          Finset.sum_le_sum_of_subset hsub
      _ = e.HDg N t (Z i) (Z i) + ∑ i' ∈ G.erase i, e.HDg N t (Z i) (Z i') :=
          Finset.sum_insert hnot
      _ ≤ ENNReal.ofReal (K * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N)) +
            ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N)) :=
          add_le_add (hdg _ _) ((hE Z hZ).2.1 i hiG)
      _ = ENNReal.ofReal ((K + D0Long e.κ N) * lScale N ^ σ *
            (tauLong e.β e.κ N ^ 3 * MLong e.β N)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  · intro Z hZ j hj
    have hjI : j ∉ I := Finset.disjoint_right.1 hIJ hj
    refine smla_col_le G I hIG hjI (fun i => ‖e.gP N (tauLong e.β e.κ N) t (Z i) (Z j)‖)
      (fun i => e.Vvis N t (Z i) (Z j)) hc0 (mul_nonneg hτ0.le hM0) (by positivity)
      (fun i => e.Vvis_nonneg hN t _ _) (fun i _ => ?_) ((hE Z hZ).1 j)
    refine (hact _ _).trans (mul_le_mul_of_nonneg_left ?_ hc0)
    have hHV : e.Hvis N t (Z i) (Z j) ≤ e.Vvis N t (Z i) (Z j) :=
      le_add_of_nonneg_right (le_min zero_le_one (e.Zstar_nonneg hN t _ _))
    have := mul_le_mul_of_nonneg_left hHV (mul_nonneg hτ0.le hM0)
    linarith

/-- **Centring of `h^τ`, `g^τ` in the second variable** (leaf; rev3 L1405-1406: "the `X_j` are
centred", `U` doubly centred).  Informal proof: `∫ P^τ(y, z) dμ_t(z) = 0` for every `y`
(`pairtotal_PB_centred`); `P^τ(·, z)` is differentiable with gradient bounded uniformly in `z`
(`|h^τ| ≼ M`, `|g^τ| ≼ τ M`, `smla_hg_sup`, and a local Lipschitz bound of the integrand as in
`AvgCtx.primP_integrand`), so differentiating under the integral
(`hasFDerivAt_integral_of_dominated_loc_of_lip`) gives `∫ ∇_x P^τ(y, z) dμ_t(z) = 0` and
`∫ ∇_v P^τ(y, z) dμ_t(z) = 0`; this is the Long analogue of `AvgCtx.integral_gP_snd_eq_zero`
(Short paper, `Centring.lean`).  Risk M (the local Lipschitz bound of `P^τ` in the first
variable at the new environment, differentiability a.e. in `z`). -/
theorem smla_hg_centred : PairDet fun N _ _ e t => ∀ y : Phase,
    ∫ z, e.hP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0 ∧
    ∫ z, e.gP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0 :=
  smla2_hg_centred


end CoulombCutoff
