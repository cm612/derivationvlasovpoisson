module

public import RieszChaos.ProofsB.SoftReverse.Sdsa3Mean

/-! # Item (3): `sdsa_one`, mean zero and `L²` bound of the empirical score sum (prefix `sdsa_`)

With `X_s(z) = ⟨ψ_s(z), E_s(x(z))⟩` and `F_s(Y) = N⁻¹ ∑_i X_s(Y_i)` under the product law `productLaw g s N`:
`∫ F_s = 0` (`sdsa_mean_single` and the marginals) and `∫ F_s² ≤ (C²)²/N` (independence of distinct coordinates,
`|X_s| ≤ C²`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The one-particle function `X_s(z) = ⟨ψ_s(z), E_s(x(z))⟩`. -/
noncomputable def sdsa_X (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  ⟪velocityScore g s z, regularisedRieszField 2 χ d g s (position z)⟫_ℝ

/-- The empirical score sum `N⁻¹ ∑_i X_s(Y_i)`. -/
noncomputable def sdsa_F (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ) (Y : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, sdsa_X χ d g s (Y i)

/-- The coordinatewise factor used to factorise `X(Y_i) X(Y_j)`. -/
noncomputable def sdsa_cf {N : ℕ} (X : Phase → ℝ) (i j k : Fin N) (z : Phase) : ℝ :=
  if k = i ∨ k = j then X z else 1

theorem sdsa_X_abs {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    |sdsa_X χ d g s z| ≤ C * C := by
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hD.C_one
  unfold sdsa_X
  calc |⟪velocityScore g s z, regularisedRieszField 2 χ d g s (position z)⟫_ℝ|
      ≤ ‖velocityScore g s z‖ * ‖regularisedRieszField 2 χ d g s (position z)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ C * C := mul_le_mul (hD.score s hs z) (hD.field s hs _) (norm_nonneg _) hC0

theorem sdsa_X_meas {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (sdsa_X χ d g s) := by
  set E := regularisedRieszField 2 χ d g s with hEdef
  have hgpos : ∀ z : Phase, 0 < g s z := fun z => hD.pos s hs z
  have hgC : ContDiff ℝ (⊤ : ℕ∞) (g s) := hD.regularity.slice_contDiff s hs
  have hgd : Differentiable ℝ (g s) := hgC.differentiable (by simp)
  have hgfd : Continuous (fderiv ℝ (g s)) := hgC.continuous_fderiv (by simp)
  have hsl : ∀ x : Pos, Differentiable ℝ (fun w : Pos => g s (x, w)) :=
    fun x => hgd.comp ((differentiable_const x).prodMk differentiable_id)
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hD.C_one
  have hEL : LipschitzWith C.toNNReal E := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact hD.field_lip s hs x y
  have hEc : Continuous E := hEL.continuous
  have hX : sdsa_X χ d g s = fun z : Phase => fderiv ℝ (g s) z (0, E z.1) * (g s z)⁻¹ := by
    funext z
    unfold sdsa_X
    have hne : g s z ≠ 0 := (hgpos z).ne'
    have h1 := sdsa_score_mul (hgpos z) (hsl z.1) (E z.1)
    have h2 := sdsa_slice_fderiv (g s) hgd z.1 z.2 (E z.1)
    calc ⟪velocityScore g s z, E (position z)⟫_ℝ
        = ⟪velocityScore g s z, E z.1⟫_ℝ := rfl
      _ = ⟪velocityScore g s z, E z.1⟫_ℝ * g s z * (g s z)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = fderiv ℝ (fun w : Pos => g s (z.1, w)) z.2 (E z.1) * (g s z)⁻¹ := by rw [h1]
      _ = fderiv ℝ (g s) z (0, E z.1) * (g s z)⁻¹ := congrArg (· * (g s z)⁻¹) h2
  have hHc : Continuous (fun z : Phase => fderiv ℝ (g s) z (0, E z.1)) :=
    hgfd.clm_apply ((continuous_const).prodMk (hEc.comp continuous_fst))
  rw [hX]
  exact hHc.measurable.mul (hgC.continuous.measurable.inv)

/-- **Item (3).** Mean zero and the `L²` bound `(C²)²/N` of the empirical score sum under the product law. -/
theorem sdsa_one {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {N : ℕ} (hN : 1 ≤ N) :
    ∫ Y, sdsa_F χ d g s N Y ∂(productLaw g s N) = 0 ∧
      ∫ Y, (sdsa_F χ d g s N Y) ^ 2 ∂(productLaw g s N) ≤ (C ^ 2) ^ 2 / N := by
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hD.C_one
  haveI hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hP : productLaw g s N = Measure.pi (fun _ : Fin N => vlasovMeasure g s) := rfl
  rw [hP]
  have hXm : Measurable (sdsa_X χ d g s) := sdsa_X_meas hD hs
  have hXb : ∀ z, |sdsa_X χ d g s z| ≤ C * C := fun z => sdsa_X_abs hD hs z
  have hmean : ∫ z, sdsa_X χ d g s z ∂(vlasovMeasure g s) = 0 := sdsa_mean_single hD hs
  have hmarg : ∀ (f : Phase → ℝ), Measurable f → ∀ i : Fin N,
      ∫ Y : Fin N → Phase, f (Y i) ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
        = ∫ z, f z ∂(vlasovMeasure g s) := by
    intro f hf i
    exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure g s) (i := i) hf.aestronglyMeasurable
  have hprod : ∀ i j : Fin N, Integrable (fun Y : Fin N → Phase => sdsa_X χ d g s (Y i) * sdsa_X χ d g s (Y j))
      (Measure.pi fun _ : Fin N => vlasovMeasure g s) := by
    intro i j
    refine Integrable.of_bound ?_ ((C * C) * (C * C)) (Filter.Eventually.of_forall fun Y => ?_)
    · exact ((hXm.comp (measurable_pi_apply i)).mul (hXm.comp (measurable_pi_apply j))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hXb _) (hXb _) (abs_nonneg _) (by positivity)
  have hint1 : ∀ i : Fin N, Integrable (fun Y : Fin N → Phase => sdsa_X χ d g s (Y i))
      (Measure.pi fun _ : Fin N => vlasovMeasure g s) := by
    intro i
    refine Integrable.of_bound ?_ (C * C) (Filter.Eventually.of_forall fun Y => ?_)
    · exact (hXm.comp (measurable_pi_apply i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hXb _
  -- the mean
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · unfold sdsa_F
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint1 i)]
    simp only [hmarg _ hXm, hmean, Finset.sum_const_zero, mul_zero]
  · -- the second moment
    have hpt : ∀ Y : Fin N → Phase, (sdsa_F χ d g s N Y) ^ 2
        = ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            sdsa_X χ d g s (Y i) * sdsa_X χ d g s (Y j) := by
      intro Y
      unfold sdsa_F
      rw [mul_pow, pow_two (∑ i : Fin N, sdsa_X χ d g s (Y i)), Finset.sum_mul_sum]
    simp_rw [hpt]
    -- the cross terms
    set A : ℝ := ∫ z, sdsa_X χ d g s z * sdsa_X χ d g s z ∂(vlasovMeasure g s) with hAdef
    have hcross : ∀ i j : Fin N,
        ∫ Y : Fin N → Phase, sdsa_X χ d g s (Y i) * sdsa_X χ d g s (Y j)
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) = if i = j then A else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        exact hmarg (fun z => sdsa_X χ d g s z * sdsa_X χ d g s z) (hXm.mul hXm) i
      · rw [if_neg hij]
        have hfac : ∀ Y : Fin N → Phase, ∏ k : Fin N, sdsa_cf (sdsa_X χ d g s) i j k (Y k)
            = sdsa_X χ d g s (Y i) * sdsa_X χ d g s (Y j) := by
          intro Y
          rw [Fintype.prod_eq_mul (f := fun k => sdsa_cf (sdsa_X χ d g s) i j k (Y k)) i j hij
            (fun k hk => by unfold sdsa_cf; rw [if_neg (fun h => h.elim hk.1 hk.2)])]
          simp [sdsa_cf]
        have hfi : ∫ z, sdsa_cf (sdsa_X χ d g s) i j i z ∂(vlasovMeasure g s) = 0 := by
          have : (fun z => sdsa_cf (sdsa_X χ d g s) i j i z) = sdsa_X χ d g s := by
            funext z
            simp only [sdsa_cf, true_or, if_true]
          rw [this]
          exact hmean
        calc ∫ Y : Fin N → Phase, sdsa_X χ d g s (Y i) * sdsa_X χ d g s (Y j)
              ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s)
            = ∫ Y : Fin N → Phase, ∏ k : Fin N, sdsa_cf (sdsa_X χ d g s) i j k (Y k)
              ∂(Measure.pi fun _ : Fin N => vlasovMeasure g s) := by
              congr 1
              funext Y
              rw [hfac Y]
          _ = ∏ k : Fin N, ∫ z, sdsa_cf (sdsa_X χ d g s) i j k z ∂(vlasovMeasure g s) :=
              integral_fintype_prod_eq_prod (fun k => sdsa_cf (sdsa_X χ d g s) i j k)
          _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hfi
    have hAle : A ≤ (C * C) * (C * C) := by
      have hAint : Integrable (fun z => sdsa_X χ d g s z * sdsa_X χ d g s z) (vlasovMeasure g s) :=
        Integrable.of_bound (hXm.mul hXm).aestronglyMeasurable ((C * C) * (C * C))
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hXb z) (hXb z) (abs_nonneg _) (by positivity))
      have hmono := integral_mono hAint (integrable_const ((C * C) * (C * C)))
        (fun z => by
          have h := hXb z
          nlinarith [abs_nonneg (sdsa_X χ d g s z), sq_abs (sdsa_X χ d g s z)])
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
      exact hmono
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hprod _ j)]
    simp_rw [hcross]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    calc ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * A)
        = (N : ℝ)⁻¹ * A := by field_simp
      _ ≤ (N : ℝ)⁻¹ * ((C * C) * (C * C)) := mul_le_mul_of_nonneg_left hAle (by positivity)
      _ = (C ^ 2) ^ 2 / N := by ring

end RieszChaos.ProofsB
