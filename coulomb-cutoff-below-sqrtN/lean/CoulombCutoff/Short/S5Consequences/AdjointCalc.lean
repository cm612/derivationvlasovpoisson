module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Calculus tools for the adjoint equation

Auxiliary to A.S5.9 (`adjoint_solution_C2b`, Remark 7 step (1), rev4 L805-808); no statement of the
paper is realised here. Route in harness/notes/A.S5.9-crux.md.

* `aestronglyMeasurable_fderiv_apply_of_ae`: measurability in a parameter of a derivative, from
  measurability of the function only (difference quotients, basis expansion);
* `c2Bounded_intervalIntegral`: differentiation twice under `∫ dr` with `C²_b` bounds, with no
  continuity in `r` of the derivatives (this is what makes the Picard iteration of the mild form
  work without joint continuity of `∇²A_r(x)`);
* `hasFDerivAt_uncurry_of_hasDerivAt_along`: joint differentiability of `(u, y) ↦ b_u(y)` from
  the derivative along one curve and joint continuity of `∇_y b` (this avoids differentiating the
  characteristics in their initial time).

Main declarations: `aestronglyMeasurable_fderiv_apply_of_ae`, `c2Bounded_intervalIntegral`,
`hasFDerivAt_uncurry_of_hasDerivAt_along`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology Set

section Generic

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Measurability of a parametric derivative without joint continuity (A.S5.9 helper): if
`r ↦ G r y` is a.e.-strongly measurable for every `y` and `G r` is differentiable at `y` for a.e.
`r`, then `r ↦ ∇G_r(y)` is a.e.-strongly measurable (directional derivatives are limits of
difference quotients; expand in a basis of the finite-dimensional `E`). -/
theorem aestronglyMeasurable_fderiv_apply_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → E → V} {y : E} (hG : ∀ y, AEStronglyMeasurable (fun r => G r y) μ)
    (hd : ∀ᵐ r ∂μ, DifferentiableAt ℝ (G r) y) :
    AEStronglyMeasurable (fun r => fderiv ℝ (G r) y) μ := by
  have hdir : ∀ v : E, AEStronglyMeasurable (fun r => fderiv ℝ (G r) y v) μ := by
    intro v
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) r => (1 / ((n : ℝ) + 1))⁻¹ • (G r (y + (1 / ((n : ℝ) + 1)) • v) - G r y))
      (fun n => ((hG _).sub (hG _)).const_smul _) ?_
    filter_upwards [hd] with r hr
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hr' : HasFDerivAt (G r) (fderiv ℝ (G r) y) (y + (0 : ℝ) • v) := by
      simpa using hr.hasFDerivAt
    have h1 := hr'.comp_hasDerivAt (0 : ℝ) hl
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => by
          simp only [mem_compl_iff, mem_singleton_iff]; positivity)
    have := h1.tendsto_slope_zero.comp h3
    simpa [Function.comp_def] using this
  set B := Module.finBasis ℝ E
  have e : (fun r => fderiv ℝ (G r) y) = fun r => ∑ i,
      (LinearMap.toContinuousLinearMap (B.coord i)).smulRight (fderiv ℝ (G r) y (B i)) := by
    funext r
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := map_sum (ContinuousLinearMap.apply ℝ V v) (fun i =>
      (LinearMap.toContinuousLinearMap (B.coord i)).smulRight (fderiv ℝ (G r) y (B i))) Finset.univ
    simp only [ContinuousLinearMap.apply_apply] at h1
    rw [h1]
    simp only [ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    conv_lhs => rw [← B.sum_repr v]
    rw [map_sum]
    simp [map_smul]
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E V
    (LinearMap.toContinuousLinearMap (B.coord i))).continuous.comp_aestronglyMeasurable (hdir (B i))

/-- Differentiation twice under `∫ dr` on a compact interval (A.S5.9 helper): if `F r ∈ C²` with
`‖∇^k F r‖ ≤ M r` (`k ≤ 2`, `M` continuous) for `r ∈ [a, b]` and `r ↦ F r z` is continuous on
`[a, b]` for every `z`, then `z ↦ ∫_a^b F r z dr` is `C²` with `‖∇^k‖ ≤ |∫_a^b M|`, and its
derivative is `∫_a^b ∇F r z dr`. Only measurability in `r` of `∇F r z`, `∇²F r z` is needed
(`aestronglyMeasurable_fderiv_apply_of_ae`), not their continuity in `r`. -/
theorem c2Bounded_intervalIntegral {F : ℝ → E → ℝ} {M : ℝ → ℝ} {a b : ℝ}
    (hM : ContinuousOn M (uIcc a b))
    (hF : ∀ r ∈ uIcc a b, ContDiff ℝ 2 (F r) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k (F r) z‖ ≤ M r)
    (hFc : ∀ z, ContinuousOn (fun r => F r z) (uIcc a b)) :
    (ContDiff ℝ 2 (fun z => ∫ r in a..b, F r z) ∧ ∀ k : ℕ, k ≤ 2 → ∀ z,
      ‖iteratedFDeriv ℝ k (fun z => ∫ r in a..b, F r z) z‖ ≤ |∫ r in a..b, M r|) ∧
      ∀ z, HasFDerivAt (fun z => ∫ r in a..b, F r z) (∫ r in a..b, fderiv ℝ (F r) z) z := by
  have hsub : uIoc a b ⊆ uIcc a b := uIoc_subset_uIcc
  have hae : ∀ᵐ r ∂(volume.restrict (uIoc a b)), r ∈ uIcc a b :=
    (ae_restrict_mem measurableSet_uIoc).mono fun r hr => hsub hr
  have hmono : volume.restrict (uIoc a b) ≤ volume.restrict (uIcc a b) :=
    Measure.restrict_mono hsub le_rfl
  have hF1 : ∀ r ∈ uIcc a b, ∀ z, HasFDerivAt (F r) (fderiv ℝ (F r) z) z := fun r hr z =>
    ((hF r hr).1.differentiable (by norm_num) z).hasFDerivAt
  have hF2c : ∀ r ∈ uIcc a b, ContDiff ℝ 1 (fderiv ℝ (F r)) := fun r hr =>
    (hF r hr).1.fderiv_right (m := 1) (by norm_num)
  have hF2 : ∀ r ∈ uIcc a b, ∀ z,
      HasFDerivAt (fderiv ℝ (F r)) (fderiv ℝ (fderiv ℝ (F r)) z) z := fun r hr z =>
    ((hF2c r hr).differentiable one_ne_zero z).hasFDerivAt
  have hb0 : ∀ r ∈ uIcc a b, ∀ z, ‖F r z‖ ≤ M r := fun r hr z => by
    simpa [norm_iteratedFDeriv_zero] using (hF r hr).2 0 (by norm_num) z
  have hb1 : ∀ r ∈ uIcc a b, ∀ z, ‖fderiv ℝ (F r) z‖ ≤ M r := fun r hr z => by
    simpa [norm_iteratedFDeriv_one] using (hF r hr).2 1 (by norm_num) z
  have hb2 : ∀ r ∈ uIcc a b, ∀ z, ‖fderiv ℝ (fderiv ℝ (F r)) z‖ ≤ M r := fun r hr z => by
    have h := (hF r hr).2 2 le_rfl z
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
    exact h
  have hMi : IntervalIntegrable M volume a b := hM.intervalIntegrable
  have m0 : ∀ z, AEStronglyMeasurable (fun r => F r z) (volume.restrict (uIoc a b)) := fun z =>
    ((hFc z).aestronglyMeasurable measurableSet_uIcc).mono_measure hmono
  have m1 : ∀ z, AEStronglyMeasurable (fun r => fderiv ℝ (F r) z)
      (volume.restrict (uIoc a b)) := fun z =>
    aestronglyMeasurable_fderiv_apply_of_ae m0 (hae.mono fun r hr => (hF1 r hr z).differentiableAt)
  have m2 : ∀ z, AEStronglyMeasurable (fun r => fderiv ℝ (fderiv ℝ (F r)) z)
      (volume.restrict (uIoc a b)) := fun z =>
    aestronglyMeasurable_fderiv_apply_of_ae m1 (hae.mono fun r hr => (hF2 r hr z).differentiableAt)
  have i0 : ∀ z, IntervalIntegrable (fun r => F r z) volume a b := fun z =>
    (hFc z).intervalIntegrable
  have i1 : ∀ z, IntervalIntegrable (fun r => fderiv ℝ (F r) z) volume a b := fun z => by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' ((intervalIntegrable_iff.1 hMi)) (m1 z) (hae.mono fun r hr => hb1 r hr z)
  have d1 : ∀ z0, HasFDerivAt (fun z => ∫ r in a..b, F r z)
      (∫ r in a..b, fderiv ℝ (F r) z0) z0 := fun z0 =>
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F := fun z r => F r z) (F' := fun z r => fderiv ℝ (F r) z) (bound := M) (s := univ)
      univ_mem (Eventually.of_forall m0) (i0 z0) (m1 z0)
      (ae_of_all _ fun r hr z _ => hb1 r (hsub hr) z) hMi
      (ae_of_all _ fun r hr z _ => hF1 r (hsub hr) z)
  have d2 : ∀ z0, HasFDerivAt (fun z => ∫ r in a..b, fderiv ℝ (F r) z)
      (∫ r in a..b, fderiv ℝ (fderiv ℝ (F r)) z0) z0 := fun z0 =>
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
      (F := fun z r => fderiv ℝ (F r) z) (F' := fun z r => fderiv ℝ (fderiv ℝ (F r)) z)
      (bound := M) (s := univ)
      univ_mem (Eventually.of_forall m1) (i1 z0) (m2 z0)
      (ae_of_all _ fun r hr z _ => hb2 r (hsub hr) z) hMi
      (ae_of_all _ fun r hr z _ => hF2 r (hsub hr) z)
  have c2 : Continuous (fun z => ∫ r in a..b, fderiv ℝ (fderiv ℝ (F r)) z) :=
    intervalIntegral.continuous_of_dominated_interval (fun z => m2 z)
      (fun z => ae_of_all _ fun r hr => hb2 r (hsub hr) z) hMi
      (ae_of_all _ fun r hr => (hF2c r (hsub hr)).continuous_fderiv one_ne_zero)
  have h1' : ContDiff ℝ 1 (fun z => ∫ r in a..b, fderiv ℝ (F r) z) := by
    have : ContDiff ℝ ((0 : ℕ) + 1) (fun z => ∫ r in a..b, fderiv ℝ (F r) z) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨_, contDiff_zero.2 c2, d2⟩
    simpa using this
  have h2' : ContDiff ℝ 2 (fun z => ∫ r in a..b, F r z) := by
    have : ContDiff ℝ ((1 : ℕ) + 1) (fun z => ∫ r in a..b, F r z) :=
      contDiff_succ_iff_hasFDerivAt.2 ⟨_, by simpa using h1', d1⟩
    exact this
  have hfd : fderiv ℝ (fun z => ∫ r in a..b, F r z) = fun z => ∫ r in a..b, fderiv ℝ (F r) z :=
    funext fun z => (d1 z).fderiv
  refine ⟨⟨h2', fun k hk z => ?_⟩, d1⟩
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact intervalIntegral.norm_integral_le_abs_of_norm_le (hae.mono fun r hr => hb0 r hr z) hMi
  · rw [norm_iteratedFDeriv_one, hfd]
    exact intervalIntegral.norm_integral_le_abs_of_norm_le (hae.mono fun r hr => hb1 r hr z) hMi
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd, (d2 z).fderiv]
    exact intervalIntegral.norm_integral_le_abs_of_norm_le (hae.mono fun r hr => hb2 r hr z) hMi

omit [FiniteDimensional ℝ E] in
/-- Joint derivative from the derivative along a curve (A.S5.9 helper): if `∇_z b_u(y)` exists
near `(s, z)` and is continuous at `(s, z)`, `γ(s) = z`, `γ'(s) = V` and
`(d/du) b_u(γ(u)) = a` at `u = s`, then `(u, y) ↦ b_u(y)` is differentiable at `(s, z)` with
derivative `(h, k) ↦ h (a - ∇b_s(z) V) + ∇b_s(z) k`. No differentiability of `γ` in its initial
point is used: `b_{s+h}(z+k) - b_s(z) = [b_{s+h}(z+k) - b_{s+h}(γ(s+h))] + [b_{s+h}(γ(s+h)) -
b_s(γ(s))]`, mean value inequality for the first bracket. -/
theorem hasFDerivAt_uncurry_of_hasDerivAt_along {b : ℝ → E → ℝ} {γ : ℝ → E} {s a : ℝ} {z Vz : E}
    (hd : ∀ᶠ p in 𝓝 (s, z), DifferentiableAt ℝ (b p.1) p.2)
    (hc : ContinuousAt (fun p : ℝ × E => fderiv ℝ (b p.1) p.2) (s, z))
    (hγ : HasDerivAt γ Vz s) (hγs : γ s = z)
    (ha : HasDerivAt (fun u => b u (γ u)) a s) :
    HasFDerivAt (fun p : ℝ × E => b p.1 p.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (a - fderiv ℝ (b s) z Vz)).coprod (fderiv ℝ (b s) z))
      (s, z) := by
  set L := fderiv ℝ (b s) z with hL
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := min 1 (ε / (3 + ‖Vz‖ + ‖L‖)) with hcdef
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcε : c * (3 + ‖Vz‖ + ‖L‖) ≤ ε := by
    have : c ≤ ε / (3 + ‖Vz‖ + ‖L‖) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hnear : ∀ᶠ p in 𝓝 (s, z), DifferentiableAt ℝ (b p.1) p.2 ∧
      ‖fderiv ℝ (b p.1) p.2 - L‖ < c := by
    refine hd.and ?_
    have := hc.eventually (Metric.ball_mem_nhds L hc0)
    filter_upwards [this] with p hp
    rwa [dist_eq_norm] at hp
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hγo := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hγ) hc0
  have hao := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 ha) hc0
  set R : ℝ := δ / (‖Vz‖ + 2) with hR
  have hR0 : 0 < R := by positivity
  have hsmall : ∀ᶠ q in 𝓝 (0 : ℝ × E), ‖q‖ < R := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × E) hR0] with q hq
    simpa using hq
  have hfst : Tendsto (fun q : ℝ × E => q.1) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_fst.tendsto (0 : ℝ × E))
  filter_upwards [hfst.eventually hγo, hfst.eventually hao, hsmall] with q h1 h2 h3
  obtain ⟨h, k⟩ := q
  simp only at h1 h2 h3 ⊢
  have hh : ‖h‖ ≤ ‖(h, k)‖ := norm_fst_le (h, k)
  have hk : ‖k‖ ≤ ‖(h, k)‖ := norm_snd_le (h, k)
  have hRδ : R ≤ δ := by
    rw [hR, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg Vz]
  -- the curve stays in the ball
  have hγh : ‖γ (s + h) - z‖ ≤ (‖Vz‖ + 1) * ‖h‖ := by
    have e : γ (s + h) - z = (γ (s + h) - γ s - h • Vz) + h • Vz := by rw [hγs]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    nlinarith [norm_nonneg h, norm_nonneg Vz]
  have hball : ∀ y, ‖y - z‖ < δ → (s + h, y) ∈ Metric.ball (s, z) δ := by
    intro y hy
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_lt ?_ hy
    simp only [add_sub_cancel_left]
    exact lt_of_le_of_lt hh (lt_of_lt_of_le h3 hRδ)
  have hy1 : ‖(z + k) - z‖ < δ := by
    rw [add_sub_cancel_left]; exact lt_of_le_of_lt hk (lt_of_lt_of_le h3 hRδ)
  have hy2 : ‖γ (s + h) - z‖ < δ := by
    refine lt_of_le_of_lt hγh ?_
    have : (‖Vz‖ + 1) * ‖h‖ < (‖Vz‖ + 2) * R := by
      have := lt_of_le_of_lt hh h3
      nlinarith [norm_nonneg Vz, norm_nonneg h]
    calc _ < (‖Vz‖ + 2) * R := this
      _ = δ := by rw [hR]; field_simp
  have hmv : ‖b (s + h) (z + k) - b (s + h) (γ (s + h)) - L ((z + k) - γ (s + h))‖ ≤
      c * ‖(z + k) - γ (s + h)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := Metric.ball z δ)
      (fun y hy => (hδp _ (hball y (by rwa [Metric.mem_ball, dist_eq_norm] at hy))).1)
      (fun y hy => (hδp _ (hball y (by rwa [Metric.mem_ball, dist_eq_norm] at hy))).2.le)
      (convex_ball z δ) ?_ ?_
    · rw [Metric.mem_ball, dist_eq_norm]; exact hy2
    · rw [Metric.mem_ball, dist_eq_norm]; exact hy1
  have hdist : ‖(z + k) - γ (s + h)‖ ≤ ‖k‖ + (‖Vz‖ + 1) * ‖h‖ := by
    have e : (z + k) - γ (s + h) = k - (γ (s + h) - z) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have e : b (s + h) (z + k) - b s z -
      (((1 : ℝ →L[ℝ] ℝ).smulRight (a - L Vz)).coprod L) (h, k) =
      (b (s + h) (z + k) - b (s + h) (γ (s + h)) - L ((z + k) - γ (s + h))) +
      (b (s + h) (γ (s + h)) - b s (γ s) - h • a) - L (γ (s + h) - γ s - h • Vz) := by
    have h1' : (1 : ℝ →L[ℝ] ℝ) h = h := rfl
    rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply, h1', hγs]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  have e2 : b ((s, z) + (h, k)).1 ((s, z) + (h, k)).2 = b (s + h) (z + k) := rfl
  rw [e2, e]
  have hL1 : ‖L (γ (s + h) - γ s - h • Vz)‖ ≤ ‖L‖ * (c * ‖h‖) :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hT1 := hmv.trans (mul_le_mul_of_nonneg_left hdist hc0.le)
  set X1 := b (s + h) (z + k) - b (s + h) (γ (s + h)) - L ((z + k) - γ (s + h))
  set X2 := b (s + h) (γ (s + h)) - b s (γ s) - h • a
  set X3 := L (γ (s + h) - γ s - h • Vz)
  have hsum : ‖X1 + X2 - X3‖ ≤ ‖X1‖ + ‖X2‖ + ‖X3‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le X1 X2) le_rfl)
  have hA : 0 ≤ c * (‖Vz‖ + 2 + ‖L‖) := by positivity
  have hk' := mul_le_mul_of_nonneg_left hk hc0.le
  have hh' := mul_le_mul_of_nonneg_left hh hA
  have hfin : c * (‖k‖ + (‖Vz‖ + 1) * ‖h‖) + c * ‖h‖ + ‖L‖ * (c * ‖h‖) ≤
      c * (3 + ‖Vz‖ + ‖L‖) * ‖(h, k)‖ := by
    have e4 : c * (‖k‖ + (‖Vz‖ + 1) * ‖h‖) + c * ‖h‖ + ‖L‖ * (c * ‖h‖) =
        c * ‖k‖ + c * (‖Vz‖ + 2 + ‖L‖) * ‖h‖ := by ring
    have e5 : c * (3 + ‖Vz‖ + ‖L‖) * ‖(h, k)‖ =
        c * ‖(h, k)‖ + c * (‖Vz‖ + 2 + ‖L‖) * ‖(h, k)‖ := by ring
    rw [e4, e5]
    exact add_le_add hk' hh'
  have hε' := mul_le_mul_of_nonneg_right hcε (norm_nonneg (h, k))
  linarith

end Generic
end CoulombCutoff
