module

public import CoulombCutoff.Long.S6Visits.SharpnessGlue
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Long.S6Visits.SharpnessMean
public import CoulombCutoff.Infra.Potential.CutoffError

/-!
# The deterministic lower bound for the remaining force error (rev3 L2154-2174; B.6.7)

`sharp_deterministic : SharpDeterministic`. On the cluster, if every particle stays within
`x η` of its characteristic on `[0, T]`, then the force on the displaced particle `q` from the
particles outside `S` must differ from the mean field by at least `(k-1)η/(25√k)` on `[0, t_k]`:
the group `S ∖ {q}` exerts a force of size `≈ (k-1) η/√k` along `ω e` in time `t_k`, which the
bounded displacement `x η` cannot absorb.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology Finset

/-- The Coulomb kernel is `ω`-Lipschitz away from the origin, with constant `6 / ‖b‖³`, on the
region `‖a - b‖ ≤ ‖b‖ / 10` (auxiliary to B.6.7). -/
lemma sharp_coulomb_sub_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {a b : Pos} (hb : 0 < ‖b‖)
    (hab : ‖a - b‖ ≤ ‖b‖ / 10) :
    ‖coulombKernel ω a - coulombKernel ω b‖ ≤ 6 * ‖a - b‖ / ‖b‖ ^ 3 := by
  have hω1 : |ω| = 1 := by rcases hω with rfl | rfl <;> norm_num
  have hK : ∀ x : Pos, coulombKernel ω x = ω • ((‖x‖ ^ 3)⁻¹ • x) := fun x => by
    rw [coulombKernel, smul_smul]
  set e' : ℝ := 9 / 10 * ‖b‖ with he'
  have he'pos : 0 < e' := by rw [he']; positivity
  have hna : e' ≤ ‖a‖ := by
    have := norm_sub_norm_le b a
    rw [norm_sub_rev] at this
    have h2 : ‖a‖ ≥ ‖b‖ - ‖a - b‖ := by linarith [norm_sub_norm_le b a, norm_sub_rev a b]
    rw [he']
    nlinarith
  have hnb : e' ≤ ‖b‖ := by rw [he']; nlinarith
  have hcab : (‖a‖ ^ 3)⁻¹ ≤ (e' ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ he'pos.le hna 3)
  have hdiff : |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ ≤ 3 * (e' ^ 3)⁻¹ * ‖a - b‖ := by
    have h := abs_inv_cube_sub_mul_le he'pos hna hnb
    have h2 : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    calc |(‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹| * ‖b‖ ≤ 3 * (e' ^ 3)⁻¹ * |‖a‖ - ‖b‖| := h
      _ ≤ 3 * (e' ^ 3)⁻¹ * ‖a - b‖ := by
        apply mul_le_mul_of_nonneg_left h2
        positivity
  have hF : ‖(‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b‖ ≤
      (e' ^ 3)⁻¹ * ‖a - b‖ + 3 * (e' ^ 3)⁻¹ * ‖a - b‖ := by
    have hsplit : (‖a‖ ^ 3)⁻¹ • a - (‖b‖ ^ 3)⁻¹ • b =
        (‖a‖ ^ 3)⁻¹ • (a - b) + ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹) • b := by
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hcab (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      have := hdiff
      nlinarith [norm_nonneg b, abs_nonneg ((‖a‖ ^ 3)⁻¹ - (‖b‖ ^ 3)⁻¹)]
  rw [hK a, hK b, ← smul_sub, norm_smul, Real.norm_eq_abs, hω1, one_mul]
  refine hF.trans ?_
  have hc : (e' ^ 3)⁻¹ = (1 / 0.729 : ℝ) * (‖b‖ ^ 3)⁻¹ := by
    rw [he']
    field_simp
    norm_num
  have hk : (e' ^ 3)⁻¹ * ‖a - b‖ + 3 * (e' ^ 3)⁻¹ * ‖a - b‖ = 4 * (e' ^ 3)⁻¹ * ‖a - b‖ := by
    ring
  rw [hk]
  have h4 : 4 * (e' ^ 3)⁻¹ ≤ 6 * (‖b‖ ^ 3)⁻¹ := by
    rw [hc]
    have : 0 < (‖b‖ ^ 3)⁻¹ := by positivity
    nlinarith
  rw [div_eq_mul_inv]
  calc 4 * (e' ^ 3)⁻¹ * ‖a - b‖ ≤ 6 * (‖b‖ ^ 3)⁻¹ * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    _ = 6 * ‖a - b‖ * (‖b‖ ^ 3)⁻¹ := by ring

/-- The kernel difference along a pair of trajectories (auxiliary to B.6.7): if `‖a - b‖ ≤ ε/5`
then `‖K_ε a - K_ε b‖ ≤ (6 C₀ + 5) ε / (ε + ‖b‖)³`. -/
lemma sharp_kernel_diff {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε) {a b : Pos} (hab : ‖a - b‖ ≤ ε / 5) :
    ‖Kε a - Kε b‖ ≤ (6 * C₀ + 5) * (ε / (ε + ‖b‖) ^ 3) := by
  by_cases hb2 : ‖b‖ ≤ 2 * ε
  · -- near the origin: the Lipschitz bound of the cutoff kernel
    have hL := hK.lipschitz a b
    have hs0 : 0 < (ε + ‖b‖) ^ 3 := by positivity
    have hsum : ε + ‖b‖ ≤ 3 * ε := by linarith [norm_nonneg b]
    have hs1 : (ε + ‖b‖) ^ 3 ≤ 27 * ε ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hsum 3
      nlinarith
    have hX : ε / (27 * ε ^ 3) ≤ ε / (ε + ‖b‖) ^ 3 := div_le_div_of_nonneg_left hε.le hs0 hs1
    have hLHS : C₀ * (ε ^ 3)⁻¹ * ‖a - b‖ ≤ C₀ * (ε ^ 3)⁻¹ * (ε / 5) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have hP : 0 ≤ (ε ^ 3)⁻¹ * ε := by positivity
    have e1 : ε / (27 * ε ^ 3) = (ε ^ 3)⁻¹ * ε / 27 := by
      field_simp
    have key : C₀ * (ε ^ 3)⁻¹ * (ε / 5) ≤ (6 * C₀ + 5) * (ε / (ε + ‖b‖) ^ 3) := by
      calc C₀ * (ε ^ 3)⁻¹ * (ε / 5) = (C₀ / 5) * ((ε ^ 3)⁻¹ * ε) := by ring
        _ ≤ ((6 * C₀ + 5) / 27) * ((ε ^ 3)⁻¹ * ε) := by
          apply mul_le_mul_of_nonneg_right _ hP
          linarith
        _ = (6 * C₀ + 5) * ((ε ^ 3)⁻¹ * ε / 27) := by ring
        _ = (6 * C₀ + 5) * (ε / (27 * ε ^ 3)) := by rw [e1]
        _ ≤ (6 * C₀ + 5) * (ε / (ε + ‖b‖) ^ 3) :=
          mul_le_mul_of_nonneg_left hX (by linarith)
    exact (hL.trans hLHS).trans key
  · -- away from the origin: the Coulomb kernel itself
    push_neg at hb2
    have hbε : ε ≤ ‖b‖ := by linarith
    have hb0 : 0 < ‖b‖ := by linarith
    have hab' : ‖a - b‖ ≤ ‖b‖ / 10 := by linarith
    have ha : ε ≤ ‖a‖ := by
      have h1 : ‖b‖ - ‖a‖ ≤ ‖b - a‖ := norm_sub_norm_le b a
      rw [norm_sub_rev b a] at h1
      linarith
    rw [hK.eq_outside a ha, hK.eq_outside b hbε]
    have h1 := sharp_coulomb_sub_le hω hb0 hab'
    have hX0 : 0 < ‖b‖ ^ 3 := by positivity
    have hY : (ε + ‖b‖) ^ 3 ≤ 27 / 8 * ‖b‖ ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) (show ε + ‖b‖ ≤ 3 / 2 * ‖b‖ by linarith) 3
      nlinarith
    have hY0 : 0 < (ε + ‖b‖) ^ 3 := by positivity
    have hg : 8 * ε / (27 * ‖b‖ ^ 3) ≤ ε / (ε + ‖b‖) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) hY0]
      nlinarith
    have hA1 : 6 * ‖a - b‖ / ‖b‖ ^ 3 ≤ 6 / 5 * ε / ‖b‖ ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) hX0.le
    have hA2 : 6 / 5 * ε / ‖b‖ ^ 3 ≤ (6 * C₀ + 5) * (ε / (ε + ‖b‖) ^ 3) := by
      have hq : 8 * ε / (27 * ‖b‖ ^ 3) = 8 / 27 * (ε / ‖b‖ ^ 3) := by
        field_simp
      have hr : 6 / 5 * ε / ‖b‖ ^ 3 ≤ 5 * (ε / (ε + ‖b‖) ^ 3) := by
        have hz : 0 ≤ ε / ‖b‖ ^ 3 := by positivity
        have hz2 : ε / (ε + ‖b‖) ^ 3 ≥ 8 / 27 * (ε / ‖b‖ ^ 3) := by
          rw [← hq]; exact hg
        have e2 : 6 / 5 * ε / ‖b‖ ^ 3 = 6 / 5 * (ε / ‖b‖ ^ 3) := by ring
        rw [e2]
        nlinarith
      have hC' : 5 * (ε / (ε + ‖b‖) ^ 3) ≤ (6 * C₀ + 5) * (ε / (ε + ‖b‖) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      exact hr.trans hC'
    exact h1.trans (hA1.trans hA2)

/-- The mean value inequality on `[0, τ]` (auxiliary to B.6.7). -/
lemma sharp_mv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g g' : ℝ → V} {τ B t : ℝ}
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖g' s‖ ≤ B) (ht : t ∈ Set.Icc (0 : ℝ) τ) :
    ‖g t - g 0‖ ≤ B * t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) τ := ⟨le_refl 0, ht.1.trans ht.2⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (s := Set.Icc (0 : ℝ) τ) (x := 0) (y := t)
    (fun s hs => (hd s hs).hasDerivWithinAt) hb (convex_Icc 0 τ) h0 ht
  simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using h

/-- The field `selfField` is Lipschitz with the constant of the VP bounds (auxiliary). -/
lemma sharp_field_lip {ω : ℝ} {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {n T C α : ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hb : VPBoundsLong ω W n f φ T C α)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (x y : Pos) :
    ‖selfField ω f t x - selfField ω f t y‖ ≤ C * ‖x - y‖ := by
  have hd : ∀ z, DifferentiableAt ℝ (selfField ω f t) z := fun z =>
    ((hb.field_contDiff t ht).differentiable (by norm_num)) z
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => hb.fderiv_field_le t ht z) convex_univ (Set.mem_univ x) (Set.mem_univ y)

/-- The group term: a particle at `x` with `‖x - 2εe‖ ≤ ε/4` pulls with `⟨ωe, K x⟩ ≥ (3/20) ε⁻²`
(auxiliary to B.6.7). -/
lemma sharp_group_pair {ω ε : ℝ} (hω : ω = 1 ∨ ω = -1) (hε : 0 < ε) {e : Pos} (he : ‖e‖ = 1)
    {x : Pos} (hx : ‖x - (2 * ε) • e‖ ≤ ε / 4) :
    ε ≤ ‖x‖ ∧ 3 / 20 * (ε ^ 2)⁻¹ ≤ inner ℝ (ω • e) (coulombKernel ω x) := by
  have hω2 : ω ^ 2 = 1 := by rcases hω with rfl | rfl <;> norm_num
  set y : Pos := x - (2 * ε) • e with hy
  have hxy : x = (2 * ε) • e + y := by rw [hy]; abel
  have hiny : |inner ℝ e y| ≤ ε / 4 := by
    have := abs_real_inner_le_norm e y
    rw [he, one_mul] at this
    linarith
  have hin : inner ℝ e x = 2 * ε + inner ℝ e y := by
    rw [hxy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hlo : 7 * ε / 4 ≤ inner ℝ e x := by
    rw [hin]
    linarith [(abs_le.1 hiny).1]
  have hnx : ‖x‖ ≤ 9 * ε / 4 := by
    have h1 : ‖x‖ ≤ ‖(2 * ε) • e‖ + ‖y‖ := by rw [hxy]; exact norm_add_le _ _
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)] at h1
    linarith
  have hcs : |inner ℝ e x| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm e x
    rwa [he, one_mul] at this
  have hxε : ε ≤ ‖x‖ := by
    have := (abs_le.1 hcs).2
    linarith [(abs_le.1 hcs).1]
  have hx0 : 0 < ‖x‖ := by linarith
  refine ⟨hxε, ?_⟩
  rw [coulombKernel, real_inner_smul_left, real_inner_smul_right]
  have hcoef : ω * (ω * (‖x‖ ^ 3)⁻¹ * inner ℝ e x) = (‖x‖ ^ 3)⁻¹ * inner ℝ e x := by
    have : ω * (ω * (‖x‖ ^ 3)⁻¹ * inner ℝ e x) = ω ^ 2 * ((‖x‖ ^ 3)⁻¹ * inner ℝ e x) := by ring
    rw [this, hω2, one_mul]
  rw [hcoef]
  have hc : ((9 * ε / 4) ^ 3)⁻¹ ≤ (‖x‖ ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hx0.le hnx 3)
  have hpos : 0 ≤ 7 * ε / 4 := by linarith
  calc 3 / 20 * (ε ^ 2)⁻¹ ≤ ((9 * ε / 4) ^ 3)⁻¹ * (7 * ε / 4) := by
        have hh : 3 / 20 * (ε ^ 2)⁻¹ ≤ 448 / 2916 * (ε ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have he2 : ((9 * ε / 4) ^ 3)⁻¹ * (7 * ε / 4) = 448 / 2916 * (ε ^ 2)⁻¹ := by
          field_simp
          ring
        rw [he2]
        exact hh
    _ ≤ (‖x‖ ^ 3)⁻¹ * inner ℝ e x :=
        mul_le_mul hc hlo (by linarith) (by positivity)

/-- An ODE comparison on `[0, τ]` (auxiliary to B.6.7): if `h' ≥ m - I` with `I` continuous,
then `m τ - h τ ≤ ∫_0^τ I`. -/
lemma sharp_ode_lower {h h' I : ℝ → ℝ} {τ m : ℝ} (hτ : 0 ≤ τ)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt h (h' s) s)
    (hl : ∀ s ∈ Set.Icc (0 : ℝ) τ, m - I s ≤ h' s)
    (hI : ContinuousOn I (Set.Icc 0 τ)) (h0 : h 0 = 0) :
    m * τ - h τ ≤ ∫ s in (0 : ℝ)..τ, I s := by
  have hIi : IntervalIntegrable I MeasureTheory.volume 0 τ :=
    (hI.mono (by rw [Set.uIcc_of_le hτ])).intervalIntegrable
  have hhc : ContinuousOn h (Set.Icc 0 τ) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  set F : ℝ → ℝ := fun t => h t - m * t + ∫ s in (0 : ℝ)..t, I s with hF
  have hIint : IntegrableOn I (Set.uIcc 0 τ) MeasureTheory.volume := by
    rw [Set.uIcc_of_le hτ]; exact hI.integrableOn_Icc
  have hFc : ContinuousOn F (Set.Icc 0 τ) := by
    apply ContinuousOn.add
    · exact hhc.sub (ContinuousOn.mul continuousOn_const continuousOn_id)
    · have := intervalIntegral.continuousOn_primitive_interval hIint
      rw [Set.uIcc_of_le hτ] at this
      exact this
  have hmono : MonotoneOn F (Set.Icc 0 τ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ) hFc
      (f' := fun s => h' s - m + I s)
    · intro s hs
      rw [interior_Icc] at hs
      have hs' : s ∈ Set.Icc (0 : ℝ) τ := Set.Ioo_subset_Icc_self hs
      have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 τ := by
        rw [Set.uIcc_of_le hs.1.le]
        exact Set.Icc_subset_Icc le_rfl hs.2.le
      have hint : IntervalIntegrable I MeasureTheory.volume 0 s :=
        (hI.mono hsub).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter I (nhds s) MeasureTheory.volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hI.mono Set.Ioo_subset_Icc_self) s hs
      have hcont : ContinuousAt I s :=
        hI.continuousAt (Icc_mem_nhds hs.1 hs.2)
      have hJ : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, I u) (I s) s :=
        intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
      have hG := ((hd s hs').sub ((hasDerivAt_id s).const_mul m)).add hJ
      have hG' : HasDerivAt F (h' s - m * 1 + I s) s := hG
      rw [mul_one] at hG'
      exact hG'.hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have := hl s (Set.Ioo_subset_Icc_self hs)
      linarith
  have hF0 : F 0 ≤ F τ := hmono ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
  simp only [hF, intervalIntegral.integral_same, h0] at hF0
  linarith

/-- Two reference trajectories (auxiliary to B.6.7): the separation `A` and the velocity
difference `V` on `[0, τ]` with `‖G‖ ≤ C ‖A‖`, `V' = G`, `A' = V` satisfy a bound on
`‖A t - A 0‖` in terms of the initial data, provided `C τ² ≤ 1/2`. -/
lemma sharp_ref_sep {A V G : ℝ → Pos} {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hCτ : C * τ ^ 2 ≤ 1 / 2)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt A (V s) s)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt V (G s) s)
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖G s‖ ≤ C * ‖A s‖) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) :
    ‖A t - A 0‖ ≤ τ * ‖V 0‖ + 2 * C * τ ^ 2 * (‖A 0‖ + τ * ‖V 0‖) := by
  have hne : (Set.Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ⟩
  have hcA : ContinuousOn A (Set.Icc 0 τ) := fun s hs =>
    (hA s hs).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hmax⟩ := (isCompact_Icc).exists_isMaxOn hne hcA.norm
  have hMb : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖A s‖ ≤ ‖A r‖ := fun s hs => hmax hs
  have hM0 : 0 ≤ ‖A r‖ := norm_nonneg _
  have hCM : 0 ≤ C * ‖A r‖ := mul_nonneg hC hM0
  have hVb : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖V s - V 0‖ ≤ (C * ‖A r‖) * s := fun s hs =>
    sharp_mv hV (fun s' hs' => (hG s' hs').trans (mul_le_mul_of_nonneg_left (hMb s' hs') hC)) hs
  have hVn : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖V s‖ ≤ ‖V 0‖ + C * ‖A r‖ * τ := fun s hs => by
    have h1 := hVb s hs
    have h2 : C * ‖A r‖ * s ≤ C * ‖A r‖ * τ := mul_le_mul_of_nonneg_left hs.2 hCM
    have h3 := norm_add_le (V s - V 0) (V 0)
    rw [sub_add_cancel] at h3
    linarith
  have hAb : ‖A t - A 0‖ ≤ (‖V 0‖ + C * ‖A r‖ * τ) * t :=
    sharp_mv hA hVn ht
  have hB0 : 0 ≤ ‖V 0‖ + C * ‖A r‖ * τ := add_nonneg (norm_nonneg _) (mul_nonneg hCM hτ)
  have hMbound : ‖A r‖ ≤ ‖A 0‖ + τ * ‖V 0‖ + C * τ ^ 2 * ‖A r‖ := by
    have h1 := sharp_mv hA hVn hr
    have h2 : (‖V 0‖ + C * ‖A r‖ * τ) * r ≤ (‖V 0‖ + C * ‖A r‖ * τ) * τ :=
      mul_le_mul_of_nonneg_left hr.2 hB0
    have h3 := norm_add_le (A r - A 0) (A 0)
    rw [sub_add_cancel] at h3
    have h4 : (‖V 0‖ + C * ‖A r‖ * τ) * τ = τ * ‖V 0‖ + C * τ ^ 2 * ‖A r‖ := by ring
    linarith
  have hM2 : ‖A r‖ ≤ 2 * (‖A 0‖ + τ * ‖V 0‖) := by
    have hX : 0 ≤ ‖A 0‖ + τ * ‖V 0‖ := add_nonneg (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))
    have hk : 1 / 2 ≤ 1 - C * τ ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hk hM0]
  have h5 := hAb
  have h6 : (‖V 0‖ + C * ‖A r‖ * τ) * t ≤ (‖V 0‖ + C * ‖A r‖ * τ) * τ :=
    mul_le_mul_of_nonneg_left ht.2 hB0
  have h7 : C * τ ^ 2 * ‖A r‖ ≤ C * τ ^ 2 * (2 * (‖A 0‖ + τ * ‖V 0‖)) :=
    mul_le_mul_of_nonneg_left hM2 (mul_nonneg hC (sq_nonneg τ))
  have h8 : (‖V 0‖ + C * ‖A r‖ * τ) * τ = τ * ‖V 0‖ + C * τ ^ 2 * ‖A r‖ := by ring
  have h9 : 2 * C * τ ^ 2 * (‖A 0‖ + τ * ‖V 0‖) = C * τ ^ 2 * (2 * (‖A 0‖ + τ * ‖V 0‖)) := by
    ring
  linarith

/-- The squared cutoff scale relation `η² (N ε) = 1` (auxiliary to B.6.7). -/
lemma sharp_eta_sq_mul (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    etaScale β N ^ 2 * ((N : ℝ) * cutoffScale β N) = 1 := by
  have hx0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hx0 _
  have hxε : 0 < (N : ℝ) * cutoffScale β N := mul_pos hx0 hε0
  unfold etaScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hxε.le]
  norm_num [Real.rpow_neg_one]
  field_simp

/-- The squared ratio `τ² = N^{1-3β}/k` of the cluster time (auxiliary to B.6.7). -/
lemma sharp_tau_sq (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k) :
    (cutoffScale β N / (etaScale β N * Real.sqrt k)) ^ 2 = (N : ℝ) ^ (1 - 3 * β) / k := by
  have hx0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hx0 _
  have hη0 : 0 < etaScale β N := by
    unfold etaScale; exact Real.rpow_pos_of_pos (mul_pos hx0 hε0) _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hηε := sharp_eta_sq_mul β hN
  have hε3 : (N : ℝ) * cutoffScale β N ^ 3 = (N : ℝ) ^ (1 - 3 * β) := by
    unfold cutoffScale
    have h1 : (1 - 3 * β) = 1 + (-β) * ((3 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_add hx0, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  rw [div_pow, mul_pow, Real.sq_sqrt hk0.le, ← hε3]
  rw [div_eq_div_iff (by positivity) hk0.ne']
  linear_combination (-(cutoffScale β N ^ 2 * (k : ℝ))) * hηε

/-- The cluster time tends to zero: eventually `τ² ≤ c` (auxiliary to B.6.7). -/
lemma sharp_tau_small {β : ℝ} (hβ : 1 / 2 ≤ β) (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (cutoffScale β N / (etaScale β N * Real.sqrt k)) ^ 2 ≤ c := by
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - 3 * β)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 * β - 1 by linarith)
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    have h3 : (fun N : ℕ => (N : ℝ) ^ (1 - 3 * β)) =
        (fun x : ℝ => x ^ (-(3 * β - 1))) ∘ (fun N : ℕ => (N : ℝ)) := by
      funext N
      simp only [Function.comp]
      congr 1
      ring
    rw [h3]
    exact h2
  filter_upwards [(tendsto_order.1 hT).2 c hc, Filter.eventually_ge_atTop 1] with N hN1 hN
  rw [sharp_tau_sq β hN k hk]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnn : 0 ≤ (N : ℝ) ^ (1 - 3 * β) := Real.rpow_nonneg (by
    exact Nat.cast_nonneg N) _
  calc (N : ℝ) ^ (1 - 3 * β) / k ≤ (N : ℝ) ^ (1 - 3 * β) :=
        div_le_self hnn hk1
    _ ≤ c := hN1.le

/-- Splitting the force sum over `univ.erase q` into the group `S.erase q` and `Sᶜ`. -/
lemma sharp_sum_split {N : ℕ} (S : Finset (Fin N)) (q : Fin N) (hq : q ∈ S)
    {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ j ∈ Finset.univ.erase q, f j = ∑ j ∈ S.erase q, f j + ∑ j ∈ Sᶜ, f j := by
  have hset : Finset.univ.erase q = S.erase q ∪ Sᶜ := by
    ext j
    by_cases hj : j = q
    · subst hj; simp [hq]
    · by_cases hjS : j ∈ S <;> simp [hj, hjS]
  rw [hset, Finset.sum_union]
  exact Finset.disjoint_left.2 fun x hx hx' =>
    (Finset.mem_compl.1 hx') (Finset.mem_of_mem_erase hx)

/-- The cluster separations of a particle `j ∈ S` from the displaced particle `q`
(auxiliary to B.6.7). -/
lemma sharp_cluster_sep {N : ℕ} {z₀ : Phase} {r δ ε η : ℝ} {e : Pos}
    {S : Finset (Fin N)} {p q : Fin N} {Z : Config N}
    (hZ : Z ∈ sharpCluster z₀ r δ ε η e S p q) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (_hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {j : Fin N} (hj : j ∈ S) (hjq : j ≠ q) :
    ‖(Z q).1 - (Z j).1 - (2 * ε) • e‖ ≤ 2 * δ * ε ∧ ‖(Z q).2 - (Z j).2‖ ≤ 2 * δ * η := by
  have hZ' := hZ.2
  have h1 := hZ' q hq (Ne.symm hpq)
  rw [if_pos rfl] at h1
  by_cases hjp : j = p
  · rw [hjp]
    refine ⟨by linarith [h1.1, mul_nonneg hδ hε], by linarith [h1.2, mul_nonneg hδ hη]⟩
  · have h2 := hZ' j hj hjp
    rw [if_neg hjq, sub_zero] at h2
    have e1 : (Z q).1 - (Z j).1 - (2 * ε) • e =
        ((Z q).1 - (Z p).1 - (2 * ε) • e) - ((Z j).1 - (Z p).1) := by abel
    have e2 : (Z q).2 - (Z j).2 = ((Z q).2 - (Z p).2) - ((Z j).2 - (Z p).2) := by abel
    refine ⟨?_, ?_⟩
    · rw [e1]
      have := norm_sub_le ((Z q).1 - (Z p).1 - (2 * ε) • e) ((Z j).1 - (Z p).1)
      linarith [h1.1, h2.1]
    · rw [e2]
      have := norm_sub_le ((Z q).2 - (Z p).2) ((Z j).2 - (Z p).2)
      linarith [h1.2, h2.2]

/-- The derivative of the first component of a curve in phase space (auxiliary). -/
lemma sharp_fst_deriv {g : ℝ → Phase} {g' : Phase} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).1) g'.1 t := by
  exact hasFDerivAt_fst.comp_hasDerivAt t h

/-- The derivative of the second component of a curve in phase space (auxiliary). -/
lemma sharp_snd_deriv {g : ℝ → Phase} {g' : Phase} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).2) g'.2 t := by
  exact hasFDerivAt_snd.comp_hasDerivAt t h

/-- The fixed-`N` core of `sharp_deterministic` (auxiliary to B.6.7, rev3 L2154-2174). -/
lemma sharp_core {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) {N : ℕ} {Kε : Pos → Pos} {C₀ ε η : ℝ}
    (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ)
    (hε : 0 < ε) (hη : 0 < η) (hηε : η ^ 2 * ((N : ℝ) * ε) = 1)
    {S : Finset (Fin N)} {k : ℕ} (hk : 2 ≤ k) (hS : S.card = k) {p q : Fin N}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {z₀ : Phase} {r : ℝ} {e : Pos} (he : ‖e‖ = 1)
    {Z₀ : Config N} (hZ : Z₀ ∈ sharpCluster z₀ r (1 / 200) ε η e S p q)
    {T C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ C * ‖x - y‖)
    (hτT : ε / (η * Real.sqrt k) ≤ T)
    (hCτ : C * (ε / (η * Real.sqrt k)) ^ 2 ≤ 1 / 1600)
    (hdisp : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤
      ((k : ℝ) - 1) / (10 * Real.sqrt k) * η) :
    ENNReal.ofReal (((k : ℝ) - 1) / (25 * Real.sqrt k) * η) ≤
      sharpRem ω f φ Kε (6 * |C₀| + 5) ε (ε / (η * Real.sqrt k)) S q Z₀ := by
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hsk : 1 ≤ Real.sqrt k := by
    have := Real.sqrt_le_sqrt hk1'
    rwa [Real.sqrt_one] at this
  have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by positivity)
  have hsk0 : 0 < Real.sqrt k := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast q.pos
  have hu1 : ‖ω • e‖ = 1 := by
    rcases hω with rfl | rfl <;> simp [he]
  have hK' : IsCutoffKernel ω ε |C₀| Kε :=
    { odd := hK.odd
      eq_outside := hK.eq_outside
      lipschitz := fun x y => (hK.lipschitz x y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          (by positivity)) (norm_nonneg _)) }
  have hcont := sharp_integrand_continuous hω hf hφ hK.continuous (6 * |C₀| + 5) ε hε S q
  have hφ0 : ∀ z, φ 0 0 z = z := hφ.self 0
  have hΦ0 : ∀ Z, Φ 0 Z = Z := hΦ.zero
  have hph : ∀ a b : Phase, ‖a.2 - b.2‖ ≤ phaseDist a b := fun a b => by
    unfold phaseDist
    linarith [norm_nonneg (a.1 - b.1)]
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = ε / (η * Real.sqrt k) := ⟨_, rfl⟩
  rw [← hτdef] at hτT hCτ ⊢
  have hτ0 : 0 < τ := by rw [hτdef]; exact div_pos hε (mul_pos hη hsk0)
  have hτ0' : 0 ≤ τ := hτ0.le
  have hτη : τ * η = ε / Real.sqrt k := by rw [hτdef]; field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((k : ℝ) - 1) / (10 * Real.sqrt k) * η := ⟨_, rfl⟩
  have hdisp' : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ B := fun i t ht => by
    rw [hB]; exact hdisp i t ht
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hη.le
  -- the position error bound: `B τ ≤ ε/10`
  have hBτ : B * τ ≤ ε / 10 := by
    have e1 : B * τ = (((k : ℝ) - 1) / (10 * Real.sqrt k)) * (τ * η) := by rw [hB]; ring
    rw [e1, hτη, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    have key : ε * (10 * Real.sqrt k * Real.sqrt k) = 10 * k * ε := by
      rw [show 10 * Real.sqrt k * Real.sqrt k = 10 * (Real.sqrt k * Real.sqrt k) by ring, hsq]
      ring
    rw [key]
    nlinarith [hε]
  -- the derivative data of the flows and the characteristics
  have hflow_fst : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (fun s => (Φ s Z₀ i).1) ((Φ t Z₀ i).2) t := fun i t =>
    sharp_fst_deriv (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) i)
  have hflow_snd : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (fun s => (Φ s Z₀ i).2) (particleForce Kε (Φ t Z₀) i) t := fun i t =>
    sharp_snd_deriv (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) i)
  have hchar_fst : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (fun s => (φ s 0 (Z₀ i)).1) ((φ t 0 (Z₀ i)).2) t := fun i t =>
    sharp_fst_deriv (hφ.deriv 0 (Z₀ i) t)
  have hchar_snd : ∀ i : Fin N, ∀ t : ℝ,
      HasDerivAt (fun s => (φ s 0 (Z₀ i)).2) (selfField ω f t (φ t 0 (Z₀ i)).1) t :=
    fun i t => sharp_snd_deriv (hφ.deriv 0 (Z₀ i) t)
  -- every particle stays within `ε/10` of its characteristic on `[0, τ]`
  have hpos : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖(Φ t Z₀ i).1 - (φ t 0 (Z₀ i)).1‖ ≤ ε / 10 := by
    intro i t ht
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt
        (fun s => (Φ s Z₀ i).1 - (φ s 0 (Z₀ i)).1) ((Φ s Z₀ i).2 - (φ s 0 (Z₀ i)).2) s :=
      fun s _ => (hflow_fst i s).sub (hchar_fst i s)
    have hb : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖(Φ s Z₀ i).2 - (φ s 0 (Z₀ i)).2‖ ≤ B :=
      fun s hs => (hph _ _).trans (hdisp' i s ⟨hs.1, hs.2.trans hτT⟩)
    have hmv := sharp_mv (g := fun s => (Φ s Z₀ i).1 - (φ s 0 (Z₀ i)).1)
      (g' := fun s => (Φ s Z₀ i).2 - (φ s 0 (Z₀ i)).2) hd hb ht
    simp only [hΦ0, hφ0, sub_self, sub_zero] at hmv
    have htB : B * t ≤ B * τ := mul_le_mul_of_nonneg_left ht.2 hB0
    linarith
  -- the displacement of the cluster separations (cluster geometry along `[0, τ]`)
  have hrefsep : ∀ j ∈ S.erase q, ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) - (2 * ε) • e‖ ≤ ε / 40 := by
    intro j hjS t ht
    have hj : j ∈ S := Finset.mem_of_mem_erase hjS
    have hjq : j ≠ q := Finset.ne_of_mem_erase hjS
    obtain ⟨hcl1, hcl2⟩ := sharp_cluster_sep hZ (by norm_num) hε.le hη.le hp hq hpq hj hjq
    have hA : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt
        (fun s => (φ s 0 (Z₀ q)).1 - (φ s 0 (Z₀ j)).1) ((φ s 0 (Z₀ q)).2 - (φ s 0 (Z₀ j)).2) s :=
      fun s _ => (hchar_fst q s).sub (hchar_fst j s)
    have hV : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt
        (fun s => (φ s 0 (Z₀ q)).2 - (φ s 0 (Z₀ j)).2)
        (selfField ω f s (φ s 0 (Z₀ q)).1 - selfField ω f s (φ s 0 (Z₀ j)).1) s :=
      fun s _ => (hchar_snd q s).sub (hchar_snd j s)
    have hG : ∀ s ∈ Set.Icc (0 : ℝ) τ,
        ‖selfField ω f s (φ s 0 (Z₀ q)).1 - selfField ω f s (φ s 0 (Z₀ j)).1‖ ≤
          C * ‖(φ s 0 (Z₀ q)).1 - (φ s 0 (Z₀ j)).1‖ := fun s hs =>
      hLip s ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ _
    have hres := sharp_ref_sep hC hτ0' (by linarith [hCτ]) hA hV hG t ht
    simp only [hφ0] at hres
    have hV0 : ‖(Z₀ q).2 - (Z₀ j).2‖ ≤ η / 100 := by linarith [hcl2]
    have h2e : ‖(2 * ε) • e‖ = 2 * ε := by
      rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
    have hA0 : ‖(Z₀ q).1 - (Z₀ j).1‖ ≤ 2 * ε + ε / 100 := by
      have h3 := norm_add_le ((Z₀ q).1 - (Z₀ j).1 - (2 * ε) • e) ((2 * ε) • e)
      rw [sub_add_cancel, h2e] at h3
      linarith [hcl1]
    have hVτ : τ * ‖(Z₀ q).2 - (Z₀ j).2‖ ≤ ε / 100 := by
      have h1 : τ * ‖(Z₀ q).2 - (Z₀ j).2‖ ≤ τ * (η / 100) :=
        mul_le_mul_of_nonneg_left hV0 hτ0'
      have h2 : τ * (η / 100) = (ε / Real.sqrt k) / 100 := by rw [← hτη]; ring
      have h3 : ε / Real.sqrt k ≤ ε := div_le_self hε.le hsk
      linarith
    have hX : ‖(Z₀ q).1 - (Z₀ j).1‖ + τ * ‖(Z₀ q).2 - (Z₀ j).2‖ ≤ 4 * ε := by linarith
    have hcC : 0 ≤ 2 * C * τ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg τ)
    have hXb : 2 * C * τ ^ 2 * (‖(Z₀ q).1 - (Z₀ j).1‖ + τ * ‖(Z₀ q).2 - (Z₀ j).2‖)
        ≤ ε / 200 := by
      have h1 := mul_le_mul_of_nonneg_left hX hcC
      have h2 : 2 * C * τ ^ 2 * (4 * ε) = 8 * ε * (C * τ ^ 2) := by ring
      have h3 : 8 * ε * (C * τ ^ 2) ≤ 8 * ε * (1 / 1600) :=
        mul_le_mul_of_nonneg_left hCτ (by linarith)
      linarith
    have hAt : ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1 - ((Z₀ q).1 - (Z₀ j).1)‖ ≤
        ε / 100 + ε / 200 := by
      linarith [hres, hVτ, hXb]
    have e3 : ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) - (2 * ε) • e =
        ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1 - ((Z₀ q).1 - (Z₀ j).1)) +
          (((Z₀ q).1 - (Z₀ j).1) - (2 * ε) • e) := by abel
    rw [e3]
    have h4 := norm_add_le (((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1 - ((Z₀ q).1 - (Z₀ j).1)))
      (((Z₀ q).1 - (Z₀ j).1) - (2 * ε) • e)
    linarith [hcl1]
  -- true separations stay within `ε/4` of `2εe`
  have hsepT : ∀ j ∈ S.erase q, ∀ t ∈ Set.Icc (0 : ℝ) τ,
      ‖((Φ t Z₀ q).1 - (Φ t Z₀ j).1) - (2 * ε) • e‖ ≤ ε / 4 := by
    intro j hjS t ht
    have hA := hrefsep j hjS t ht
    have e1 : ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) - (2 * ε) • e =
        (((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) - (2 * ε) • e) +
          (((Φ t Z₀ q).1 - (φ t 0 (Z₀ q)).1) - ((Φ t Z₀ j).1 - (φ t 0 (Z₀ j)).1)) := by abel
    rw [e1]
    have h4 := norm_add_le (((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) - (2 * ε) • e)
      (((Φ t Z₀ q).1 - (φ t 0 (Z₀ q)).1) - ((Φ t Z₀ j).1 - (φ t 0 (Z₀ j)).1))
    have h5 := norm_sub_le ((Φ t Z₀ q).1 - (φ t 0 (Z₀ q)).1) ((Φ t Z₀ j).1 - (φ t 0 (Z₀ j)).1)
    have h6 := hpos q t ht
    have h7 := hpos j t ht
    linarith
  -- the group pull of particle `j` on `q` along `ω e`
  have hgr : ∀ j ∈ S.erase q, ∀ t ∈ Set.Icc (0 : ℝ) τ,
      3 / 20 * (ε ^ 2)⁻¹ ≤ inner ℝ (ω • e) (Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1)) := by
    intro j hjS t ht
    obtain ⟨hxε, hin⟩ := sharp_group_pair hω hε he (hsepT j hjS t ht)
    rw [hK.eq_outside _ hxε]
    exact hin
  have hcard : (((S.erase q).card : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hq, hS, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (N : ℝ)⁻¹ * (((k : ℝ) - 1) * (3 / 20 * (ε ^ 2)⁻¹)) :=
    ⟨_, rfl⟩
  have hGlow : ∀ t ∈ Set.Icc (0 : ℝ) τ, m ≤ inner ℝ (ω • e)
      ((N : ℝ)⁻¹ • ∑ j ∈ S.erase q, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1)) := by
    intro t ht
    rw [real_inner_smul_right, inner_sum, hm]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hNpos.le)
    calc ((k : ℝ) - 1) * (3 / 20 * (ε ^ 2)⁻¹)
        = ∑ _j ∈ S.erase q, 3 / 20 * (ε ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ S.erase q, inner ℝ (ω • e) (Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1)) :=
          Finset.sum_le_sum fun j hj => hgr j hj t ht
  -- the derivative of the velocity error of `q` along `ω e`
  have hD : ∀ t : ℝ, HasDerivAt (fun s => inner ℝ (ω • e) ((Φ s Z₀ q).2 - (φ s 0 (Z₀ q)).2))
      (inner ℝ (ω • e) (particleForce Kε (Φ t Z₀) q - selfField ω f t (φ t 0 (Z₀ q)).1)) t := by
    intro t
    have h := HasDerivAt.inner ℝ (hasDerivAt_const t (ω • e))
      ((hflow_snd q t).sub (hchar_snd q t))
    convert h using 1
    simp
  have hsplit : ∀ t : ℝ, particleForce Kε (Φ t Z₀) q =
      (N : ℝ)⁻¹ • ∑ j ∈ S.erase q, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) +
        (N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) := by
    intro t
    unfold particleForce
    rw [sharp_sum_split S q hq, smul_add]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      m - sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ t ≤
        inner ℝ (ω • e) (particleForce Kε (Φ t Z₀) q - selfField ω f t (φ t 0 (Z₀ q)).1) := by
    intro t ht
    have hG := hGlow t ht
    have hOO : ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
        (N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1)‖ ≤
        (6 * |C₀| + 5) * ((N : ℝ)⁻¹ *
          ∑ j ∈ Sᶜ, ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) := by
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hNpos)]
      have hterm : ∀ j ∈ Sᶜ, ‖Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
          Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1)‖ ≤
          (6 * |C₀| + 5) * (ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) := by
        intro j _
        apply sharp_kernel_diff hω hε (abs_nonneg C₀) hK'
        have e4 : ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) - ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) =
            ((Φ t Z₀ q).1 - (φ t 0 (Z₀ q)).1) - ((Φ t Z₀ j).1 - (φ t 0 (Z₀ j)).1) := by abel
        rw [e4]
        have := norm_sub_le ((Φ t Z₀ q).1 - (φ t 0 (Z₀ q)).1)
          ((Φ t Z₀ j).1 - (φ t 0 (Z₀ j)).1)
        linarith [hpos q t ht, hpos j t ht]
      calc (N : ℝ)⁻¹ * ‖∑ j ∈ Sᶜ, (Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
              Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1))‖
          ≤ (N : ℝ)⁻¹ * ∑ j ∈ Sᶜ, ‖Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
              Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Sᶜ, (6 * |C₀| + 5) *
              (ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 hNpos.le)
        _ = (6 * |C₀| + 5) * ((N : ℝ)⁻¹ *
              ∑ j ∈ Sᶜ, ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) := by
            rw [← Finset.mul_sum]; ring
    have hOt : ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
        selfField ω f t (φ t 0 (Z₀ q)).1‖ ≤
        ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) -
          selfField ω f t (φ t 0 (Z₀ q)).1‖ +
        (6 * |C₀| + 5) * ((N : ℝ)⁻¹ *
          ∑ j ∈ Sᶜ, ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) := by
      have h1 := norm_add_le ((N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
          (N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1))
        ((N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) -
          selfField ω f t (φ t 0 (Z₀ q)).1)
      rw [sub_add_sub_cancel] at h1
      linarith [hOO]
    have hlow := abs_real_inner_le_norm (ω • e) ((N : ℝ)⁻¹ • ∑ j ∈ Sᶜ,
        Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) - selfField ω f t (φ t 0 (Z₀ q)).1)
    rw [hu1, one_mul] at hlow
    have hdec : particleForce Kε (Φ t Z₀) q - selfField ω f t (φ t 0 (Z₀ q)).1 =
        ((N : ℝ)⁻¹ • ∑ j ∈ S.erase q, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1)) +
          ((N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((Φ t Z₀ q).1 - (Φ t Z₀ j).1) -
            selfField ω f t (φ t 0 (Z₀ q)).1) := by
      rw [hsplit t]; abel
    rw [hdec, inner_add_right]
    have hIdef : sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ t =
        ‖(N : ℝ)⁻¹ • ∑ j ∈ Sᶜ, Kε ((φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1) -
          selfField ω f t (φ t 0 (Z₀ q)).1‖ +
        (6 * |C₀| + 5) * ((N : ℝ)⁻¹ *
          ∑ j ∈ Sᶜ, ε / (ε + ‖(φ t 0 (Z₀ q)).1 - (φ t 0 (Z₀ j)).1‖) ^ 3) := rfl
    rw [hIdef]
    linarith [(abs_le.1 hlow).1]
  -- the ODE comparison on `[0, τ]`
  have hIc : ContinuousOn (fun t => sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ t)
      (Set.Icc 0 τ) :=
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hode := sharp_ode_lower (m := m)
    (h := fun s => inner ℝ (ω • e) ((Φ s Z₀ q).2 - (φ s 0 (Z₀ q)).2))
    (h' := fun s => inner ℝ (ω • e)
      (particleForce Kε (Φ s Z₀) q - selfField ω f s (φ s 0 (Z₀ q)).1))
    (I := fun s => sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ s) hτ0'
    (fun s _ => hD s) (fun s hs => hpt s hs) hIc (by simp [hΦ0, hφ0])
  -- the velocity error at time `τ` is at most `B`
  have hhτ : inner ℝ (ω • e) ((Φ τ Z₀ q).2 - (φ τ 0 (Z₀ q)).2) ≤ B := by
    have h1 := abs_real_inner_le_norm (ω • e) ((Φ τ Z₀ q).2 - (φ τ 0 (Z₀ q)).2)
    rw [hu1, one_mul] at h1
    have h2 := (hph _ _).trans (hdisp' q τ ⟨hτ0', hτT⟩)
    linarith [(abs_le.1 h1).2]
  -- the algebra of the scales
  have hinv : (N : ℝ)⁻¹ * (ε ^ 2)⁻¹ * ε = η ^ 2 := by
    rw [eq_inv_of_mul_eq_one_left hηε]
    field_simp
  have hmτ : m * τ = 3 / 20 * (((k : ℝ) - 1) * η / Real.sqrt k) := by
    have e1 : m * τ = ((k : ℝ) - 1) * (3 / 20) * ((N : ℝ)⁻¹ * (ε ^ 2)⁻¹ * ε) /
        (η * Real.sqrt k) := by
      rw [hm, hτdef]; ring
    rw [e1, hinv]
    field_simp
  have hBw : B = 1 / 10 * (((k : ℝ) - 1) * η / Real.sqrt k) := by
    rw [hB]; ring
  have hcw : ((k : ℝ) - 1) / (25 * Real.sqrt k) * η =
      1 / 25 * (((k : ℝ) - 1) * η / Real.sqrt k) := by
    ring
  have hw0 : 0 ≤ ((k : ℝ) - 1) * η / Real.sqrt k :=
    div_nonneg (mul_nonneg (by linarith) hη.le) hsk0.le
  -- the ENNReal conversion
  have hInn : ∀ t, 0 ≤ sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ t := fun t => by
    unfold sharpIntegrand
    exact add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg
      (inv_nonneg.2 hNpos.le)
      (Finset.sum_nonneg fun j _ => div_nonneg hε.le
        (pow_nonneg (add_nonneg hε.le (norm_nonneg _)) 3))))
  have hIint : MeasureTheory.IntegrableOn
      (fun t => sharpIntegrand ω f φ Kε (6 * |C₀| + 5) ε S q Z₀ t) (Set.Icc 0 τ) :=
    hIc.integrableOn_Icc
  have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIint
    (MeasureTheory.ae_of_all _ hInn)
  unfold sharpRem
  rw [← hof]
  apply ENNReal.ofReal_le_ofReal
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ0']
  rw [hcw]
  linarith [hode, hhτ, hmτ, hBw, hw0]

/-- The deterministic lower bound on the remaining force error (rev3 L2154-2174, B.6.7):
the cluster displaced by `2 ε e` must absorb a force of size `≈ (k-1) η/√k` from the group. -/
theorem sharp_deterministic : SharpDeterministic := by
  unfold SharpDeterministic
  intro ω hω T hT β hβ C₀ W n fin hD k hk
  obtain ⟨Cv, αv, hbnd⟩ := vp_bounds_long ω hω T hT W n fin hD
  refine ⟨6 * |C₀| + 5, by positivity, ?_⟩
  have hc : 0 < min (T ^ 2) (1 / (1600 * (|Cv| + 1))) :=
    lt_min (by positivity) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (sharp_tau_small hβ.1 k (by omega) hc)
  refine ⟨max N₀ 1, ?_⟩
  intro f hf hf0 φ hφ N hN Kε hK Φ hΦ S hS p hp q hq hpq z₀ r e he Z₀ hZ hdisp
  have hN₀' : N₀ ≤ N := le_of_max_le_left hN
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨hε, hη, -⟩ := sharp_scale_rel hβ.1 hN1
  have hηε := sharp_eta_sq_mul β hN1
  have hsmall := hN₀ N hN₀'
  have hτ0 : 0 ≤ cutoffScale β N / (etaScale β N * Real.sqrt k) :=
    div_nonneg hε.le (mul_nonneg hη.le (Real.sqrt_nonneg _))
  have hτT : cutoffScale β N / (etaScale β N * Real.sqrt k) ≤ T := by
    have h1 : (cutoffScale β N / (etaScale β N * Real.sqrt k)) ^ 2 ≤ T ^ 2 :=
      hsmall.trans (min_le_left _ _)
    nlinarith [h1, hτ0, hT]
  have hCτ : |Cv| * (cutoffScale β N / (etaScale β N * Real.sqrt k)) ^ 2 ≤ 1 / 1600 := by
    have h1 : (cutoffScale β N / (etaScale β N * Real.sqrt k)) ^ 2 ≤
        1 / (1600 * (|Cv| + 1)) := hsmall.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg Cv)
    have h3 : |Cv| * (1 / (1600 * (|Cv| + 1))) ≤ 1 / 1600 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg Cv]
    linarith
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ |Cv| * ‖x - y‖ := by
    intro t ht x y
    have hVP := hbnd f hf hf0 φ hφ
    exact (sharp_field_lip hVP ht x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cv) (norm_nonneg _))
  exact sharp_core hω' hf hφ hK hΦ hε hη hηε hk hS hp hq hpq he hZ (abs_nonneg Cv) hLip
    hτT hCτ hdisp

end CoulombCutoff
