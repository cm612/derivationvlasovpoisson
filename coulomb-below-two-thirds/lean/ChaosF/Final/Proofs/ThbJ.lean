module

public import ChaosF.Final.Proofs.ThbI

/-! # Thermal part, B4 (a2): positivity of the centred kernel of a positive mixture.

Abstract core: if `U z z' = int_t w(t) phi_t(z) phi_t(z') drho(t)` with `w >= 0`, `0 <= phi <= 1`, and the
one-variable marginals `int_t w(t) phi_t(x) drho(t)` are bounded uniformly in `x`, then the doubly centred
kernel `centreKernel mu U` (for a probability `mu` on phase space) has nonnegative total sum
`sum_{i,j} centreKernel mu U (Z i) (Z j) >= 0` for every finite family of points.  Proof: the centred kernel is
`int_t w(t) (phi_t(z) - m_t)(phi_t(z') - m_t) drho(t)`, `m_t = int phi_t dmu`, by Fubini. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

section Mix

variable {T : Type*} [MeasurableSpace T] {ρ : Measure T} [SFinite ρ]

/-- Hypotheses of the positive mixture `U(z,z') = int w(t) phi_t(z.1) phi_t(z'.1) drho(t)`. -/
structure ThbMix (ρ : Measure T) (w : T → ℝ) (φ : T → Pos → ℝ) (M : ℝ) : Prop where
  w0 : ∀ t, 0 ≤ w t
  wm : Measurable w
  φ0 : ∀ t x, 0 ≤ φ t x
  φ1 : ∀ t x, φ t x ≤ 1
  φm : Measurable (fun p : T × Pos => φ p.1 p.2)
  int : ∀ x : Pos, Integrable (fun t => w t * φ t x) ρ
  bdd : ∀ x : Pos, ∫ t, w t * φ t x ∂ρ ≤ M

/-- Fubini for a nonnegative integrand whose inner integrals are uniformly bounded. -/
lemma thb_int_prod_of_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {F : Phase → T → ℝ}
    (hF : Measurable (fun p : Phase × T => F p.1 p.2)) (h0 : ∀ a t, 0 ≤ F a t)
    (hint : ∀ a, Integrable (F a) ρ) {M : ℝ} (hM : ∀ a, ∫ t, F a t ∂ρ ≤ M) :
    Integrable (fun p : Phase × T => F p.1 p.2) (μ.prod ρ) := by
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun a => hint a, ?_⟩
  have hn : ∀ a t, ‖F a t‖ = F a t := fun a t => Real.norm_of_nonneg (h0 a t)
  refine Integrable.mono' (integrable_const M) ?_ (ae_of_all _ fun a => ?_)
  · exact (hF.norm.stronglyMeasurable.integral_prod_right' (ν := ρ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
    simp only [hn]
    exact hM a

/-- Fubini swap `int_a int_t F = int_t int_a F` under the bounds of `thb_int_prod_of_bound`. -/
lemma thb_swap {μ : Measure Phase} [IsProbabilityMeasure μ] {F : Phase → T → ℝ}
    (hF : Measurable (fun p : Phase × T => F p.1 p.2)) (h0 : ∀ a t, 0 ≤ F a t)
    (hint : ∀ a, Integrable (F a) ρ) {M : ℝ} (hM : ∀ a, ∫ t, F a t ∂ρ ≤ M) :
    ∫ a, ∫ t, F a t ∂ρ ∂μ = ∫ t, ∫ a, F a t ∂μ ∂ρ :=
  integral_integral_swap (thb_int_prod_of_bound hF h0 hint hM)

variable {M : ℝ} {w : T → ℝ} {φ : T → Pos → ℝ}

omit [SFinite ρ] in
lemma ThbMix.phi_int (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (t : T) :
    Integrable (fun a : Phase => φ t a.1) μ :=
  (integrable_const (1 : ℝ)).mono'
    (h.φm.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (h.φ0 _ _)]; exact h.φ1 _ _)

lemma ThbMix.m_bounds (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (t : T) :
    0 ≤ ∫ a, φ t a.1 ∂μ ∧ ∫ a, φ t a.1 ∂μ ≤ 1 := by
  refine ⟨integral_nonneg fun a => h.φ0 _ _, ?_⟩
  have := integral_mono (h.phi_int μ t) (integrable_const (1 : ℝ)) (fun a => h.φ1 t a.1)
  simpa using this

lemma ThbMix.m_meas (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    Measurable (fun t : T => ∫ a, φ t a.1 ∂μ) :=
  ((h.φm.comp (measurable_fst.prodMk (measurable_snd.fst))).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The product `w(t) phi_t(x) m_t` is integrable in `t`. -/
lemma ThbMix.wm_int (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun t => w t * φ t x * ∫ a, φ t a.1 ∂μ) ρ := by
  refine (h.int x).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((h.wm.mul (h.φm.comp (measurable_id.prodMk measurable_const))).mul
      (h.m_meas μ)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (h.w0 t) (h.φ0 _ _)) (h.m_bounds μ t).1)]
    have h1 := mul_le_mul_of_nonneg_left (h.m_bounds μ t).2 (mul_nonneg (h.w0 t) (h.φ0 t x))
    simpa using h1

lemma ThbMix.hφx (h : ThbMix ρ w φ M) (x : Pos) : Measurable (fun t : T => φ t x) :=
  h.φm.comp (measurable_id.prodMk measurable_const)

lemma ThbMix.pp_int (h : ThbMix ρ w φ M) (x y : Pos) :
    Integrable (fun t => w t * φ t x * φ t y) ρ := by
  refine (h.int x).mono' ((h.wm.mul (h.hφx x)).mul (h.hφx y)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (h.w0 t) (h.φ0 t x)) (h.φ0 t y))]
  exact mul_le_of_le_one_right (mul_nonneg (h.w0 t) (h.φ0 t x)) (h.φ1 t y)

/-- The Fubini swap for the first centring. -/
lemma ThbMix.C1 (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Pos) :
    ∫ a : Phase, ∫ t, w t * φ t z * φ t a.1 ∂ρ ∂μ = ∫ t, w t * φ t z * ∫ a, φ t a.1 ∂μ ∂ρ := by
  have hF : Measurable (fun p : Phase × T => w p.2 * φ p.2 z * φ p.2 p.1.1) :=
    ((h.wm.comp measurable_snd).mul ((h.hφx z).comp measurable_snd)).mul
      (h.φm.comp (measurable_snd.prodMk (measurable_fst.fst)))
  have hM' : ∀ a : Phase, ∫ t, w t * φ t z * φ t a.1 ∂ρ ≤ M := fun a =>
    (integral_mono (h.pp_int z a.1) (h.int z) (fun t =>
      mul_le_of_le_one_right (mul_nonneg (h.w0 t) (h.φ0 t z)) (h.φ1 t a.1))).trans (h.bdd z)
  rw [thb_swap (F := fun a t => w t * φ t z * φ t a.1) hF
    (fun a t => mul_nonneg (mul_nonneg (h.w0 t) (h.φ0 t z)) (h.φ0 t a.1))
    (fun a => h.pp_int z a.1) hM']
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [integral_const_mul]

lemma ThbMix.C2 (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Pos) :
    ∫ a : Phase, ∫ t, w t * φ t a.1 * φ t z ∂ρ ∂μ = ∫ t, w t * φ t z * ∫ a, φ t a.1 ∂μ ∂ρ := by
  have e : ∀ (a : Phase) (t : T), w t * φ t a.1 * φ t z = w t * φ t z * φ t a.1 := fun a t => by ring
  simp_rw [e]
  exact h.C1 μ z

lemma ThbMix.C3 (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    ∫ a : Phase, ∫ b : Phase, ∫ t, w t * φ t a.1 * φ t b.1 ∂ρ ∂μ ∂μ =
      ∫ t, w t * (∫ a, φ t a.1 ∂μ) * (∫ a, φ t a.1 ∂μ) ∂ρ := by
  simp_rw [h.C1 μ]
  have hF : Measurable (fun p : Phase × T => w p.2 * φ p.2 p.1.1 * ∫ b, φ p.2 b.1 ∂μ) :=
    ((h.wm.comp measurable_snd).mul (h.φm.comp (measurable_snd.prodMk (measurable_fst.fst)))).mul
      ((h.m_meas μ).comp measurable_snd)
  have hint : ∀ a : Phase, Integrable (fun t => w t * φ t a.1 * ∫ b, φ t b.1 ∂μ) ρ := fun a =>
    h.wm_int μ a.1
  have hM' : ∀ a : Phase, ∫ t, w t * φ t a.1 * ∫ b, φ t b.1 ∂μ ∂ρ ≤ M := fun a =>
    (integral_mono (h.wm_int μ a.1) (h.int a.1) (fun t =>
      mul_le_of_le_one_right (mul_nonneg (h.w0 t) (h.φ0 t a.1)) (h.m_bounds μ t).2)).trans (h.bdd a.1)
  rw [thb_swap (F := fun a t => w t * φ t a.1 * ∫ b, φ t b.1 ∂μ) hF
    (fun a t => mul_nonneg (mul_nonneg (h.w0 t) (h.φ0 t a.1)) (h.m_bounds μ t).1) hint hM']
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [integral_mul_const, integral_const_mul]

lemma ThbMix.wm1_int (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    Integrable (fun t => w t * ∫ a, φ t a.1 ∂μ) ρ := by
  have hFm : Measurable (fun p : Phase × T => w p.2 * φ p.2 p.1.1) :=
    (h.wm.comp measurable_snd).mul (h.φm.comp (measurable_snd.prodMk (measurable_fst.fst)))
  have G := thb_int_prod_of_bound (μ := μ) (F := fun a t => w t * φ t a.1) hFm
    (fun a t => mul_nonneg (h.w0 t) (h.φ0 t a.1)) (fun a => h.int a.1) (fun a => h.bdd a.1)
  refine G.integral_prod_right.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [integral_const_mul]

lemma ThbMix.wmm_int (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    Integrable (fun t => w t * (∫ a, φ t a.1 ∂μ) * (∫ a, φ t a.1 ∂μ)) ρ := by
  refine (h.wm1_int μ).mono' ?_ (ae_of_all _ fun t => ?_)
  · exact ((h.wm.mul (h.m_meas μ)).mul (h.m_meas μ)).aestronglyMeasurable
  · have hw : 0 ≤ w t * ∫ a, φ t a.1 ∂μ := mul_nonneg (h.w0 t) (h.m_bounds μ t).1
    rw [Real.norm_of_nonneg (mul_nonneg hw (h.m_bounds μ t).1)]
    exact mul_le_of_le_one_right hw (h.m_bounds μ t).2

lemma thb_cen_fun (μ : Measure Phase) (z z' : Pos) :
    (fun t => w t * (φ t z - ∫ a, φ t a.1 ∂μ) * (φ t z' - ∫ a, φ t a.1 ∂μ)) =
      fun t => ((w t * φ t z * φ t z' - w t * φ t z * ∫ a, φ t a.1 ∂μ) - w t * φ t z' * ∫ a, φ t a.1 ∂μ)
        + w t * (∫ a, φ t a.1 ∂μ) * (∫ a, φ t a.1 ∂μ) := by
  funext t
  ring

lemma ThbMix.cen_int (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (z z' : Pos) :
    Integrable (fun t => w t * (φ t z - ∫ a, φ t a.1 ∂μ) * (φ t z' - ∫ a, φ t a.1 ∂μ)) ρ := by
  rw [thb_cen_fun μ z z']
  exact (((h.pp_int z z').sub (h.wm_int μ z)).sub (h.wm_int μ z')).add (h.wmm_int μ)

lemma ThbMix.cen_eq (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] (z z' : Phase) :
    centreKernel μ (fun z z' : Phase => ∫ t, w t * φ t z.1 * φ t z'.1 ∂ρ) z z' =
      ∫ t, w t * (φ t z.1 - ∫ a, φ t a.1 ∂μ) * (φ t z'.1 - ∫ a, φ t a.1 ∂μ) ∂ρ := by
  simp only [centreKernel]
  have iA : Integrable (fun t => w t * φ t z.1 * φ t z'.1) ρ := h.pp_int z.1 z'.1
  have iB : Integrable (fun t => w t * φ t z.1 * ∫ a, φ t a.1 ∂μ) ρ := h.wm_int μ z.1
  have iC : Integrable (fun t => w t * φ t z'.1 * ∫ a, φ t a.1 ∂μ) ρ := h.wm_int μ z'.1
  have iD : Integrable (fun t => w t * (∫ a, φ t a.1 ∂μ) * (∫ a, φ t a.1 ∂μ)) ρ := h.wmm_int μ
  have iAB : Integrable (fun t => w t * φ t z.1 * φ t z'.1 - w t * φ t z.1 * ∫ a, φ t a.1 ∂μ) ρ :=
    iA.sub iB
  have iABC : Integrable (fun t => (w t * φ t z.1 * φ t z'.1 - w t * φ t z.1 * ∫ a, φ t a.1 ∂μ)
      - w t * φ t z'.1 * ∫ a, φ t a.1 ∂μ) ρ := iAB.sub iC
  rw [h.C1 μ z.1, h.C2 μ z'.1, h.C3 μ, thb_cen_fun μ z.1 z'.1, integral_add iABC iD,
    integral_sub iAB iC, integral_sub iA iB]

/-- Nonnegativity of the total centred sum of a positive mixture. -/
theorem thb_mix_centre_PD (h : ThbMix ρ w φ M) (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (Z : Fin N → Phase) :
    0 ≤ ∑ i, ∑ j, centreKernel μ (fun z z' : Phase => ∫ t, w t * φ t z.1 * φ t z'.1 ∂ρ) (Z i) (Z j) := by
  simp only [h.cen_eq μ]
  set F : Fin N → Fin N → T → ℝ := fun i j t => w t * (φ t (Z i).1 - ∫ a, φ t a.1 ∂μ) *
    (φ t (Z j).1 - ∫ a, φ t a.1 ∂μ) with hF
  have hFi : ∀ i j, Integrable (F i j) ρ := fun i j => h.cen_int μ _ _
  have e1 : ∀ i, ∑ j, ∫ t, F i j t ∂ρ = ∫ t, ∑ j, F i j t ∂ρ := fun i =>
    (integral_finsetSum _ (fun j _ => hFi i j)).symm
  show 0 ≤ ∑ i, ∑ j, ∫ t, F i j t ∂ρ
  simp only [e1]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hFi i j))]
  refine integral_nonneg fun t => ?_
  have hid : ∑ i, ∑ j, F i j t = w t * (∑ i, (φ t (Z i).1 - ∫ a, φ t a.1 ∂μ)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hF]; ring
  rw [hid]
  exact mul_nonneg (h.w0 t) (sq_nonneg _)

end Mix

end ChaosF
