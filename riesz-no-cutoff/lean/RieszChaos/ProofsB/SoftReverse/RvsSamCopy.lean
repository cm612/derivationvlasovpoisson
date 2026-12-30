module

public import RieszChaos.ProofsB.SoftReverse.RvsSamCond
public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- The conditional-expectation kernel `a ↦ ∫ F(a, b) dP^l(b)`. -/
noncomputable def rvsFb {k l : ℕ} (P : Measure X) (F : (Fin (k + l) → X) → ℝ) (a : Fin k → X) : ℝ :=
  ∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P)

lemma rvsFb_measurable {k l : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    {F : (Fin (k + l) → X) → ℝ} (hF : Measurable F) : Measurable (rvsFb (k := k) (l := l) P F) := by
  have hjoint : Measurable (fun z : (Fin k → X) × (Fin l → X) => F (rvsAppend z)) :=
    hF.comp rvsAppend_measurable
  exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin l => P)).measurable

lemma rvsFb_bound {k l : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    {F : (Fin (k + l) → X) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C) (a : Fin k → X) :
    |rvsFb (k := k) (l := l) P F a| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin l => P) (C := C)
    (f := fun b => F (Fin.append a b))
    (ae_of_all _ fun b => by simpa [Real.norm_eq_abs] using hC (Fin.append a b))
  simpa [rvsFb, Real.norm_eq_abs] using h

/-- Pointwise bound on the quadratic integrand `u v − 2 u g + g²`. -/
lemma rvs_copy_quad_bound {u v g C D : ℝ} (hu : |u| ≤ C) (hv : |v| ≤ C) (hg : |g| ≤ D) :
    |u * v - 2 * u * g + g ^ 2| ≤ C * C + 2 * C * D + D * D := by
  have hC : 0 ≤ C := (abs_nonneg u).trans hu
  have hD : 0 ≤ D := (abs_nonneg g).trans hg
  have h1 : |u * v| ≤ C * C := by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hC
  have h2 : |2 * u * g| ≤ 2 * C * D := by
    have := mul_le_mul hu hg (abs_nonneg _) hC
    rw [abs_mul, abs_mul, abs_two]; nlinarith
  have h3 : |g ^ 2| ≤ D * D := by
    rw [abs_pow]; nlinarith [abs_nonneg g]
  calc |u * v - 2 * u * g + g ^ 2| ≤ |u * v - 2 * u * g| + |g ^ 2| := abs_add_le _ _
    _ ≤ (|u * v| + |2 * u * g|) + |g ^ 2| := by gcongr; exact abs_sub _ _
    _ ≤ C * C + 2 * C * D + D * D := by linarith

/-- Integral of the quadratic over the two independent copies, for fixed first block. -/
lemma rvs_inner_copy {k l : ℕ} (P : Measure X) [IsProbabilityMeasure P]
    (F : (Fin (k + l) → X) → ℝ) (hF : Measurable F) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |F x| ≤ C) (G : (Fin k → X) → ℝ) (a : Fin k → X) :
    ∫ w : (Fin l → X) × (Fin l → X),
        (F (Fin.append a w.1) * F (Fin.append a w.2) - 2 * F (Fin.append a w.1) * G a + G a ^ 2)
          ∂((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))
      = (rvsFb (k := k) (l := l) P F a - G a) ^ 2 := by
  unfold rvsFb
  have hu_meas : Measurable (fun b : Fin l → X => F (Fin.append a b)) :=
    hF.comp (rvsAppend_measurable.comp (measurable_const.prodMk measurable_id))
  have i1 : Integrable (fun w : (Fin l → X) × (Fin l → X) =>
      F (Fin.append a w.1) * F (Fin.append a w.2))
      ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P)) := by
    refine rvs_int_bdd _ ((hu_meas.comp measurable_fst).mul (hu_meas.comp measurable_snd))
      (C := C * C) fun w => ?_
    rw [abs_mul]
    exact mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0
  have i2 : Integrable (fun w : (Fin l → X) × (Fin l → X) =>
      (2 * G a) * F (Fin.append a w.1))
      ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P)) := by
    refine rvs_int_bdd _ (measurable_const.mul (hu_meas.comp measurable_fst))
      (C := |2 * G a| * C) fun w => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have i3 : Integrable (fun _ : (Fin l → X) × (Fin l → X) => G a ^ 2)
      ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P)) :=
    integrable_const _
  have e : (fun w : (Fin l → X) × (Fin l → X) =>
      F (Fin.append a w.1) * F (Fin.append a w.2) - 2 * F (Fin.append a w.1) * G a + G a ^ 2)
      = fun w => ((F (Fin.append a w.1) * F (Fin.append a w.2))
          - (2 * G a) * F (Fin.append a w.1)) + G a ^ 2 := by
    funext w; ring
  have hsplit := integral_add (i1.sub i2) i3
  have hsub := integral_sub i1 i2
  simp only [Pi.sub_apply] at hsplit hsub
  rw [e, hsplit, hsub, integral_const_mul]
  have hprod : ∫ w : (Fin l → X) × (Fin l → X), F (Fin.append a w.1) * F (Fin.append a w.2)
      ∂((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))
      = (∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P))
          * (∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P)) :=
    integral_prod_mul (fun b : Fin l → X => F (Fin.append a b))
      (fun b : Fin l → X => F (Fin.append a b))
  have hfst : ∫ w : (Fin l → X) × (Fin l → X), F (Fin.append a w.1)
      ∂((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))
      = ∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P) := by
    have := integral_prod_mul (μ := Measure.pi fun _ : Fin l => P)
      (ν := Measure.pi fun _ : Fin l => P)
      (fun b : Fin l → X => F (Fin.append a b)) (fun _ => (1 : ℝ))
    simpa using this
  rw [hprod, hfst]
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul]
  ring

/-- Pointwise bound `|(a − b)²| ≤ (C + D)²` from `|a| ≤ C`, `|b| ≤ D`. -/
lemma rvs_sq_diff_bound {a b C D : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D) :
    |(a - b) ^ 2| ≤ (C + D) ^ 2 := by
  have h1 : |a - b| ≤ C + D := (abs_sub a b).trans (add_le_add ha hb)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (a - b)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- **Copy identity (S1).** For bounded measurable `F` on `k + l` marks and `G` on the first
`k` marks, the mean squared error of `G` against the conditional expectation of `F` given the
first `k` marks equals the integral over two independent copies of the last `l` marks. -/
theorem rvs_sam_copy (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (F : (Fin (k + l) → X) → ℝ) (hF : Measurable F) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |F x| ≤ C)
    (G : (Fin k → X) → ℝ) (hG : Measurable G) {D : ℝ} (hD : ∀ a, |G a| ≤ D) :
    ∫ x, (condExp (MeasurableSpace.comap
          (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
          (Measure.pi fun _ : Fin (k + l) => P) F x
        - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => P)
      = ∫ z : (Fin k → X) × ((Fin l → X) × (Fin l → X)),
          (F (Fin.append z.1 z.2.1) * F (Fin.append z.1 z.2.2)
            - 2 * F (Fin.append z.1 z.2.1) * G z.1 + G z.1 ^ 2)
          ∂((Measure.pi fun _ : Fin k => P).prod
            ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))) := by
  have hr : Measurable (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hcond := rvs_sam_condExp k l P F hF hC
  have hL : ∫ x, (condExp (MeasurableSpace.comap
          (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
          (Measure.pi fun _ : Fin (k + l) => P) F x
        - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => P)
      = ∫ x, (rvsFb (k := k) (l := l) P F (fun i : Fin k => x (Fin.castAdd l i))
          - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => P) := by
    refine integral_congr_ae ?_
    filter_upwards [hcond] with x hx
    simp only [hx, rvsFb]
  have hmeasG : Measurable (fun x : Fin (k + l) → X =>
      (rvsFb (k := k) (l := l) P F (fun i : Fin k => x (Fin.castAdd l i))
        - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2) :=
    (((rvsFb_measurable P hF).comp hr).sub (hG.comp hr)).pow_const 2
  have hbd : ∀ x : Fin (k + l) → X,
      |(rvsFb (k := k) (l := l) P F (fun i : Fin k => x (Fin.castAdd l i))
        - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2| ≤ (C + D) ^ 2 :=
    fun x => rvs_sq_diff_bound (rvsFb_bound P hC _) (hD _)
  have hLeft : ∫ x, (rvsFb (k := k) (l := l) P F (fun i : Fin k => x (Fin.castAdd l i))
        - G (fun i : Fin k => x (Fin.castAdd l i))) ^ 2
          ∂(Measure.pi fun _ : Fin (k + l) => P)
      = ∫ a, (rvsFb (k := k) (l := l) P F a - G a) ^ 2 ∂(Measure.pi fun _ : Fin k => P) := by
    have h := rvs_split_int k l P (fun _ => (1 : ℝ)) measurable_const (Ci := 1)
      (fun a => by simp) _ hmeasG (C := (C + D) ^ 2) hbd
    simp only [one_mul] at h
    rw [h]
    congr 1
    funext a
    simp only [rvsAppend_restrict]
    simp [integral_const]
  have mu1 : Measurable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) =>
      F (Fin.append z.1 z.2.1)) :=
    hF.comp (rvsAppend_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have mu2 : Measurable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) =>
      F (Fin.append z.1 z.2.2)) :=
    hF.comp (rvsAppend_measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have mg : Measurable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) => G z.1) :=
    hG.comp measurable_fst
  have hint : Integrable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) =>
      F (Fin.append z.1 z.2.1) * F (Fin.append z.1 z.2.2)
        - 2 * F (Fin.append z.1 z.2.1) * G z.1 + G z.1 ^ 2)
      ((Measure.pi fun _ : Fin k => P).prod
        ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))) := by
    refine rvs_int_bdd _ (((mu1.mul mu2).sub ((measurable_const.mul mu1).mul mg)).add (mg.pow_const 2))
      (C := C * C + 2 * C * D + D * D) fun z => ?_
    exact rvs_copy_quad_bound (hC _) (hC _) (hD _)
  have hR : ∫ z : (Fin k → X) × ((Fin l → X) × (Fin l → X)),
      (F (Fin.append z.1 z.2.1) * F (Fin.append z.1 z.2.2)
        - 2 * F (Fin.append z.1 z.2.1) * G z.1 + G z.1 ^ 2)
      ∂((Measure.pi fun _ : Fin k => P).prod
        ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P)))
      = ∫ a, (rvsFb (k := k) (l := l) P F a - G a) ^ 2 ∂(Measure.pi fun _ : Fin k => P) := by
    rw [integral_prod _ hint]
    congr 1
    funext a
    exact rvs_inner_copy P F hF hC0 hC G a
  rw [hL, hLeft, hR]

/-- **Three-block form (S1).** The integral over the two-copy law of a function of
`(a, b₁, b₂)` is the integral over the single product law on `Fin (k + (l + l))`. -/
theorem rvs_sam_big (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (Θ : (Fin (k + (l + l)) → X) → ℝ) (hΘ : Measurable Θ) {B : ℝ} (hB : ∀ x, |Θ x| ≤ B) :
    ∫ z : (Fin k → X) × ((Fin l → X) × (Fin l → X)),
        Θ (Fin.append z.1 (Fin.append z.2.1 z.2.2))
          ∂((Measure.pi fun _ : Fin k => P).prod
            ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P)))
      = ∫ x, Θ x ∂(Measure.pi fun _ : Fin (k + (l + l)) => P) := by
  have hmeas1 : Measurable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) =>
      Θ (Fin.append z.1 (Fin.append z.2.1 z.2.2))) :=
    hΘ.comp (rvsAppend_measurable.comp
      (measurable_fst.prodMk (rvsAppend_measurable.comp measurable_snd)))
  have hint : Integrable (fun z : (Fin k → X) × ((Fin l → X) × (Fin l → X)) =>
      Θ (Fin.append z.1 (Fin.append z.2.1 z.2.2)))
      ((Measure.pi fun _ : Fin k => P).prod
        ((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))) :=
    rvs_int_bdd _ hmeas1 fun z => hB _
  rw [integral_prod _ hint]
  have inner : ∀ a : Fin k → X,
      ∫ w : (Fin l → X) × (Fin l → X), Θ (Fin.append a (Fin.append w.1 w.2))
          ∂((Measure.pi fun _ : Fin l => P).prod (Measure.pi fun _ : Fin l => P))
        = ∫ c, Θ (Fin.append a c) ∂(Measure.pi fun _ : Fin (l + l) => P) := by
    intro a
    have hc : Measurable (fun c : Fin (l + l) → X => Θ (Fin.append a c)) :=
      hΘ.comp (rvsAppend_measurable.comp (measurable_const.prodMk measurable_id))
    rw [← rvsAppend_map l l P, integral_map rvsAppend_measurable.aemeasurable hc.aestronglyMeasurable]
    rfl
  simp only [inner]
  have hΘc : Integrable (fun z : (Fin k → X) × (Fin (l + l) → X) => Θ (rvsAppend z))
      ((Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin (l + l) => P)) :=
    rvs_int_bdd _ (hΘ.comp rvsAppend_measurable) fun z => hB _
  rw [← rvsAppend_map k (l + l) P, integral_map rvsAppend_measurable.aemeasurable
    hΘ.aestronglyMeasurable, integral_prod _ hΘc]
  rfl

/-- Finset form of the map: the form on the image of an embedding is the form on the
pulled-back configuration. -/
lemma rvsForm_map {m n M : ℕ} (h : RvsV m →L[ℝ] RvsV m) (ι : Fin n ↪ Fin M)
    (x : Fin M → RvsV m) :
    rvsForm h (Finset.univ.map ι) x = rvsForm h Finset.univ (x ∘ ι) := by
  unfold rvsForm
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.map_erase, Finset.sum_map]
  rfl

/-- Embedding of the first block `[0, k)` into `Fin (k + (l + l))`. -/
def rvsEmb0 (k l : ℕ) : Fin k ↪ Fin (k + (l + l)) :=
  ⟨Fin.castAdd (l + l), Fin.castAdd_injective _ _⟩

/-- Embedding of `[0, k + l)` (the first two blocks) into `Fin (k + (l + l))`. -/
def rvsEmb1 (k l : ℕ) : Fin (k + l) ↪ Fin (k + (l + l)) :=
  ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩

/-- Embedding of the blocks `[0, k) ∪ [k + l, k + 2 l)` into `Fin (k + (l + l))`. -/
def rvsEmb2 (k l : ℕ) : Fin (k + l) ↪ Fin (k + (l + l)) :=
  ⟨Fin.addCases (motive := fun _ => Fin (k + (l + l)))
      (fun j => Fin.castAdd (l + l) j) (fun j => Fin.natAdd k (Fin.natAdd l j)),
    by
      intro i j hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left] at hij
          exact congrArg (Fin.castLE (by omega)) (Fin.ext (by simpa using congrArg Fin.val hij))
        | right j =>
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.ext_iff] at hij
          simp at hij
          omega
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.ext_iff] at hij
          simp at hij
          omega
        | right j =>
          simp only [Fin.addCases_right, Fin.ext_iff] at hij
          simp at hij
          exact congrArg _ (Fin.ext (by omega))⟩

/-- The three forms of the two-copy construction, for `x = (a, b₁, b₂)`. -/
lemma rvs_sam_form {m k l : ℕ} (h : RvsV m →L[ℝ] RvsV m) (a : Fin k → RvsV m)
    (b1 b2 : Fin l → RvsV m) :
    rvsForm h Finset.univ (Fin.append a b1)
        = rvsForm h (Finset.univ.map (rvsEmb1 k l)) (Fin.append a (Fin.append b1 b2))
    ∧ rvsForm h Finset.univ (Fin.append a b2)
        = rvsForm h (Finset.univ.map (rvsEmb2 k l)) (Fin.append a (Fin.append b1 b2))
    ∧ rvsForm h Finset.univ a
        = rvsForm h (Finset.univ.map (rvsEmb0 k l)) (Fin.append a (Fin.append b1 b2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rvsForm_map]
    congr 2
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, rvsEmb1, Function.Embedding.coeFn_mk]
      show Fin.append a b1 (Fin.castAdd l j) = Fin.append a (Fin.append b1 b2) (Fin.castAdd (l + l) j)
      rw [Fin.append_left, Fin.append_left]
    | right j =>
      simp only [Function.comp_apply, rvsEmb1, Function.Embedding.coeFn_mk]
      show Fin.append a b1 (Fin.natAdd k j) = Fin.append a (Fin.append b1 b2) (Fin.natAdd k (Fin.castAdd l j))
      rw [Fin.append_right, Fin.append_right, Fin.append_left]
  · rw [rvsForm_map]
    congr 2
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply, rvsEmb2, Function.Embedding.coeFn_mk,
        Fin.addCases_left, Fin.append_left]
    | right j =>
      simp only [Function.comp_apply, rvsEmb2, Function.Embedding.coeFn_mk,
        Fin.addCases_right, Fin.append_right]
  · rw [rvsForm_map]
    congr 2
    funext i
    simp only [Function.comp_apply, rvsEmb0, Function.Embedding.coeFn_mk, Fin.append_left]

end RieszChaos.ProofsB
