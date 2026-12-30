module

public import RieszChaos.ProofsB.Lead.CltMain8
public import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology Function
open scoped BigOperators
open RieszChaos

/-! # Integration lemmas for bounded measurable kernels on `Phase` -/

lemma pth_abs_int_le {μ : Measure Phase} [IsProbabilityMeasure μ] (f : Phase → ℝ) {C : ℝ}
    (h : ∀ y, |f y| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)
  rw [Real.norm_eq_abs] at h1
  simpa [probReal_univ] using h1

lemma pth_int1 {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ w, |f w| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hb w)

/-- A two-variable function on `Phase` that is jointly measurable and uniformly bounded. -/
def PthBdd (f : Phase → Phase → ℝ) : Prop :=
  Measurable (uncurry f) ∧ ∃ C : ℝ, ∀ x y, |f x y| ≤ C

lemma pthBdd_mul {f g : Phase → Phase → ℝ} (hf : PthBdd f) (hg : PthBdd g) :
    PthBdd (fun x y => f x y * g x y) := by
  obtain ⟨hfm, Cf, hfb⟩ := hf
  obtain ⟨hgm, Cg, hgb⟩ := hg
  refine ⟨hfm.mul hgm, Cf * Cg, fun x y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hfb x y) (hgb x y) (abs_nonneg _) ((abs_nonneg _).trans (hfb x y))

lemma pthBdd_sq {f : Phase → Phase → ℝ} (hf : PthBdd f) : PthBdd (fun x y => f x y ^ 2) := by
  simpa only [sq] using pthBdd_mul hf hf

lemma pthBdd_const_mul (c : ℝ) {f : Phase → Phase → ℝ} (hf : PthBdd f) :
    PthBdd (fun x y => c * f x y) := by
  obtain ⟨hfm, Cf, hfb⟩ := hf
  refine ⟨hfm.const_mul c, |c| * Cf, fun x y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hfb x y) (abs_nonneg _)

lemma pthBdd_sum {α : Type} [Fintype α] {G : α → Phase → Phase → ℝ} (h : ∀ a, PthBdd (G a)) :
    PthBdd (fun x y => ∑ a, G a x y) := by
  have hm : ∀ a, Measurable (uncurry (G a)) := fun a => (h a).1
  have hb : ∀ a, ∃ C : ℝ, ∀ x y, |G a x y| ≤ C := fun a => (h a).2
  choose C hC using hb
  refine ⟨Finset.measurable_sum _ fun a _ => hm a, ∑ a, C a, fun x y => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hC a x y)

lemma pthBdd_int_sec {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → Phase → ℝ}
    (hf : PthBdd f) (x : Phase) : Integrable (fun y => f x y) μ := by
  obtain ⟨hm, C, hb⟩ := hf
  have hmx : Measurable (fun y => f x y) :=
    hm.comp ((measurable_const : Measurable fun _ : Phase => x).prodMk measurable_id)
  exact pth_int1 hmx (fun y => hb x y)

lemma pthBdd_int_sec' {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → Phase → ℝ}
    (hf : PthBdd f) (y : Phase) : Integrable (fun x => f x y) μ := by
  obtain ⟨hm, C, hb⟩ := hf
  have hmy : Measurable (fun x => f x y) :=
    hm.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => y))
  exact pth_int1 hmy (fun x => hb x y)

lemma pth_int_meas_gen {α : Type} [MeasurableSpace α] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {G : α → Phase → ℝ} (hG : Measurable (uncurry G)) :
    Measurable (fun a => ∫ y, G a y ∂μ) :=
  (hG.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

lemma pthBdd_int_outer {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → Phase → ℝ}
    (hf : PthBdd f) : Integrable (fun x => ∫ y, f x y ∂μ) μ := by
  obtain ⟨hm, C, hb⟩ := hf
  have hmeas : Measurable (fun x => ∫ y, f x y ∂μ) := pth_int_meas_gen hm
  exact pth_int1 hmeas (fun x => pth_abs_int_le (fun y => f x y) (fun y => hb x y))

/-- Integrability in `w` of `w ↦ f x w * g w y` for two bounded kernels. -/
lemma pthBdd_int_w {μ : Measure Phase} [IsProbabilityMeasure μ] {f g : Phase → Phase → ℝ}
    (hf : PthBdd f) (hg : PthBdd g) (x y : Phase) :
    Integrable (fun w => f x w * g w y) μ := by
  obtain ⟨hfm, Cf, hfb⟩ := hf
  obtain ⟨hgm, Cg, hgb⟩ := hg
  refine pth_int1 (C := Cf * Cg) ((hfm.comp ((measurable_const : Measurable fun _ : Phase => x).prodMk
      measurable_id)).mul (hgm.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => y)))) (fun w => ?_)
  rw [abs_mul]
  exact mul_le_mul (hfb x w) (hgb w y) (abs_nonneg _) ((abs_nonneg _).trans (hfb x w))

/-- The "pair" kernel `(x,y) ↦ ∫ w, f x w * g w y`, the composition kernel. -/
noncomputable def pthG (μ : Measure Phase) (f g : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun x y => ∫ w, f x w * g w y ∂μ

lemma pthBdd_G {μ : Measure Phase} [IsProbabilityMeasure μ] {f g : Phase → Phase → ℝ}
    (hf : PthBdd f) (hg : PthBdd g) : PthBdd (pthG μ f g) := by
  obtain ⟨hfm, Cf, hfb⟩ := hf
  obtain ⟨hgm, Cg, hgb⟩ := hg
  have hF : Measurable (uncurry (fun (q : Phase × Phase) (w : Phase) => f q.1 w * g w q.2)) :=
    (hfm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hgm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  refine ⟨pth_int_meas_gen hF, Cf * Cg, fun x y => ?_⟩
  refine pth_abs_int_le (fun w => f x w * g w y) (fun w => ?_)
  rw [abs_mul]
  exact mul_le_mul (hfb x w) (hgb w y) (abs_nonneg _) ((abs_nonneg _).trans (hfb x w))

lemma pth_nested_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {α : Type} [Fintype α]
    {G : α → Phase → Phase → ℝ} (h : ∀ a, PthBdd (G a)) :
    ∫ x, ∫ y, ∑ a, G a x y ∂μ ∂μ = ∑ a, ∫ x, ∫ y, G a x y ∂μ ∂μ := by
  have h1 : ∀ x, ∫ y, ∑ a, G a x y ∂μ = ∑ a, ∫ y, G a x y ∂μ := fun x =>
    integral_finsetSum _ fun a _ => pthBdd_int_sec (h a) x
  simp only [h1]
  exact integral_finsetSum _ fun a _ => pthBdd_int_outer (h a)

lemma pth_nested_mono {μ : Measure Phase} [IsProbabilityMeasure μ] {F G : Phase → Phase → ℝ}
    (hF : PthBdd F) (hG : PthBdd G) (h : ∀ x y, F x y ≤ G x y) :
    ∫ x, ∫ y, F x y ∂μ ∂μ ≤ ∫ x, ∫ y, G x y ∂μ ∂μ :=
  integral_mono (pthBdd_int_outer hF) (pthBdd_int_outer hG)
    (fun x => integral_mono (pthBdd_int_sec hF x) (pthBdd_int_sec hG x) (h x))

lemma pth_cs_double {ι : Type} [Fintype ι] (a : ι → ι → ℝ) :
    (∑ i, ∑ j, a i j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (a i j) ^ 2 := by
  have h1 : ∀ i, (∑ j, a i j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, (a i j) ^ 2 := fun i => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun j => a i j)
    simpa [Finset.card_univ] using this
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ∑ j, a i j)
  simp only [Finset.card_univ] at h2
  calc (∑ i, ∑ j, a i j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := h2
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, (Fintype.card ι : ℝ) * ∑ j, (a i j) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (a i j) ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- Expansion of the composed kernel of the linear combination. -/
lemma pth_KG_eq {μ : Measure Phase} [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (ξ : ι → ℝ) {H : ι → Phase → Phase → ℝ} (hP : ∀ i, PthBdd (H i)) (x y : Phase) :
    ∫ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y) ∂μ
      = ∑ i, ∑ j, ξ i * ξ j * pthG μ (H i) (H j) x y := by
  have hp : ∀ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y)
      = ∑ i, ∑ j, ξ i * ξ j * (H i x w * H j w y) := by
    intro w
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hp]
  have hint : ∀ i j, Integrable (fun w => ξ i * ξ j * (H i x w * H j w y)) μ := fun i j =>
    (pthBdd_int_w (hP i) (hP j) x y).const_mul (ξ i * ξ j)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

/-- Expansion of the second moment of a linear combination. -/
lemma pth_hHS_eq {μ : Measure Phase} [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (ξ : ι → ℝ) {H : ι → Phase → Phase → ℝ} (hP : ∀ i, PthBdd (H i)) :
    ∫ x, ∫ y, (∑ i, ξ i * H i x y) ^ 2 ∂μ ∂μ
      = ∑ i, ∑ j, ξ i * ξ j * ∫ x, ∫ y, H i x y * H j x y ∂μ ∂μ := by
  have hHH : ∀ i j, PthBdd (fun x y => H i x y * H j x y) := fun i j => pthBdd_mul (hP i) (hP j)
  have hp : ∀ x y, (∑ i, ξ i * H i x y) ^ 2 = ∑ i, ∑ j, (ξ i * ξ j) * (H i x y * H j x y) := by
    intro x y
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [hp]
  have hG1 : ∀ i, PthBdd (fun x y => ∑ j, (ξ i * ξ j) * (H i x y * H j x y)) :=
    fun i => pthBdd_sum fun j => pthBdd_const_mul _ (hHH i j)
  refine (pth_nested_sum (G := fun i x y => ∑ j, (ξ i * ξ j) * (H i x y * H j x y)) hG1).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (pth_nested_sum (G := fun j x y => (ξ i * ξ j) * (H i x y * H j x y))
    (fun j => pthBdd_const_mul _ (hHH i j))).trans ?_
  simp only [integral_const_mul]

/-- Row bound for a linear combination. -/
lemma pth_row {μ : Measure Phase} [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (ξ : ι → ℝ) {H : ι → Phase → Phase → ℝ} (hP : ∀ i, PthBdd (H i)) {R : ℝ}
    (hR : ∀ i x, ∫ y, H i x y ^ 2 ∂μ ≤ R) (x : Phase) :
    ∫ y, (∑ i, ξ i * H i x y) ^ 2 ∂μ ≤ (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * R := by
  have hK : PthBdd (fun x y => ∑ i, ξ i * H i x y) :=
    pthBdd_sum fun i => pthBdd_const_mul _ (hP i)
  have hpt : ∀ y, (∑ i, ξ i * H i x y) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * H i x y ^ 2 := by
    intro y
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ξ i * H i x y)
    simpa [Finset.card_univ, mul_pow] using this
  have hint1 : Integrable (fun y => (∑ i, ξ i * H i x y) ^ 2) μ :=
    pthBdd_int_sec (pthBdd_sq hK) x
  have hint2 : Integrable (fun y => (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * H i x y ^ 2) μ :=
    pthBdd_int_sec (pthBdd_const_mul _ (pthBdd_sum fun i => pthBdd_const_mul _ (pthBdd_sq (hP i)))) x
  calc ∫ y, (∑ i, ξ i * H i x y) ^ 2 ∂μ
      ≤ ∫ y, (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * H i x y ^ 2 ∂μ :=
        integral_mono hint1 hint2 hpt
    _ = (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * ∫ y, H i x y ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum]
        · simp only [integral_const_mul]
        · intro i _
          exact (pthBdd_int_sec (pthBdd_const_mul _ (pthBdd_sq (hP i))) x)
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hR i x) (sq_nonneg _)) (Nat.cast_nonneg _)

/-- Squared composed kernel bound by the pair second moments. -/
lemma pth_hG_bound {μ : Measure Phase} [IsProbabilityMeasure μ] {ι : Type} [Fintype ι]
    (ξ : ι → ℝ) {H : ι → Phase → Phase → ℝ} (hP : ∀ i, PthBdd (H i)) :
    ∫ x, ∫ y, (∫ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y) ∂μ) ^ 2 ∂μ ∂μ
      ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (ξ i * ξ j) ^ 2 *
        ∫ x, ∫ y, (∫ w, H i x w * H j w y ∂μ) ^ 2 ∂μ ∂μ := by
  have hGP : ∀ i j, PthBdd (pthG μ (H i) (H j)) := fun i j => pthBdd_G (hP i) (hP j)
  have hKG : PthBdd (fun x y => ∫ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y) ∂μ) := by
    have e : (fun x y => ∫ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y) ∂μ)
        = fun x y => ∑ i, ∑ j, ξ i * ξ j * pthG μ (H i) (H j) x y := by
      funext x y; exact pth_KG_eq ξ hP x y
    rw [e]
    exact pthBdd_sum fun i => pthBdd_sum fun j => pthBdd_const_mul _ (hGP i j)
  have hpt : ∀ x y, (∫ w, (∑ i, ξ i * H i x w) * (∑ j, ξ j * H j w y) ∂μ) ^ 2
      ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (ξ i * ξ j) ^ 2 * pthG μ (H i) (H j) x y ^ 2 := by
    intro x y
    rw [pth_KG_eq ξ hP x y]
    have := pth_cs_double (fun i j => ξ i * ξ j * pthG μ (H i) (H j) x y)
    simpa only [mul_pow] using this
  have hPG : PthBdd (fun x y => (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (ξ i * ξ j) ^ 2 *
      pthG μ (H i) (H j) x y ^ 2) :=
    pthBdd_const_mul _ (pthBdd_sum fun i => pthBdd_sum fun j =>
      pthBdd_const_mul _ (pthBdd_sq (hGP i j)))
  refine (pth_nested_mono (pthBdd_sq hKG) hPG hpt).trans (le_of_eq ?_)
  have hsum : ∫ x, ∫ y, ((Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (ξ i * ξ j) ^ 2 *
      pthG μ (H i) (H j) x y ^ 2) ∂μ ∂μ
      = (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∑ j, (ξ i * ξ j) ^ 2 *
        ∫ x, ∫ y, pthG μ (H i) (H j) x y ^ 2 ∂μ ∂μ := by
    simp only [integral_const_mul]
    congr 1
    refine (pth_nested_sum (G := fun i x y => ∑ j, (ξ i * ξ j) ^ 2 * pthG μ (H i) (H j) x y ^ 2)
      (fun i => pthBdd_sum fun j => pthBdd_const_mul _ (pthBdd_sq (hGP i j)))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (pth_nested_sum (G := fun j x y => (ξ i * ξ j) ^ 2 * pthG μ (H i) (H j) x y ^ 2)
      (fun j => pthBdd_const_mul _ (pthBdd_sq (hGP i j)))).trans ?_
    simp only [integral_const_mul]
  rw [hsum]
  rfl

lemma pth_sum3_comm {ι : Type} [Fintype ι] {N : ℕ} (c : ℝ) (f : Fin N → Fin N → ι → ℝ) :
    c * ∑ a, ∑ b, ∑ i, f a b i = ∑ i, ∑ a, ∑ b, c * f a b i := by
  calc c * ∑ a, ∑ b, ∑ i, f a b i = ∑ a, ∑ b, ∑ i, c * f a b i := by
        simp only [Finset.mul_sum]
    _ = ∑ a, ∑ i, ∑ b, c * f a b i := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, c * f a b i := Finset.sum_comm

/-- Pointwise linearity of the pair kernel average. -/
lemma pth_pka_linear {ι : Type} [Fintype ι] (ξ : ι → ℝ) (H : ι → Phase → Phase → ℝ) (N : ℕ)
    (Z : Config N) :
    pairKernelAverage (fun x y => ∑ i, ξ i * H i x y) Z = ∑ i, ξ i * pairKernelAverage (H i) Z := by
  unfold pairKernelAverage
  have h2 : ∀ a b : Fin N, (if a < b then ∑ i, ξ i * H i (Z a) (Z b) else 0)
      = ∑ i, ξ i * (if a < b then H i (Z a) (Z b) else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [h2]
  have h3 := pth_sum3_comm ((N:ℝ)⁻¹) (fun a b i => ξ i * (if a < b then H i (Z a) (Z b) else 0))
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
