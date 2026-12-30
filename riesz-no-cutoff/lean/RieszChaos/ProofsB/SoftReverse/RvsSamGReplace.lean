module

public import RieszChaos.ProofsB.SoftReverse.RvsSamGDiag
public import RieszChaos.ProofsB.SoftReverse.RvsSamGLip

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- `|u| ≤ 2A` for the truncation `g_A`, `A ≥ 1`. -/
lemma rvsTruncGA_abs_le {A : ℝ} (hA : 1 ≤ A) (u : ℝ) : |rvsTruncGA A u| ≤ 2 * A := by
  rw [abs_of_nonneg (rvsTruncGA_nonneg hA u)]
  exact rvsTruncGA_le_two hA u

/-- On a probability space, `f²` integrable implies `|f|` integrable. -/
lemma rvs_abs_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    Integrable (fun x => |f x|) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf2) hfm.norm (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  show |f x| ≤ 1 + f x ^ 2
  have hsq : f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
  rcases le_total (|f x|) 1 with h | h
  · nlinarith [sq_nonneg (f x)]
  · nlinarith [abs_nonneg (f x)]

/-- `(∫ |f|)² ≤ ∫ f²` on a probability space. -/
lemma rvs_l1_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set c := ∫ x, |f x| ∂μ with hc
  have hI := rvs_abs_integrable μ hfm hf2
  have hnn : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (|f x| - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * |f x|) + c ^ 2 := by
    funext x
    rw [sub_sq, sq_abs]
    ring
  have hint : ∫ x, (|f x| - c) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - 2 * c * c + c ^ 2 := by
    have i1 : Integrable (fun x => f x ^ 2 - 2 * c * |f x|) μ := hf2.sub (hI.const_mul _)
    rw [e, integral_add i1 (integrable_const _), integral_sub hf2 (hI.const_mul _),
      integral_const_mul, integral_const]
    simp [hc]
  rw [hint] at hnn
  nlinarith [hnn]

/-- `∫ |f| ≤ R (√n)⁻¹` when `∫ f² ≤ R²/n`. -/
lemma rvs_l1_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hfm : AEStronglyMeasurable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    {R n : ℝ} (hR : 0 ≤ R) (hn : 0 < n) (hb : ∫ x, f x ^ 2 ∂μ ≤ R ^ 2 / n) :
    ∫ x, |f x| ∂μ ≤ R * (Real.sqrt n)⁻¹ := by
  have h1 := rvs_l1_sq_le μ hfm hf2
  have hI := rvs_abs_integrable μ hfm hf2
  have hc0 : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
  have h2 : ∫ x, |f x| ∂μ ≤ Real.sqrt (R ^ 2 / n) := by
    rw [← Real.sqrt_sq hc0]
    exact Real.sqrt_le_sqrt (h1.trans hb)
  have h3 : Real.sqrt (R ^ 2 / n) = R * (Real.sqrt n)⁻¹ := by
    rw [Real.sqrt_div' _ hn.le, Real.sqrt_sq hR, div_eq_mul_inv]
  rw [h3] at h2
  exact h2

/-- Lipschitz transfer of the one-factor integral `∫ g_A(c − F)` to `∫ g_A(c − Q)`. -/
lemma rvs_lip_integral1 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A c C : ℝ} (hA : 1 ≤ A) (hC0 : 0 ≤ C) {F Q : α → ℝ} (hF : Measurable F) (hQ : Measurable Q)
    (hbd : ∀ x, |rvsTruncGA A (c - F x) - rvsTruncGA A (c - Q x)| ≤ C * A * |F x - Q x|)
    (hI : Integrable (fun x => |F x - Q x|) μ) :
    |∫ x, rvsTruncGA A (c - F x) ∂μ - ∫ x, rvsTruncGA A (c - Q x) ∂μ|
      ≤ C * A * ∫ x, |F x - Q x| ∂μ := by
  have hgm : Measurable (rvsTruncGA A) := (rvsTruncGA_contDiff A).continuous.measurable
  have hI1 : Integrable (fun x => rvsTruncGA A (c - F x)) μ :=
    (integrable_const (2 * A)).mono' (hgm.comp (measurable_const.sub hF)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact rvsTruncGA_abs_le hA _)
  have hI2 : Integrable (fun x => rvsTruncGA A (c - Q x)) μ :=
    (integrable_const (2 * A)).mono' (hgm.comp (measurable_const.sub hQ)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact rvsTruncGA_abs_le hA _)
  rw [← integral_sub hI1 hI2]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |rvsTruncGA A (c - F x) - rvsTruncGA A (c - Q x)| ∂μ
      ≤ ∫ x, C * A * |F x - Q x| ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hI.const_mul _)
          (ae_of_all _ hbd)
    _ = C * A * ∫ x, |F x - Q x| ∂μ := integral_const_mul _ _

/-- Lipschitz transfer of the two-factor integral. -/
lemma rvs_lip_integral2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A c₀ c₁ C : ℝ} (hA : 1 ≤ A) (hC0 : 0 ≤ C) {F0 F1 Q0 Q1 : α → ℝ}
    (hF0 : Measurable F0) (hF1 : Measurable F1) (hQ0 : Measurable Q0) (hQ1 : Measurable Q1)
    (hbd : ∀ x, |rvsTruncGA A (c₀ - F0 x) * rvsTruncGA A (c₁ - F1 x)
        - rvsTruncGA A (c₀ - Q0 x) * rvsTruncGA A (c₁ - Q1 x)|
        ≤ C * A ^ 2 * (|F0 x - Q0 x| + |F1 x - Q1 x|))
    (hI0 : Integrable (fun x => |F0 x - Q0 x|) μ) (hI1 : Integrable (fun x => |F1 x - Q1 x|) μ) :
    |∫ x, rvsTruncGA A (c₀ - F0 x) * rvsTruncGA A (c₁ - F1 x) ∂μ
        - ∫ x, rvsTruncGA A (c₀ - Q0 x) * rvsTruncGA A (c₁ - Q1 x) ∂μ|
      ≤ C * A ^ 2 * (∫ x, |F0 x - Q0 x| ∂μ + ∫ x, |F1 x - Q1 x| ∂μ) := by
  have hgm : Measurable (rvsTruncGA A) := (rvsTruncGA_contDiff A).continuous.measurable
  have hA0 : 0 ≤ A := by linarith
  have hprod : ∀ (F G : α → ℝ), Measurable F → Measurable G → Integrable
      (fun x => rvsTruncGA A (c₀ - F x) * rvsTruncGA A (c₁ - G x)) μ := by
    intro F G hFm hGm
    refine (integrable_const (4 * A ^ 2)).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((hgm.comp (measurable_const.sub hFm)).mul
        (hgm.comp (measurable_const.sub hGm))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 := rvsTruncGA_abs_le hA (c₀ - F x)
      have h2 := rvsTruncGA_abs_le hA (c₁ - G x)
      calc |rvsTruncGA A (c₀ - F x)| * |rvsTruncGA A (c₁ - G x)|
          ≤ (2 * A) * (2 * A) := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        _ = 4 * A ^ 2 := by ring
  have hI1' := hprod F0 F1 hF0 hF1
  have hI2' := hprod Q0 Q1 hQ0 hQ1
  rw [← integral_sub hI1' hI2']
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |rvsTruncGA A (c₀ - F0 x) * rvsTruncGA A (c₁ - F1 x)
        - rvsTruncGA A (c₀ - Q0 x) * rvsTruncGA A (c₁ - Q1 x)| ∂μ
      ≤ ∫ x, C * A ^ 2 * (|F0 x - Q0 x| + |F1 x - Q1 x|) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
          ((hI0.add hI1).const_mul _) (ae_of_all _ hbd)
    _ = C * A ^ 2 * (∫ x, |F0 x - Q0 x| ∂μ + ∫ x, |F1 x - Q1 x| ∂μ) := by
        rw [integral_const_mul, integral_add hI0 hI1]

/-- Continuity of the form over a label set. -/
lemma rvs_samg_form_cont {m M : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Continuous (fun x : Fin M → RvsV m => rvsForm h S x) := by
  unfold rvsForm
  fun_prop

/-- Continuity of the quadratic form at the normalised label sum. -/
lemma rvsQuadY_cont {m M : ℕ} (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin M)) :
    Continuous (fun x : Fin M → RvsV m =>
      rvsQuad h ((Real.sqrt (S.card : ℝ))⁻¹ • ∑ i ∈ S, x i)) := by
  unfold rvsQuad
  fun_prop


/-- Replacement estimate for two forms (G7b, first and second term). -/
theorem rvs_samg_replace (hL : RvsLindStmt) (hD : RvsDiagStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m M n : ℕ) (P : Measure (RvsV m)) [IsProbabilityMeasure P]
      (h₀ h₁ : RvsV m →L[ℝ] RvsV m) (S₀ S₁ : Finset (Fin M)) (K R L A c₀ c₁ : ℝ),
      (∫ x, x ∂P = 0) →
      (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
      (∀ᵐ x ∂P, ‖x‖ ≤ K) →
      RvsSymm h₀ → RvsSymm h₁ → 0 < n → n ≤ S₀.card → n ≤ S₁.card →
      (∀ᵐ x ∂P, ‖h₀ x‖ ≤ R) → (∀ᵐ x ∂P, ‖h₁ x‖ ≤ R) →
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h₀ y)| ≤ L) →
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h₁ y)| ≤ L) →
      rvsHS h₀ ≤ R ^ 2 → rvsHS h₁ ≤ R ^ 2 → 1 ≤ A →
      |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x)
          ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
            * rvsTruncGA A (c₁ - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i))
          ∂(Measure.pi fun _ : Fin M => rvsGamma m)|
      ≤ C * (A ^ 2 * M * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
            ^ (3 / 4 : ℝ) + A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹) := by
  obtain ⟨Cs, hCs⟩ := hL
  obtain ⟨K₀, hK₀0, hK₀⟩ := rvsTruncProd_spec
  obtain ⟨CL, hCL0, hCL⟩ := rvs_samg_lip
  refine ⟨|Cs 2| * (8 * K₀ ^ 2) + 2 * CL, by positivity, ?_⟩
  intro m M n P _ h₀ h₁ S₀ S₁ K R L A c₀ c₁ hmean hcov hKb hs0 hs1 hn hc0 hc1 hR0 hR1 hL0 hL1
    hH0 hH1 hA
  have hA0 : 0 < A := by linarith
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hR0.exists
    exact (norm_nonneg _).trans hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod := hK₀ 2 A hA c₀ c₁ 1 1 (by simp) (by simp)
  have hC3 : ContDiff ℝ 3
      (fun y : Fin 2 → ℝ => rvsTruncGA A (c₀ - 1 * y 0) * rvsTruncGA A (c₁ - 1 * y 1)) :=
    (hprod 0 1 0).2.1
  have hMb : ∀ y : Fin 2 → ℝ, ‖iteratedFDeriv ℝ 3
      (fun y : Fin 2 → ℝ => rvsTruncGA A (c₀ - 1 * y 0) * rvsTruncGA A (c₁ - 1 * y 1)) y‖
      ≤ 8 * K₀ ^ 2 * A ^ 2 := fun y => (hprod 0 1 y).2.2.2
  have hBb : ∀ y : Fin 2 → ℝ,
      |rvsTruncGA A (c₀ - 1 * y 0) * rvsTruncGA A (c₁ - 1 * y 1)| ≤ 4 * A ^ 2 :=
    fun y => (hprod 0 1 y).2.2.1
  have hLind := hCs m M 2 n P ![S₀, S₁] ![h₀, h₁] K R L (8 * K₀ ^ 2 * A ^ 2)
    (fun y : Fin 2 → ℝ => rvsTruncGA A (c₀ - 1 * y 0) * rvsTruncGA A (c₁ - 1 * y 1))
    hmean hcov hKb (Fin.forall_fin_two.2 ⟨hs0, hs1⟩) hn
    (Fin.forall_fin_two.2 ⟨hc0, hc1⟩) (Fin.forall_fin_two.2 ⟨hR0, hR1⟩)
    (Fin.forall_fin_two.2 ⟨hL0, hL1⟩) (Fin.forall_fin_two.2 ⟨hH0, hH1⟩) hC3 hMb ⟨4 * A ^ 2, hBb⟩
  set X : ℝ := ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
    ^ (3 / 4 : ℝ) with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    positivity
  have hLind' : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x)
          ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x)
          ∂(Measure.pi fun _ : Fin M => rvsGamma m)|
      ≤ Cs 2 * (8 * K₀ ^ 2 * A ^ 2) * M * X := by
    simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hLind
    exact hLind
  have hbd : ∀ x : Fin M → RvsV m,
      |rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x)
        - rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
          * rvsTruncGA A (c₁ - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i))|
      ≤ CL * A ^ 2 * (|rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)|
        + |rvsForm h₁ S₁ x - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)|) := by
    intro x
    have := hCL 2 A hA c₀ c₁ 1 1 (by simp) (by simp) 0 1
      ![rvsForm h₀ S₀ x, rvsForm h₁ S₁ x]
      ![rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i),
        rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul] using this
  set γM := Measure.pi fun _ : Fin M => rvsGamma m with hγM
  have hSpos0 : 0 < S₀.card := Nat.lt_of_lt_of_le hn hc0
  have hSpos1 : 0 < S₁.card := Nat.lt_of_lt_of_le hn hc1
  obtain ⟨hI0, hb0⟩ := rvs_samg_diag hD S₀ h₀ hs0 hSpos0
  obtain ⟨hI1, hb1⟩ := rvs_samg_diag hD S₁ h₁ hs1 hSpos1
  have hcard0 : (n : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hc0
  have hcard1 : (n : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hc1
  have hL2_0 : ∫ x, (rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)) ^ 2
      ∂γM ≤ R ^ 2 / n := by
    refine hb0.trans ?_
    calc rvsHS h₀ / (S₀.card : ℝ) ≤ R ^ 2 / (S₀.card : ℝ) := by gcongr
      _ ≤ R ^ 2 / n := by gcongr
  have hL2_1 : ∫ x, (rvsForm h₁ S₁ x - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)) ^ 2
      ∂γM ≤ R ^ 2 / n := by
    refine hb1.trans ?_
    calc rvsHS h₁ / (S₁.card : ℝ) ≤ R ^ 2 / (S₁.card : ℝ) := by gcongr
      _ ≤ R ^ 2 / n := by gcongr
  have hl1_0 := rvs_l1_bound γM
    ((rvs_samg_form_cont h₀ S₀).sub (rvsQuadY_cont h₀ S₀)).aestronglyMeasurable hI0 hR hnR hL2_0
  have hl1_1 := rvs_l1_bound γM
    ((rvs_samg_form_cont h₁ S₁).sub (rvsQuadY_cont h₁ S₁)).aestronglyMeasurable hI1 hR hnR hL2_1
  have hI1' : Integrable (fun x => |rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)|) γM :=
    rvs_abs_integrable γM ((rvs_samg_form_cont h₀ S₀).sub (rvsQuadY_cont h₀ S₀)).aestronglyMeasurable hI0
  have hI1'' : Integrable (fun x => |rvsForm h₁ S₁ x - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)|) γM :=
    rvs_abs_integrable γM ((rvs_samg_form_cont h₁ S₁).sub (rvsQuadY_cont h₁ S₁)).aestronglyMeasurable hI1
  have hlip := rvs_lip_integral2 γM hA hCL0 (rvs_samg_form_cont h₀ S₀).measurable
    (rvs_samg_form_cont h₁ S₁).measurable (rvsQuadY_cont h₀ S₀).measurable
    (rvsQuadY_cont h₁ S₁).measurable hbd hI1' hI1''
  have hgauss : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x) ∂γM
        - ∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
          * rvsTruncGA A (c₁ - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)) ∂γM|
      ≤ CL * A ^ 2 * (R * (Real.sqrt (n : ℝ))⁻¹ + R * (Real.sqrt (n : ℝ))⁻¹) := by
    refine hlip.trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add hl1_0 hl1_1) (by positivity)
  have hT1 : 0 ≤ A ^ 2 * M * X := by positivity
  have hT2 : 0 ≤ A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hterm1 : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x)
          ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x) ∂γM|
      ≤ |Cs 2| * (8 * K₀ ^ 2) * (A ^ 2 * M * X) := by
    refine hLind'.trans ?_
    have e : Cs 2 * (8 * K₀ ^ 2 * A ^ 2) * M * X = Cs 2 * (8 * K₀ ^ 2) * (A ^ 2 * M * X) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hT1
  have hsplit := abs_sub_le (∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x)
      * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x) ∂(Measure.pi fun _ : Fin M => P))
    (∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) * rvsTruncGA A (c₁ - rvsForm h₁ S₁ x) ∂γM)
    (∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
          * rvsTruncGA A (c₁ - rvsQuad h₁ ((Real.sqrt (S₁.card : ℝ))⁻¹ • ∑ i ∈ S₁, x i)) ∂γM)
  have hc1 : 0 ≤ |Cs 2| * (8 * K₀ ^ 2) := by positivity
  have hc2 : 0 ≤ 2 * CL := by linarith
  have hfin : (|Cs 2| * (8 * K₀ ^ 2) + 2 * CL) * (A ^ 2 * M * X + A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹)
      = |Cs 2| * (8 * K₀ ^ 2) * (A ^ 2 * M * X) + 2 * CL * (A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹)
        + (|Cs 2| * (8 * K₀ ^ 2) * (A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹)
          + 2 * CL * (A ^ 2 * M * X)) := by ring
  have hpos : 0 ≤ |Cs 2| * (8 * K₀ ^ 2) * (A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹)
      + 2 * CL * (A ^ 2 * M * X) := by positivity
  have hterm2 : 2 * CL * (A ^ 2 * R * (Real.sqrt (n : ℝ))⁻¹)
      = CL * A ^ 2 * (R * (Real.sqrt (n : ℝ))⁻¹ + R * (Real.sqrt (n : ℝ))⁻¹) := by ring
  rw [hfin]
  have hgauss' := hgauss
  rw [hterm2] at *
  linarith [hsplit, hterm1, hgauss']

/-- Replacement estimate for one form, `g_A(c₀ − form)` (G7b, one-factor version). -/
theorem rvs_samg_replace1 (hL : RvsLindStmt) (hD : RvsDiagStmt) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m M n : ℕ) (P : Measure (RvsV m)) [IsProbabilityMeasure P]
      (h₀ : RvsV m →L[ℝ] RvsV m) (S₀ : Finset (Fin M)) (K R L A c₀ : ℝ),
      (∫ x, x ∂P = 0) →
      (∀ a b : RvsV m, ∫ x, inner ℝ x a * inner ℝ x b ∂P = inner ℝ a b) →
      (∀ᵐ x ∂P, ‖x‖ ≤ K) →
      RvsSymm h₀ → 0 < n → n ≤ S₀.card →
      (∀ᵐ x ∂P, ‖h₀ x‖ ≤ R) →
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h₀ y)| ≤ L) →
      rvsHS h₀ ≤ R ^ 2 → 1 ≤ A →
      |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
          ∂(Measure.pi fun _ : Fin M => rvsGamma m)|
      ≤ C * (A * M * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
            ^ (3 / 4 : ℝ) + A * R * (Real.sqrt (n : ℝ))⁻¹) := by
  obtain ⟨Cs, hCs⟩ := hL
  obtain ⟨K₀, hK₀0, hK₀⟩ := rvsTruncProd_spec
  obtain ⟨C₁, hC₁⟩ := rvsTruncScale_deriv
  refine ⟨|Cs 1| * K₀ + |C₁|, by positivity, ?_⟩
  intro m M n P _ h₀ S₀ K R L A c₀ hmean hcov hKb hs0 hn hc0 hR0 hL0 hH0 hA
  have hR : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hR0.exists
    exact (norm_nonneg _).trans hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsingle := hK₀ 1 A hA c₀ c₀ 1 1 (by simp) (by simp) 0 0
  have hgc : ContDiff ℝ 3 (rvsTruncGA A) := (rvsTruncGA_contDiff A).of_le (WithTop.coe_le_coe.2 le_top)
  have hC3 : ContDiff ℝ 3 (fun y : Fin 1 → ℝ => rvsTruncGA A (c₀ - 1 * y 0)) :=
    ContDiff.comp (g := rvsTruncGA A) (f := fun y : Fin 1 → ℝ => c₀ - 1 * y 0) hgc
      (by fun_prop)
  have hMb : ∀ y : Fin 1 → ℝ, ‖iteratedFDeriv ℝ 3
      (fun y : Fin 1 → ℝ => rvsTruncGA A (c₀ - 1 * y 0)) y‖ ≤ K₀ * A :=
    fun y => (hsingle y).1
  have hBb : ∀ y : Fin 1 → ℝ, |rvsTruncGA A (c₀ - 1 * y 0)| ≤ 2 * A :=
    fun y => rvsTruncGA_abs_le hA _
  have hLind := hCs m M 1 n P ![S₀] ![h₀] K R L (K₀ * A)
    (fun y : Fin 1 → ℝ => rvsTruncGA A (c₀ - 1 * y 0))
    hmean hcov hKb (Fin.forall_fin_one.2 hs0) hn
    (Fin.forall_fin_one.2 hc0) (Fin.forall_fin_one.2 hR0)
    (Fin.forall_fin_one.2 hL0) (Fin.forall_fin_one.2 hH0) hC3 hMb ⟨2 * A, hBb⟩
  set X : ℝ := ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2)
    ^ (3 / 4 : ℝ) with hXdef
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    positivity
  have hLind' : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂(Measure.pi fun _ : Fin M => rvsGamma m)|
      ≤ Cs 1 * (K₀ * A) * M * X := by
    simp only [one_mul, Matrix.cons_val_zero] at hLind
    exact hLind
  set γM := Measure.pi fun _ : Fin M => rvsGamma m with hγM
  have hSpos0 : 0 < S₀.card := Nat.lt_of_lt_of_le hn hc0
  obtain ⟨hI0, hb0⟩ := rvs_samg_diag hD S₀ h₀ hs0 hSpos0
  have hcard0 : (n : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hc0
  have hL2 : ∫ x, (rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)) ^ 2
      ∂γM ≤ R ^ 2 / n := by
    refine hb0.trans ?_
    calc rvsHS h₀ / (S₀.card : ℝ) ≤ R ^ 2 / (S₀.card : ℝ) := by gcongr
      _ ≤ R ^ 2 / n := by gcongr
  have hl1 := rvs_l1_bound γM
    ((rvs_samg_form_cont h₀ S₀).sub (rvsQuadY_cont h₀ S₀)).aestronglyMeasurable hI0 hR hnR hL2
  have hI1' : Integrable (fun x => |rvsForm h₀ S₀ x
      - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)|) γM :=
    rvs_abs_integrable γM ((rvs_samg_form_cont h₀ S₀).sub (rvsQuadY_cont h₀ S₀)).aestronglyMeasurable hI0
  have hbd : ∀ x : Fin M → RvsV m,
      |rvsTruncGA A (c₀ - rvsForm h₀ S₀ x)
        - rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))|
      ≤ |C₁| * A * |rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)| := by
    intro x
    have := rvsTruncGA_lip C₁ hC₁ hA (c₀ - rvsForm h₀ S₀ x)
      (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
    have e : c₀ - rvsForm h₀ S₀ x - (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i))
        = -(rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)) := by
      ring
    rw [e, abs_neg] at this
    exact this
  have hlip := rvs_lip_integral1 γM hA (abs_nonneg C₁) (rvs_samg_form_cont h₀ S₀).measurable
    (rvsQuadY_cont h₀ S₀).measurable hbd hI1'
  have hgauss : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂γM
        - ∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)) ∂γM|
      ≤ |C₁| * (A * R * (Real.sqrt (n : ℝ))⁻¹) := by
    refine hlip.trans ?_
    have := mul_le_mul_of_nonneg_left hl1 (by positivity : (0 : ℝ) ≤ |C₁| * A)
    calc |C₁| * A * ∫ x, |rvsForm h₀ S₀ x - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)| ∂γM
        ≤ |C₁| * A * (R * (Real.sqrt (n : ℝ))⁻¹) := this
      _ = |C₁| * (A * R * (Real.sqrt (n : ℝ))⁻¹) := by ring
  have hT1 : 0 ≤ A * M * X := by positivity
  have hT2 : 0 ≤ A * R * (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hterm1 : |∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂(Measure.pi fun _ : Fin M => P)
        - ∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂γM|
      ≤ |Cs 1| * K₀ * (A * M * X) := by
    refine hLind'.trans ?_
    have e : Cs 1 * (K₀ * A) * M * X = Cs 1 * K₀ * (A * M * X) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hK₀0) hT1
  have hsplit := abs_sub_le (∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x)
      ∂(Measure.pi fun _ : Fin M => P))
    (∫ x, rvsTruncGA A (c₀ - rvsForm h₀ S₀ x) ∂γM)
    (∫ x, rvsTruncGA A (c₀ - rvsQuad h₀ ((Real.sqrt (S₀.card : ℝ))⁻¹ • ∑ i ∈ S₀, x i)) ∂γM)
  have hc1 : 0 ≤ |Cs 1| * K₀ := by positivity
  have hc2 : 0 ≤ |C₁| := abs_nonneg _
  have hfin : (|Cs 1| * K₀ + |C₁|) * (A * M * X + A * R * (Real.sqrt (n : ℝ))⁻¹)
      = |Cs 1| * K₀ * (A * M * X) + |C₁| * (A * R * (Real.sqrt (n : ℝ))⁻¹)
        + (|Cs 1| * K₀ * (A * R * (Real.sqrt (n : ℝ))⁻¹) + |C₁| * (A * M * X)) := by ring
  have hpos : 0 ≤ |Cs 1| * K₀ * (A * R * (Real.sqrt (n : ℝ))⁻¹) + |C₁| * (A * M * X) := by
    positivity
  rw [hfin]
  linarith [hsplit, hterm1, hgauss]

end RieszChaos.ProofsB
