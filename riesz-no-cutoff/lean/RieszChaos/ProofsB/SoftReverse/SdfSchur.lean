module

public import RieszChaos.ProofsB.Schatten4Bridge
public import RieszChaos.Proofs.SchurOperator

/-! # Generic Schatten-4 bound from a pointwise majorant (prefix `sdf_`)

For a kernel `R` on a probability space `(X, μ)` with `|R w z| ≤ g₁ w z + g₂ w z` (bounded measurable
nonnegative `g_i` with uniform row/column bounds and column `L²`-bounds), the operator represented by `R` is
in `S_4` and `‖T‖_{S_4}^4 ≤ 4 Σ_{i,j} ((α_i+α_j)/2) b_i b_j`.
The proof: `‖T‖_{S_4}^4 ≤ ‖A‖²_{L²(μ×μ)}` with the composition majorant `A(z,z') = ∫ G(w,z) G(w,z') dμ(w)`,
`G = g₁ + g₂`; `A` splits into four cross terms `x_{ij}`, each with `0 ≤ x_{ij} ≤ (α_i+α_j)/2` (AM-GM) and
`∫∫ x_{ij} ≤ b_i b_j` (Fubini). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

lemma sdf_integrable_of_bdd {ν : Measure X} [IsFiniteMeasure ν] {F : X → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma sdf_integrable_prod_of_bdd {μ : Measure X} [IsFiniteMeasure μ] {F : X → X → ℝ}
    (hF : Measurable (Function.uncurry F)) {C : ℝ} (hC : ∀ z z', |F z z'| ≤ C) :
    Integrable (Function.uncurry F) (μ.prod μ) :=
  sdf_integrable_of_bdd hF (fun p => hC p.1 p.2)

lemma sdf_abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

lemma sdf_meas_fix_snd {P : X → X → ℝ} (hP : Measurable (Function.uncurry P)) (z : X) :
    Measurable (fun w => P w z) :=
  hP.comp (measurable_id.prodMk measurable_const)

lemma sdf_meas_fix_fst {P : X → X → ℝ} (hP : Measurable (Function.uncurry P)) (w : X) :
    Measurable (fun z => P w z) :=
  hP.comp (measurable_const.prodMk measurable_id)

/-- The composition kernel `∫ P(w,z) Q(w,z') dμ(w)`. -/
noncomputable def sdfCross (μ : Measure X) (P Q : X → X → ℝ) (z z' : X) : ℝ :=
  ∫ w, P w z * Q w z' ∂μ

lemma sdf_mul_measurable {P Q : X → X → ℝ} (hP : Measurable (Function.uncurry P))
    (hQ : Measurable (Function.uncurry Q)) (z z' : X) :
    Measurable (fun w => P w z * Q w z') :=
  (sdf_meas_fix_snd hP z).mul (sdf_meas_fix_snd hQ z')

lemma sdfCross_measurable {μ : Measure X} [IsFiniteMeasure μ] {P Q : X → X → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (sdfCross μ P Q)) := by
  have hF : Measurable (fun q : (X × X) × X => P q.2 q.1.1 * Q q.2 q.1.2) := by
    refine Measurable.mul ?_ ?_
    · exact hP.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    · exact hQ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hS := (hF.stronglyMeasurable).integral_prod_right' (ν := μ)
  exact hS.measurable

/-- AM-GM: `∫ P(w,z) Q(w,z') dμ(w) ≤ (α + β)/2` if `∫ P(·,z)² ≤ α` and `∫ Q(·,z')² ≤ β`. -/
lemma sdfCross_le_amgm {μ : Measure X} [IsProbabilityMeasure μ] {P Q : X → X → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {MP MQ : ℝ} (hPb : ∀ w z, |P w z| ≤ MP) (hQb : ∀ w z, |Q w z| ≤ MQ)
    {α β : ℝ} (hα : ∀ z, ∫ w, P w z ^ 2 ∂μ ≤ α) (hβ : ∀ z, ∫ w, Q w z ^ 2 ∂μ ≤ β)
    (z z' : X) : sdfCross μ P Q z z' ≤ (α + β) / 2 := by
  have hi1 : Integrable (fun w => P w z ^ 2) μ :=
    sdf_integrable_of_bdd ((sdf_meas_fix_snd hP z).pow_const 2) (C := MP ^ 2) (fun w => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hPb w z) 2)
  have hi2 : Integrable (fun w => Q w z' ^ 2) μ :=
    sdf_integrable_of_bdd ((sdf_meas_fix_snd hQ z').pow_const 2) (C := MQ ^ 2) (fun w => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb w z') 2)
  have hint : Integrable (fun w => P w z * Q w z') μ :=
    sdf_integrable_of_bdd (sdf_mul_measurable hP hQ z z') (C := MP * MQ)
      (fun w => sdf_abs_mul_le (hPb w z) (hQb w z'))
  unfold sdfCross
  calc ∫ w, P w z * Q w z' ∂μ ≤ ∫ w, (P w z ^ 2 + Q w z' ^ 2) / 2 ∂μ := by
        apply integral_mono hint ((hi1.add hi2).div_const 2)
        intro w
        show P w z * Q w z' ≤ (P w z ^ 2 + Q w z' ^ 2) / 2
        nlinarith [sq_nonneg (P w z - Q w z')]
    _ = (∫ w, P w z ^ 2 ∂μ + ∫ w, Q w z' ^ 2 ∂μ) / 2 := by
        rw [integral_div, integral_add hi1 hi2]
    _ ≤ (α + β) / 2 := by
        have h1 := hα z
        have h2 := hβ z'
        linarith

/-- Fubini: `∫_z ∫_z' ∫_w P(w,z) Q(w,z') ≤ b_P b_Q` when the row integrals of `P` and `Q` are bounded. -/
lemma sdfCross_tonelli {μ : Measure X} [IsProbabilityMeasure μ] {P Q : X → X → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {MP MQ : ℝ} (hPb : ∀ w z, |P w z| ≤ MP) (hQb : ∀ w z, |Q w z| ≤ MQ)
    (hPn : ∀ w z, 0 ≤ P w z) (hQn : ∀ w z, 0 ≤ Q w z)
    {bP bQ : ℝ} (hbP : 0 ≤ bP) (_hbQ : 0 ≤ bQ)
    (hrowP : ∀ w, ∫ z, P w z ∂μ ≤ bP) (hrowQ : ∀ w, ∫ z, Q w z ∂μ ≤ bQ) :
    ∫ z, ∫ z', sdfCross μ P Q z z' ∂μ ∂μ ≤ bP * bQ := by
  -- the row integrals as measurable functions of the first variable
  have hBm : Measurable (fun w => ∫ z', Q w z' ∂μ) :=
    (hQ.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have hRm : Measurable (fun w => ∫ z, P w z ∂μ) :=
    (hP.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have hBn : ∀ w, 0 ≤ ∫ z', Q w z' ∂μ := fun w => integral_nonneg (hQn w)
  have hRn : ∀ w, 0 ≤ ∫ z, P w z ∂μ := fun w => integral_nonneg (hPn w)
  have hBle : ∀ w, |∫ z', Q w z' ∂μ| ≤ bQ := fun w => by
    rw [abs_of_nonneg (hBn w)]; exact hrowQ w
  -- Step A: the inner integral in `z'`
  have hA : ∀ z, ∫ z', sdfCross μ P Q z z' ∂μ = ∫ w, P w z * (∫ z', Q w z' ∂μ) ∂μ := by
    intro z
    have hmeas : Measurable (Function.uncurry fun (z' w : X) => P w z * Q w z') := by
      show Measurable (fun p : X × X => P p.2 z * Q p.2 p.1)
      exact (sdf_meas_fix_snd hP z).comp measurable_snd |>.mul
        (hQ.comp (measurable_snd.prodMk measurable_fst))
    have hint : Integrable (Function.uncurry fun (z' w : X) => P w z * Q w z') (μ.prod μ) :=
      sdf_integrable_of_bdd hmeas (C := MP * MQ) (fun p => sdf_abs_mul_le (hPb p.2 z) (hQb p.2 p.1))
    have hsw := integral_integral_swap (μ := μ) (ν := μ) hint
    unfold sdfCross
    rw [hsw]
    congr 1
    ext w
    rw [integral_const_mul]
  -- Step B: swap the outer integrals
  have hB : ∫ z, ∫ z', sdfCross μ P Q z z' ∂μ ∂μ
      = ∫ w, (∫ z, P w z ∂μ) * (∫ z', Q w z' ∂μ) ∂μ := by
    simp_rw [hA]
    have hmeas : Measurable (Function.uncurry fun (z w : X) => P w z * (∫ z', Q w z' ∂μ)) := by
      show Measurable (fun p : X × X => P p.2 p.1 * (∫ z', Q p.2 z' ∂μ))
      exact (hP.comp (measurable_snd.prodMk measurable_fst)).mul (hBm.comp measurable_snd)
    have hint : Integrable (Function.uncurry fun (z w : X) => P w z * (∫ z', Q w z' ∂μ)) (μ.prod μ) :=
      sdf_integrable_of_bdd hmeas (C := MP * bQ) (fun p => sdf_abs_mul_le (hPb p.2 p.1) (hBle p.2))
    rw [integral_integral_swap (μ := μ) (ν := μ) hint]
    congr 1
    ext w
    rw [integral_mul_const]
  rw [hB]
  -- Step C: bound the outer integral
  have hint : Integrable (fun w => (∫ z, P w z ∂μ) * (∫ z', Q w z' ∂μ)) μ :=
    sdf_integrable_of_bdd (hRm.mul hBm) (C := bP * bQ) (fun w => by
      rw [abs_of_nonneg (mul_nonneg (hRn w) (hBn w))]
      exact mul_le_mul (hrowP w) (hrowQ w) (hBn w) hbP)
  calc ∫ w, (∫ z, P w z ∂μ) * (∫ z', Q w z' ∂μ) ∂μ ≤ ∫ _w, bP * bQ ∂μ := by
        apply integral_mono hint (integrable_const _)
        intro w
        exact mul_le_mul (hrowP w) (hrowQ w) (hBn w) hbP
    _ = bP * bQ := by simp

lemma sdf_int_pair {μ : Measure X} [IsFiniteMeasure μ] {P Q : X → X → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {MP MQ : ℝ} (hPb : ∀ w z, |P w z| ≤ MP) (hQb : ∀ w z, |Q w z| ≤ MQ) (z z' : X) :
    Integrable (fun w => P w z * Q w z') μ :=
  sdf_integrable_of_bdd (sdf_mul_measurable hP hQ z z') (C := MP * MQ)
    (fun w => sdf_abs_mul_le (hPb w z) (hQb w z'))

/-- The four properties of a cross kernel `sdfCross μ P Q` used below. -/
lemma sdf_pair {μ : Measure X} [IsProbabilityMeasure μ] {P Q : X → X → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {MP MQ : ℝ} (hPb : ∀ w z, |P w z| ≤ MP) (hQb : ∀ w z, |Q w z| ≤ MQ)
    (hPn : ∀ w z, 0 ≤ P w z) (hQn : ∀ w z, 0 ≤ Q w z)
    {α β bP bQ : ℝ} (hα : ∀ z, ∫ w, P w z ^ 2 ∂μ ≤ α) (hβ : ∀ z, ∫ w, Q w z ^ 2 ∂μ ≤ β)
    (hbP : 0 ≤ bP) (hbQ : 0 ≤ bQ) (hrowP : ∀ w, ∫ z, P w z ∂μ ≤ bP)
    (hrowQ : ∀ w, ∫ z, Q w z ∂μ ≤ bQ) :
    Measurable (Function.uncurry (sdfCross μ P Q)) ∧
    (∀ z z', 0 ≤ sdfCross μ P Q z z') ∧
    (∀ z z', sdfCross μ P Q z z' ≤ (α + β) / 2) ∧
    ∫ p : X × X, sdfCross μ P Q p.1 p.2 ∂(μ.prod μ) ≤ bP * bQ := by
  have hm := sdfCross_measurable (μ := μ) hP hQ
  have hle : ∀ z z', sdfCross μ P Q z z' ≤ (α + β) / 2 := fun z z' =>
    sdfCross_le_amgm hP hQ hPb hQb hα hβ z z'
  have hnn : ∀ z z', 0 ≤ sdfCross μ P Q z z' := fun z z' =>
    integral_nonneg fun w => mul_nonneg (hPn w z) (hQn w z')
  have hint : Integrable (Function.uncurry (sdfCross μ P Q)) (μ.prod μ) := by
    refine sdf_integrable_prod_of_bdd hm (C := (α + β) / 2) (fun z z' => ?_)
    rw [abs_of_nonneg (hnn z z')]
    exact hle z z'
  refine ⟨hm, hnn, hle, ?_⟩
  have h1 := integral_prod (Function.uncurry (sdfCross μ P Q)) hint
  have h2 : ∫ p : X × X, sdfCross μ P Q p.1 p.2 ∂(μ.prod μ)
      = ∫ z, ∫ z', sdfCross μ P Q z z' ∂μ ∂μ := h1
  rw [h2]
  exact sdfCross_tonelli hP hQ hPb hQb hPn hQn hbP hbQ hrowP hrowQ

/-- Real algebra: `(Σ x_k)² ≤ 4 Σ c_k x_k` when `0 ≤ x_k ≤ c_k`. -/
lemma sdf_sq_four (x1 x2 x3 x4 c1 c2 c3 c4 : ℝ) (h1 : 0 ≤ x1) (h1' : x1 ≤ c1) (h2 : 0 ≤ x2)
    (h2' : x2 ≤ c2) (h3 : 0 ≤ x3) (h3' : x3 ≤ c3) (h4 : 0 ≤ x4) (h4' : x4 ≤ c4) :
    (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4) := by
  have k1 := mul_le_mul_of_nonneg_right h1' h1
  have k2 := mul_le_mul_of_nonneg_right h2' h2
  have k3 := mul_le_mul_of_nonneg_right h3' h3
  have k4 := mul_le_mul_of_nonneg_right h4' h4
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x2 - x3),
    sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]

/-- **Generic Schatten-4 bound.** A kernel `R` with `|R w z| ≤ g₁ w z + g₂ w z` (bounded measurable nonnegative
`g_i`, row bounds `b_i` (second variable integrated), column bounds `c_i` (first variable integrated), column
`L²` bounds `α_i`) is represented by an operator `T` on `L²(μ)` with
`‖T‖_{S_4}^4 ≤ 4 Σ_{i,j} ((α_i+α_j)/2) b_i b_j`. -/
theorem sdf_schur_S4 {μ : Measure X} [IsProbabilityMeasure μ] {R g₁ g₂ : X → X → ℝ}
    (hRm : Measurable (Function.uncurry R))
    (hg₁m : Measurable (Function.uncurry g₁)) (hg₂m : Measurable (Function.uncurry g₂))
    {M₁ M₂ : ℝ} (hg₁n : ∀ w z, 0 ≤ g₁ w z) (hg₂n : ∀ w z, 0 ≤ g₂ w z)
    (hg₁b : ∀ w z, |g₁ w z| ≤ M₁) (hg₂b : ∀ w z, |g₂ w z| ≤ M₂)
    (hRg : ∀ w z, |R w z| ≤ g₁ w z + g₂ w z)
    {α₁ α₂ b₁ b₂ c₁ c₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₂0 : 0 ≤ α₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hα₁ : ∀ z, ∫ w, g₁ w z ^ 2 ∂μ ≤ α₁) (hα₂ : ∀ z, ∫ w, g₂ w z ^ 2 ∂μ ≤ α₂)
    (hrow₁ : ∀ w, ∫ z, g₁ w z ∂μ ≤ b₁) (hrow₂ : ∀ w, ∫ z, g₂ w z ∂μ ≤ b₂)
    (hcol₁ : ∀ z, ∫ w, g₁ w z ∂μ ≤ c₁) (hcol₂ : ∀ z, ∫ w, g₂ w z ∂μ ≤ c₂) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, RepresentsIntegralOperator R T ∧
      ∃ h : IsSchatten4 T, schatten4Norm T h ^ 4 ≤
        4 * ((α₁ + α₁) / 2 * (b₁ * b₁) + (α₁ + α₂) / 2 * (b₁ * b₂)
          + (α₂ + α₁) / 2 * (b₂ * b₁) + (α₂ + α₂) / 2 * (b₂ * b₂)) := by
  obtain ⟨m11, n11, l11, I11⟩ := sdf_pair hg₁m hg₁m hg₁b hg₁b hg₁n hg₁n hα₁ hα₁ hb₁ hb₁ hrow₁ hrow₁
  obtain ⟨m12, n12, l12, I12⟩ := sdf_pair hg₁m hg₂m hg₁b hg₂b hg₁n hg₂n hα₁ hα₂ hb₁ hb₂ hrow₁ hrow₂
  obtain ⟨m21, n21, l21, I21⟩ := sdf_pair hg₂m hg₁m hg₂b hg₁b hg₂n hg₁n hα₂ hα₁ hb₂ hb₁ hrow₂ hrow₁
  obtain ⟨m22, n22, l22, I22⟩ := sdf_pair hg₂m hg₂m hg₂b hg₂b hg₂n hg₂n hα₂ hα₂ hb₂ hb₂ hrow₂ hrow₂
  -- the composition majorant
  obtain ⟨A, hAdef⟩ : ∃ A : X → X → ℝ, A = fun z z' => sdfCross μ g₁ g₁ z z' + sdfCross μ g₁ g₂ z z'
      + sdfCross μ g₂ g₁ z z' + sdfCross μ g₂ g₂ z z' := ⟨_, rfl⟩
  have hAval : ∀ z z', A z z' = sdfCross μ g₁ g₁ z z' + sdfCross μ g₁ g₂ z z'
      + sdfCross μ g₂ g₁ z z' + sdfCross μ g₂ g₂ z z' := fun z z' => by rw [hAdef]
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (α₁ + α₁) / 2 + (α₁ + α₂) / 2 + (α₂ + α₁) / 2 + (α₂ + α₂) / 2 :=
    ⟨_, rfl⟩
  have c11 : 0 ≤ (α₁ + α₁) / 2 := by linarith
  have c12 : 0 ≤ (α₁ + α₂) / 2 := by linarith
  have c21 : 0 ≤ (α₂ + α₁) / 2 := by linarith
  have c22 : 0 ≤ (α₂ + α₂) / 2 := by linarith
  have hA0 : ∀ z z', 0 ≤ A z z' := fun z z' => by
    rw [hAval]; linarith [n11 z z', n12 z z', n21 z z', n22 z z']
  have hAle : ∀ z z', A z z' ≤ K0 := fun z z' => by
    rw [hAval, hK0]; linarith [l11 z z', l12 z z', l21 z z', l22 z z']
  have hAm : Measurable (Function.uncurry A) := by
    rw [hAdef]
    exact (((m11.add m12).add m21).add m22)
  have hG : ∀ z z', ∫ w, (g₁ w z + g₂ w z) * (g₁ w z' + g₂ w z') ∂μ = A z z' := by
    intro z z'
    have hpt : ∀ w, (g₁ w z + g₂ w z) * (g₁ w z' + g₂ w z')
        = g₁ w z * g₁ w z' + g₁ w z * g₂ w z' + g₂ w z * g₁ w z' + g₂ w z * g₂ w z' :=
      fun w => by ring
    simp only [hpt]
    have Ia := sdf_int_pair (μ := μ) hg₁m hg₁m hg₁b hg₁b z z'
    have Ib := sdf_int_pair (μ := μ) hg₁m hg₂m hg₁b hg₂b z z'
    have Ic := sdf_int_pair (μ := μ) hg₂m hg₁m hg₂b hg₁b z z'
    have Id := sdf_int_pair (μ := μ) hg₂m hg₂m hg₂b hg₂b z z'
    have hI2 : Integrable (fun w => g₁ w z * g₁ w z' + g₁ w z * g₂ w z') μ := Ia.add Ib
    have hI3 : Integrable (fun w => g₁ w z * g₁ w z' + g₁ w z * g₂ w z' + g₂ w z * g₁ w z') μ :=
      hI2.add Ic
    rw [integral_add hI3 Id, integral_add hI2 Ic, integral_add Ia Ib, hAval]
    rfl
  have hGb : ∀ w z, |g₁ w z + g₂ w z| ≤ M₁ + M₂ := fun w z => by
    rw [abs_of_nonneg (add_nonneg (hg₁n w z) (hg₂n w z))]
    linarith [le_abs_self (g₁ w z), le_abs_self (g₂ w z), hg₁b w z, hg₂b w z]
  have hRb : ∀ w z, |R w z| ≤ M₁ + M₂ := fun w z =>
    (hRg w z).trans (le_trans (le_abs_self _) (hGb w z))
  have hGGint : ∀ z z', Integrable (fun w => (g₁ w z + g₂ w z) * (g₁ w z' + g₂ w z')) μ :=
    fun z z' => sdf_integrable_of_bdd
      (((sdf_meas_fix_snd hg₁m z).add (sdf_meas_fix_snd hg₂m z)).mul
        ((sdf_meas_fix_snd hg₁m z').add (sdf_meas_fix_snd hg₂m z')))
      (C := (M₁ + M₂) * (M₁ + M₂)) (fun w => sdf_abs_mul_le (hGb w z) (hGb w z'))
  -- the pointwise `L¹` bound of the composition integrals
  have hlint : ∀ p : X × X, ∫⁻ w, ‖R w p.1 * R w p.2‖ₑ ∂μ ≤ ENNReal.ofReal (A p.1 p.2) := by
    intro p
    have hFint : Integrable (fun w => R w p.1 * R w p.2) μ :=
      sdf_integrable_of_bdd (sdf_mul_measurable hRm hRm p.1 p.2) (C := (M₁ + M₂) * (M₁ + M₂))
        (fun w => sdf_abs_mul_le (hRb w p.1) (hRb w p.2))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hFint]
    apply ENNReal.ofReal_le_ofReal
    rw [← hG p.1 p.2]
    apply integral_mono hFint.norm (hGGint p.1 p.2)
    intro w
    show ‖R w p.1 * R w p.2‖ ≤ (g₁ w p.1 + g₂ w p.1) * (g₁ w p.2 + g₂ w p.2)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hRg w p.1) (hRg w p.2) (abs_nonneg _) (add_nonneg (hg₁n w p.1) (hg₂n w p.1))
  -- Schur data of `R`
  have hrowR : ∀ᵐ z ∂μ, ∫⁻ z', ‖R z z'‖ₑ ∂μ ≤ ((Real.toNNReal (b₁ + b₂) : NNReal) : ℝ≥0∞) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have hI : Integrable (fun z' => R z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_fst hRm z) (C := M₁ + M₂) (fun z' => hRb z z')
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hI]
    show ENNReal.ofReal _ ≤ ENNReal.ofReal (b₁ + b₂)
    apply ENNReal.ofReal_le_ofReal
    have hg1I : Integrable (fun z' => g₁ z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_fst hg₁m z) (C := M₁) (fun z' => hg₁b z z')
    have hg2I : Integrable (fun z' => g₂ z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_fst hg₂m z) (C := M₂) (fun z' => hg₂b z z')
    calc ∫ z', ‖R z z'‖ ∂μ ≤ ∫ z', (g₁ z z' + g₂ z z') ∂μ :=
          integral_mono hI.norm (hg1I.add hg2I) (fun z' => by
            rw [Real.norm_eq_abs]; exact hRg z z')
      _ = ∫ z', g₁ z z' ∂μ + ∫ z', g₂ z z' ∂μ := integral_add hg1I hg2I
      _ ≤ b₁ + b₂ := add_le_add (hrow₁ z) (hrow₂ z)
  have hcolR : ∀ᵐ z' ∂μ, ∫⁻ z, ‖R z z'‖ₑ ∂μ ≤ ((Real.toNNReal (c₁ + c₂) : NNReal) : ℝ≥0∞) := by
    refine Filter.Eventually.of_forall fun z' => ?_
    have hI : Integrable (fun z => R z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_snd hRm z') (C := M₁ + M₂) (fun z => hRb z z')
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hI]
    show ENNReal.ofReal _ ≤ ENNReal.ofReal (c₁ + c₂)
    apply ENNReal.ofReal_le_ofReal
    have hg1I : Integrable (fun z => g₁ z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_snd hg₁m z') (C := M₁) (fun z => hg₁b z z')
    have hg2I : Integrable (fun z => g₂ z z') μ :=
      sdf_integrable_of_bdd (sdf_meas_fix_snd hg₂m z') (C := M₂) (fun z => hg₂b z z')
    calc ∫ z, ‖R z z'‖ ∂μ ≤ ∫ z, (g₁ z z' + g₂ z z') ∂μ :=
          integral_mono hI.norm (hg1I.add hg2I) (fun z => by
            rw [Real.norm_eq_abs]; exact hRg z z')
      _ = ∫ z, g₁ z z' ∂μ + ∫ z, g₂ z z' ∂μ := integral_add hg1I hg2I
      _ ≤ c₁ + c₂ := add_le_add (hcol₁ z') (hcol₂ z')
  obtain ⟨T, hT⟩ := RieszChaos.Proofs.pr_schur_exists_operator (μ := μ) (K := R) hRm
    (Cr := Real.toNNReal (b₁ + b₂)) (Cc := Real.toNNReal (c₁ + c₂)) hrowR hcolR
  have hrep : RepresentsIntegralOperator R T := fun f => hT f
  have hKS : Schatten4SchurData μ R :=
    ⟨hRm, ⟨Real.toNNReal (b₁ + b₂), hrowR⟩, ⟨Real.toNNReal (c₁ + c₂), hcolR⟩⟩
  have hHS : IsHilbertSchmidtKernel μ A :=
    MemLp.of_bound (p := 2) hAm.aestronglyMeasurable K0
      (Filter.Eventually.of_forall fun p => by
        show ‖A p.1 p.2‖ ≤ K0
        rw [Real.norm_eq_abs, abs_of_nonneg (hA0 p.1 p.2)]; exact hAle p.1 p.2)
  have hAB : Schatten4CompBound μ R A :=
    ⟨hHS, Filter.Eventually.of_forall fun p => hA0 p.1 p.2, Filter.Eventually.of_forall hlint⟩
  obtain ⟨hT4, hnorm⟩ := isSchatten4_of_compBound hKS hAB hrep
  refine ⟨T, hrep, hT4, ?_⟩
  -- the final estimate
  have hQnn : 0 ≤ kernelHSNormSq μ A := integral_nonneg fun p => sq_nonneg _
  have hQle : kernelHSNormSq μ A ≤ 4 * ((α₁ + α₁) / 2 * (b₁ * b₁) + (α₁ + α₂) / 2 * (b₁ * b₂)
      + (α₂ + α₁) / 2 * (b₂ * b₁) + (α₂ + α₂) / 2 * (b₂ * b₂)) := by
    unfold kernelHSNormSq
    have hpt : ∀ p : X × X, (A p.1 p.2) ^ 2 ≤ 4 * ((α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2
        + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2 + (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2
        + (α₂ + α₂) / 2 * sdfCross μ g₂ g₂ p.1 p.2) := fun p => by
      rw [hAval]
      exact sdf_sq_four _ _ _ _ _ _ _ _ (n11 p.1 p.2) (l11 p.1 p.2) (n12 p.1 p.2) (l12 p.1 p.2)
        (n21 p.1 p.2) (l21 p.1 p.2) (n22 p.1 p.2) (l22 p.1 p.2)
    have J11 : Integrable (fun p : X × X => sdfCross μ g₁ g₁ p.1 p.2) (μ.prod μ) :=
      sdf_integrable_prod_of_bdd m11 (C := (α₁ + α₁) / 2)
        (fun z z' => by rw [abs_of_nonneg (n11 z z')]; exact l11 z z')
    have J12 : Integrable (fun p : X × X => sdfCross μ g₁ g₂ p.1 p.2) (μ.prod μ) :=
      sdf_integrable_prod_of_bdd m12 (C := (α₁ + α₂) / 2)
        (fun z z' => by rw [abs_of_nonneg (n12 z z')]; exact l12 z z')
    have J21 : Integrable (fun p : X × X => sdfCross μ g₂ g₁ p.1 p.2) (μ.prod μ) :=
      sdf_integrable_prod_of_bdd m21 (C := (α₂ + α₁) / 2)
        (fun z z' => by rw [abs_of_nonneg (n21 z z')]; exact l21 z z')
    have J22 : Integrable (fun p : X × X => sdfCross μ g₂ g₂ p.1 p.2) (μ.prod μ) :=
      sdf_integrable_prod_of_bdd m22 (C := (α₂ + α₂) / 2)
        (fun z z' => by rw [abs_of_nonneg (n22 z z')]; exact l22 z z')
    have JA : Integrable (fun p : X × X => (A p.1 p.2) ^ 2) (μ.prod μ) :=
      sdf_integrable_prod_of_bdd (μ := μ) (F := fun z z' => A z z' ^ 2) (hAm.pow_const 2) (C := K0 ^ 2)
        (fun z z' => by
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hA0 z z', hAle z z'])
    have K11 : Integrable (fun p : X × X => (α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2)
        (μ.prod μ) := J11.const_mul _
    have K12 : Integrable (fun p : X × X => (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2)
        (μ.prod μ) := J12.const_mul _
    have K21 : Integrable (fun p : X × X => (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2)
        (μ.prod μ) := J21.const_mul _
    have K22 : Integrable (fun p : X × X => (α₂ + α₂) / 2 * sdfCross μ g₂ g₂ p.1 p.2)
        (μ.prod μ) := J22.const_mul _
    have K1 : Integrable (fun p : X × X => (α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2
        + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2) (μ.prod μ) := K11.add K12
    have K2 : Integrable (fun p : X × X => (α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2
        + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2 + (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2)
        (μ.prod μ) := K1.add K21
    have K3 : Integrable (fun p : X × X => 4 * ((α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2
        + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2 + (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2
        + (α₂ + α₂) / 2 * sdfCross μ g₂ g₂ p.1 p.2)) (μ.prod μ) :=
      (K2.add K22).const_mul 4
    have hR4 : ∫ p : X × X, 4 * ((α₁ + α₁) / 2 * sdfCross μ g₁ g₁ p.1 p.2
        + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2 + (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2
        + (α₂ + α₂) / 2 * sdfCross μ g₂ g₂ p.1 p.2) ∂(μ.prod μ)
        = 4 * ((α₁ + α₁) / 2 * ∫ p : X × X, sdfCross μ g₁ g₁ p.1 p.2 ∂(μ.prod μ)
          + (α₁ + α₂) / 2 * ∫ p : X × X, sdfCross μ g₁ g₂ p.1 p.2 ∂(μ.prod μ)
          + (α₂ + α₁) / 2 * ∫ p : X × X, sdfCross μ g₂ g₁ p.1 p.2 ∂(μ.prod μ)
          + (α₂ + α₂) / 2 * ∫ p : X × X, sdfCross μ g₂ g₂ p.1 p.2 ∂(μ.prod μ)) := by
      rw [integral_const_mul, integral_add K2 K22, integral_add K1 K21, integral_add K11 K12,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hmono : ∫ p : X × X, (A p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ ∫ p : X × X, 4 * ((α₁ + α₁) / 2
        * sdfCross μ g₁ g₁ p.1 p.2 + (α₁ + α₂) / 2 * sdfCross μ g₁ g₂ p.1 p.2
        + (α₂ + α₁) / 2 * sdfCross μ g₂ g₁ p.1 p.2 + (α₂ + α₂) / 2 * sdfCross μ g₂ g₂ p.1 p.2)
        ∂(μ.prod μ) :=
      integral_mono JA K3 (fun p => hpt p)
    have e11 := mul_le_mul_of_nonneg_left I11 c11
    have e12 := mul_le_mul_of_nonneg_left I12 c12
    have e21 := mul_le_mul_of_nonneg_left I21 c21
    have e22 := mul_le_mul_of_nonneg_left I22 c22
    rw [hR4] at hmono
    linarith
  have hs := hnorm hT4
  have hsn : 0 ≤ schatten4Norm T hT4 := schatten4Norm_nonneg T hT4
  have hsq : (schatten4Norm T hT4 ^ 2) ^ 2 ≤ (Real.sqrt (kernelHSNormSq μ A)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    unfold kernelHSNorm at hs
    exact hs
  rw [Real.sq_sqrt hQnn] at hsq
  calc schatten4Norm T hT4 ^ 4 = (schatten4Norm T hT4 ^ 2) ^ 2 := by ring
    _ ≤ _ := hsq.trans hQle

end RieszChaos.ProofsB
