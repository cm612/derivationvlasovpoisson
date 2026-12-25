module

public import RieszChaos.ProofsB.GaussianReplacement

/-!
# Replacement estimate for the two sides of the Gaussian quadratic loss bound

Given the smooth majorant `gaussCutoff` and the cubic product-replacement
estimate, this module proves the abstract upper and lower tail comparisons.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section MeasureBounds

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]

lemma measureReal_le_integral_of_eq_one {f : α → ℝ} {s : Set α}
    (hs : MeasurableSet s) (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∀ x, |f x| ≤ 1) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_one : ∀ x ∈ s, f x = 1) :
    μ.real s ≤ ∫ x, f x ∂μ := by
  rw [← integral_indicator_one hs]
  have hind : Integrable (s.indicator (fun _ : α => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hf_int : Integrable f μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hf_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd x
  refine integral_mono hind hf_int ?_
  intro x
  by_cases hx : x ∈ s
  · simp [Set.indicator, hx, hf_one x hx]
  · simp [Set.indicator, hx, hf_nonneg x]

lemma integral_le_measureReal_of_le_indicator {f : α → ℝ} {s : Set α}
    (hs : MeasurableSet s) (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∀ x, |f x| ≤ 1) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ s → f x = 0) :
    ∫ x, f x ∂μ ≤ μ.real s := by
  rw [← integral_indicator_one hs]
  have hf_int : Integrable f μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hf_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd x
  refine integral_mono hf_int ((integrable_const (1 : ℝ)).indicator hs) ?_
  intro x
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    have h1 := hf_bdd x
    exact le_trans (le_abs_self (f x)) h1
  · simp [Set.indicator, hx, hf_supp x hx]

end MeasureBounds

section ReplacementSetup

variable {l : ℕ}

lemma isHermitian_neg (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    (-B).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  have h := hB.apply a b
  simpa using congrArg Neg.neg h

lemma quadU_trace_eq (B : Matrix (Fin l) (Fin l) ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (x : Euc l) :
    quadU B B.trace δ x = ProofsB.euclidQuad B x / δ := by
  unfold quadU
  rfl

lemma matQuad_eq_euclidQuad_add_trace (B : Matrix (Fin l) (Fin l) ℝ) (x : Euc l) :
    matQuad B x = ProofsB.euclidQuad B x + B.trace := by
  unfold matQuad ProofsB.euclidQuad
  have h : (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B) x =
      (Matrix.toEuclideanLin B) x := by
    exact congrArg (fun L : Euc l →ₗ[ℝ] Euc l => L x)
      (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (n := Fin l) (𝕜 := ℝ) B)
  rw [h]
  ring

lemma quadU_neg_trace_eq (B : Matrix (Fin l) (Fin l) ℝ) (S : ℝ)
    (hS : S ≠ 0) (x : Euc l) :
    quadU (-B) (-(B.trace + S)) S x = 1 - ProofsB.euclidQuad B x / S := by
  unfold quadU
  rw [matQuad_neg, matQuad_eq_euclidQuad_add_trace]
  field_simp [hS]
  ring

/-- The explicit error produced by the cubic product-replacement estimate. -/
def quadraticReplaceError (n : ℕ) (B : Matrix (Fin l) (Fin l) ℝ)
    (S M2 M4 M6 s K2 K3 : ℝ) : ℝ :=
  let CB : ℝ := ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
  let C1 : ℝ := 8 * K3 * CB ^ 3 / S ^ 3
  let C2 : ℝ := 12 * K2 * CB ^ 2 / S ^ 2
  ((n : ℝ) + 1) *
    (2 * (C1 * (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
            (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
      C2 * (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
        ((M4 ^ (3 / 4 : ℝ)) * s ^ 3) + M4 * s ^ 4)))

end ReplacementSetup

section ReplacementBounds

variable {l n : ℕ} {B : Matrix (Fin l) (Fin l) ℝ}

/-- Abstract upper-tail replacement bound.  The measure `μG` is a Gaussian
proxy whose normalized sum has the tail bound `hTail`. -/
theorem quadratic_loss_upper_replace
    (hB : B.IsHermitian)
    (hS1 : 1 ≤ gaussPLMatrixEnergy B)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (hmeanZ : (∫ z : Euc l, z ∂μZ) = 0)
    (hmeanG : (∫ z : Euc l, z ∂μG) = 0)
    (hCov : ∀ a b : Fin l,
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μZ =
        ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μG)
    (hint2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (hint4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (hint6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (hint2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hint4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (hint6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹)
    {K2 K3 : ℝ} (hK2nn : 0 ≤ K2) (hK3nn : 0 ≤ K3)
    (hK2 : ∀ x : ℝ, |iteratedDeriv 2 gaussCutoff x| ≤ K2)
    (hK3 : ∀ x : ℝ, |iteratedDeriv 3 gaussCutoff x| ≤ K3)
    {cTail : ℝ} (hcTail : 0 < cTail)
    (hTail : (Measure.map (sumNorm_v3 n s)
          (Measure.pi (fun _ : Fin (n + 1) => μG))).real
        {y : Euc l | gaussPLMatrixEnergy B / 4 ≤ ProofsB.euclidQuad B y} ≤
        Real.exp (-(cTail * gaussPLMatrixEnergy B))) :
    (Measure.pi (fun _ : Fin (n + 1) => μZ)).real
        {x : Fin (n + 1) → Euc l |
          gaussPLMatrixEnergy B / 3 <
            ProofsB.euclidQuad B (sumNorm_v3 n s x)} ≤
      quadraticReplaceError n B (gaussPLMatrixEnergy B) M2 M4 M6 s K2 K3 +
        Real.exp (-(cTail * gaussPLMatrixEnergy B)) := by
  classical
  set S : ℝ := gaussPLMatrixEnergy B with hSdef
  have hS1' : 1 ≤ S := by rw [hSdef]; exact hS1
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1'
  have hSne : S ≠ 0 := hSpos.ne'
  let CB : ℝ := ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
  have hCBnn : 0 ≤ CB := norm_nonneg _
  have hBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖ :=
    fun x => (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B).le_opNorm x
  let C1 : ℝ := 8 * K3 * CB ^ 3 / S ^ 3
  let C2 : ℝ := 12 * K2 * CB ^ 2 / S ^ 2
  have hC1nn : 0 ≤ C1 := by positivity
  have hC2nn : 0 ≤ C2 := by positivity
  let f : Euc l → ℝ := fun x => gaussCutoff (quadU B B.trace S x)
  let ell : Euc l → Euc l → ℝ :=
    fun A z => quadEll B gaussCutoff B.trace S A z
  let q : Euc l → Euc l → ℝ :=
    fun A z => quadQ B gaussCutoff B.trace S A z
  have hf_cont : Continuous f := majorant_continuous B B.trace S
  have hf_bdd : ∀ x, |f x| ≤ 1 := majorant_abs_le_one B B.trace S
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => gaussCutoff_nonneg _
  have hf_one : ∀ x : Euc l, S / 3 < ProofsB.euclidQuad B x → f x = 1 := by
    intro x hx
    apply gaussCutoff_eq_one
    rw [quadU_trace_eq B hSne x]
    have h1 : (S / 3) / S < ProofsB.euclidQuad B x / S :=
      div_lt_div_of_pos_right hx hSpos
    have h2 : (S / 3) / S = 1 / 3 := by field_simp [hSne]
    linarith
  have hf_zero : ∀ x : Euc l, ProofsB.euclidQuad B x ≤ S / 4 → f x = 0 := by
    intro x hx
    apply gaussCutoff_eq_zero
    rw [quadU_trace_eq B hSne x]
    have h1 : ProofsB.euclidQuad B x / S ≤ (S / 4) / S :=
      div_le_div_of_nonneg_right hx hSpos.le
    have h2 : (S / 4) / S = 1 / 4 := by field_simp [hSne]
    linarith
  have hTaylor : ∀ A z : Euc l,
      |f (A + s • z) - f A - s * ell A z - s ^ 2 * q A z| ≤
        C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 := by
    intro A z
    exact majorant_taylor_bound hB hSpos hCBnn hBop hK2 hK3 A z
  have h2Z' : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ :=
    integrable_norm_pow_le 2 4 (by norm_num) hint4Z
  have h2G' : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG :=
    integrable_norm_pow_le 2 4 (by norm_num) hint4G
  have hℓ : ∀ A : Euc l,
      (∫ z, ell A z ∂μZ) = ∫ z, ell A z ∂μG := by
    intro A
    rw [integral_quadEll_eq_zero B gaussCutoff B.trace S A h2Z' hmeanZ,
      integral_quadEll_eq_zero B gaussCutoff B.trace S A h2G' hmeanG]
  have hq : ∀ A : Euc l,
      (∫ z, q A z ∂μZ) = ∫ z, q A z ∂μG := by
    intro A
    exact integral_quadQ_eq_of_coord_second B gaussCutoff B.trace S A hCov h2Z' h2G'
  have hℓZ : ∀ A, Integrable (fun z => ell A z) μZ :=
    fun A => integrable_quadEll B gaussCutoff B.trace S A h2Z'
  have hℓG : ∀ A, Integrable (fun z => ell A z) μG :=
    fun A => integrable_quadEll B gaussCutoff B.trace S A h2G'
  have hqZ : ∀ A, Integrable (fun z => q A z) μZ :=
    fun A => integrable_quadQ B gaussCutoff B.trace S A h2Z'
  have hqG : ∀ A, Integrable (fun z => q A z) μG :=
    fun A => integrable_quadQ B gaussCutoff B.trace S A h2G'
  have hrep := product_replacement_v3 (l := l) (n := n) (s := s) hs0.le hs2
    (μZ := μZ) (μG := μG) (hcenterZ := hmeanZ) (hcenterG := hmeanG)
    (hint2Z := h2Z') (hint4Z := hint4Z) (hint6Z := hint6Z)
    (hint2G := h2G') (hint4G := hint4G) (hint6G := hint6G)
    (hM2nn := hM2nn) (hM4nn := hM4nn) (hM6nn := hM6nn)
    (hM2Z := hM2Z) (hM4Z := hM4Z) (hM6Z := hM6Z)
    (hM2G := hM2G) (hM4G := hM4G) (hM6G := hM6G)
    (hf := hf_cont) (hfb := hf_bdd) (hℓ := hℓ) (hq := hq)
    (hintℓZ := hℓZ) (hintℓG := hℓG) (hintqZ := hqZ) (hintqG := hqG)
    (hC1 := hC1nn) (hC2 := hC2nn) (hTaylor := hTaylor)
  -- the right-hand side is `quadraticReplaceError`
  have herr : ((n : ℝ) + 1) *
      (2 * (C1 * (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
              (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
        C2 * (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
          ((M4 ^ (3 / 4 : ℝ)) * s ^ 3) + M4 * s ^ 4))) =
      quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
    simp only [quadraticReplaceError, C1, C2, CB]
  rw [herr] at hrep
  -- event bounds
  let eventZ : Set (Fin (n + 1) → Euc l) :=
    {x | S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)}
  let eventG : Set (Euc l) := {y | S / 4 ≤ ProofsB.euclidQuad B y}
  have hmeasZ : MeasurableSet eventZ := by
    have hm : Measurable (fun x : Fin (n + 1) → Euc l =>
        ProofsB.euclidQuad B (sumNorm_v3 n s x)) :=
      (ProofsB.measurable_euclidQuad B).comp (measurable_sumNorm s)
    exact measurableSet_lt measurable_const hm
  have hmeasG : MeasurableSet eventG :=
    measurableSet_le measurable_const (ProofsB.measurable_euclidQuad B)
  have hZ_int : (Measure.pi (fun _ : Fin (n + 1) => μZ)).real eventZ ≤
      ∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    refine measureReal_le_integral_of_eq_one hmeasZ ?_ ?_ ?_ ?_
    · exact (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable
    · intro x; exact hf_bdd _
    · intro x; exact hf_nonneg _
    · intro x hx
      exact hf_one (sumNorm_v3 n s x) hx
  have hint_piZ : Integrable (fun x : Fin (n + 1) → Euc l => f (sumNorm_v3 n s x))
      (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    refine Integrable.of_bound
      (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd _
  have hint_piG : Integrable (fun x : Fin (n + 1) → Euc l => f (sumNorm_v3 n s x))
      (Measure.pi (fun _ : Fin (n + 1) => μG)) := by
    refine Integrable.of_bound
      (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd _
  have hG_eq : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) =
      ∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))) := by
    rw [integral_map (measurable_sumNorm s).aemeasurable
      hf_cont.measurable.aestronglyMeasurable]
  have hG_le : (∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG)))) ≤
      (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real
          {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} := by
    refine integral_le_measureReal_of_le_indicator hmeasG
      hf_cont.measurable.aestronglyMeasurable ?_ ?_ ?_
    · intro y; exact hf_bdd y
    · intro y; exact hf_nonneg y
    · intro y hy
      have hlt : ProofsB.euclidQuad B y < S / 4 := lt_of_not_ge hy
      exact hf_zero y (le_of_lt hlt)
  have htail' : (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real
          {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} ≤
      Real.exp (-(cTail * S)) := by
    have hset : {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} =
        {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} := rfl
    rw [hSdef] at hTail ⊢
    exact hTail
  -- combine
  calc (Measure.pi (fun _ : Fin (n + 1) => μZ)).real eventZ
      ≤ ∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)) :=
        hZ_int
    _ ≤ (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
        have hsub : (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
            (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤
            |(∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
              (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| :=
          le_abs_self _
        linarith [hrep, hsub]
    _ ≤ Real.exp (-(cTail * S)) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
        have hGchain : (∫ x, f (sumNorm_v3 n s x)
              ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤ Real.exp (-(cTail * S)) := by
          rw [hG_eq]
          exact hG_le.trans htail'
        linarith
    _ = quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTail * S)) := by ring
    _ = _ := by rw [hSdef]

/-- Abstract lower-tail replacement bound. -/
theorem quadratic_loss_lower_replace
    (hB : B.IsHermitian)
    (hS1 : 1 ≤ gaussPLMatrixEnergy B)
    {μZ μG : Measure (Euc l)} [IsProbabilityMeasure μZ] [IsProbabilityMeasure μG]
    (hmeanZ : (∫ z : Euc l, z ∂μZ) = 0)
    (hmeanG : (∫ z : Euc l, z ∂μG) = 0)
    (hCov : ∀ a b : Fin l,
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μZ =
        ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μG)
    (hint2Z : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ)
    (hint4Z : Integrable (fun z : Euc l => ‖z‖ ^ 4) μZ)
    (hint6Z : Integrable (fun z : Euc l => ‖z‖ ^ 6) μZ)
    (hint2G : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG)
    (hint4G : Integrable (fun z : Euc l => ‖z‖ ^ 4) μG)
    (hint6G : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG)
    {M2 M4 M6 : ℝ} (hM2nn : 0 ≤ M2) (hM4nn : 0 ≤ M4) (hM6nn : 0 ≤ M6)
    (hM2Z : (∫ z : Euc l, ‖z‖ ^ 2 ∂μZ) ≤ M2)
    (hM4Z : (∫ z : Euc l, ‖z‖ ^ 4 ∂μZ) ≤ M4)
    (hM6Z : (∫ z : Euc l, ‖z‖ ^ 6 ∂μZ) ≤ M6)
    (hM2G : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2)
    (hM4G : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4)
    (hM6G : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹)
    {K2 K3 : ℝ} (hK2nn : 0 ≤ K2) (hK3nn : 0 ≤ K3)
    (hK2 : ∀ x : ℝ, |iteratedDeriv 2 gaussCutoff x| ≤ K2)
    (hK3 : ∀ x : ℝ, |iteratedDeriv 3 gaussCutoff x| ≤ K3)
    {cTail : ℝ} (hcTail : 0 < cTail)
    (hTail : (Measure.map (sumNorm_v3 n s)
          (Measure.pi (fun _ : Fin (n + 1) => μG))).real
        {y : Euc l | ProofsB.euclidQuad B y -
            gaussPLMatrixEnergy B ≤ -(gaussPLMatrixEnergy B / 4)} ≤
        Real.exp (-(cTail * gaussPLMatrixEnergy B))) :
    (Measure.pi (fun _ : Fin (n + 1) => μZ)).real
        {x : Fin (n + 1) → Euc l |
          ProofsB.euclidQuad B (sumNorm_v3 n s x) <
            (2 * gaussPLMatrixEnergy B) / 3} ≤
      quadraticReplaceError n B (gaussPLMatrixEnergy B) M2 M4 M6 s K2 K3 +
        Real.exp (-(cTail * gaussPLMatrixEnergy B)) := by
  classical
  set S : ℝ := gaussPLMatrixEnergy B with hSdef
  have hS1' : 1 ≤ S := by rw [hSdef]; exact hS1
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS1'
  have hSne : S ≠ 0 := hSpos.ne'
  let CB : ℝ := ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
  have hCBnn : 0 ≤ CB := norm_nonneg _
  have hBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖ :=
    fun x => (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B).le_opNorm x
  have hBneg : (-B).IsHermitian := isHermitian_neg B hB
  have hBneq : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (-B) =
      -Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B := by
    ext x
    simp
  have hBopNeg : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (-B) x‖ ≤ CB * ‖x‖ := by
    intro x
    rw [hBneq]
    change ‖-(Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x)‖ ≤ CB * ‖x‖
    rw [norm_neg]
    exact hBop x
  let C1 : ℝ := 8 * K3 * CB ^ 3 / S ^ 3
  let C2 : ℝ := 12 * K2 * CB ^ 2 / S ^ 2
  have hC1nn : 0 ≤ C1 := by positivity
  have hC2nn : 0 ≤ C2 := by positivity
  let f : Euc l → ℝ := fun x =>
    gaussCutoff (quadU (-B) (-(B.trace + S)) S x)
  let ell : Euc l → Euc l → ℝ :=
    fun A z => quadEll (-B) gaussCutoff (-(B.trace + S)) S A z
  let q : Euc l → Euc l → ℝ :=
    fun A z => quadQ (-B) gaussCutoff (-(B.trace + S)) S A z
  have hf_cont : Continuous f := majorant_continuous (-B) (-(B.trace + S)) S
  have hf_bdd : ∀ x, |f x| ≤ 1 := majorant_abs_le_one (-B) (-(B.trace + S)) S
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => gaussCutoff_nonneg _
  have hf_one : ∀ x : Euc l,
      ProofsB.euclidQuad B x < (2 * S) / 3 → f x = 1 := by
    intro x hx
    apply gaussCutoff_eq_one
    rw [quadU_neg_trace_eq B S hSne x]
    have h1 : ProofsB.euclidQuad B x / S < ((2 * S) / 3) / S :=
      div_lt_div_of_pos_right hx hSpos
    have h2 : ((2 * S) / 3) / S = 2 / 3 := by field_simp [hSne]
    linarith
  have hf_zero : ∀ x : Euc l,
      (3 * S) / 4 ≤ ProofsB.euclidQuad B x → f x = 0 := by
    intro x hx
    apply gaussCutoff_eq_zero
    rw [quadU_neg_trace_eq B S hSne x]
    have h1 : ((3 * S) / 4) / S ≤ ProofsB.euclidQuad B x / S :=
      div_le_div_of_nonneg_right hx hSpos.le
    have h2 : ((3 * S) / 4) / S = 3 / 4 := by field_simp [hSne]
    linarith
  have hTaylor : ∀ A z : Euc l,
      |f (A + s • z) - f A - s * ell A z - s ^ 2 * q A z| ≤
        C1 * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          C2 * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 := by
    intro A z
    exact majorant_taylor_bound hBneg hSpos hCBnn hBopNeg hK2 hK3 A z
  have h2Z' : Integrable (fun z : Euc l => ‖z‖ ^ 2) μZ :=
    integrable_norm_pow_le 2 4 (by norm_num) hint4Z
  have h2G' : Integrable (fun z : Euc l => ‖z‖ ^ 2) μG :=
    integrable_norm_pow_le 2 4 (by norm_num) hint4G
  have hℓ : ∀ A : Euc l,
      (∫ z, ell A z ∂μZ) = ∫ z, ell A z ∂μG := by
    intro A
    rw [integral_quadEll_eq_zero (-B) gaussCutoff (-(B.trace + S)) S A h2Z' hmeanZ,
      integral_quadEll_eq_zero (-B) gaussCutoff (-(B.trace + S)) S A h2G' hmeanG]
  have hq : ∀ A : Euc l,
      (∫ z, q A z ∂μZ) = ∫ z, q A z ∂μG := by
    intro A
    exact integral_quadQ_eq_of_coord_second (-B) gaussCutoff
      (-(B.trace + S)) S A hCov h2Z' h2G'
  have hℓZ : ∀ A, Integrable (fun z => ell A z) μZ :=
    fun A => integrable_quadEll (-B) gaussCutoff (-(B.trace + S)) S A h2Z'
  have hℓG : ∀ A, Integrable (fun z => ell A z) μG :=
    fun A => integrable_quadEll (-B) gaussCutoff (-(B.trace + S)) S A h2G'
  have hqZ : ∀ A, Integrable (fun z => q A z) μZ :=
    fun A => integrable_quadQ (-B) gaussCutoff (-(B.trace + S)) S A h2Z'
  have hqG : ∀ A, Integrable (fun z => q A z) μG :=
    fun A => integrable_quadQ (-B) gaussCutoff (-(B.trace + S)) S A h2G'
  have hrep := product_replacement_v3 (l := l) (n := n) (s := s) hs0.le hs2
    (μZ := μZ) (μG := μG) (hcenterZ := hmeanZ) (hcenterG := hmeanG)
    (hint2Z := h2Z') (hint4Z := hint4Z) (hint6Z := hint6Z)
    (hint2G := h2G') (hint4G := hint4G) (hint6G := hint6G)
    (hM2nn := hM2nn) (hM4nn := hM4nn) (hM6nn := hM6nn)
    (hM2Z := hM2Z) (hM4Z := hM4Z) (hM6Z := hM6Z)
    (hM2G := hM2G) (hM4G := hM4G) (hM6G := hM6G)
    (hf := hf_cont) (hfb := hf_bdd) (hℓ := hℓ) (hq := hq)
    (hintℓZ := hℓZ) (hintℓG := hℓG) (hintqZ := hqZ) (hintqG := hqG)
    (hC1 := hC1nn) (hC2 := hC2nn) (hTaylor := hTaylor)
  have herr : ((n : ℝ) + 1) *
      (2 * (C1 * (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
              (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
        C2 * (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
          ((M4 ^ (3 / 4 : ℝ)) * s ^ 3) + M4 * s ^ 4))) =
      quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
    simp only [quadraticReplaceError, C1, C2, CB]
  rw [herr] at hrep
  let eventZ : Set (Fin (n + 1) → Euc l) :=
    {x | ProofsB.euclidQuad B (sumNorm_v3 n s x) < (2 * S) / 3}
  let eventG : Set (Euc l) :=
    {y | ProofsB.euclidQuad B y - S ≤ -(S / 4)}
  have hmeasZ : MeasurableSet eventZ := by
    have hm : Measurable (fun x : Fin (n + 1) → Euc l =>
        ProofsB.euclidQuad B (sumNorm_v3 n s x)) :=
      (ProofsB.measurable_euclidQuad B).comp (measurable_sumNorm s)
    exact measurableSet_lt hm measurable_const
  have hmeasG : MeasurableSet eventG :=
    measurableSet_le ((ProofsB.measurable_euclidQuad B).sub measurable_const)
      measurable_const
  have hZ_int : (Measure.pi (fun _ : Fin (n + 1) => μZ)).real eventZ ≤
      ∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    refine measureReal_le_integral_of_eq_one hmeasZ ?_ ?_ ?_ ?_
    · exact (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable
    · intro x; exact hf_bdd _
    · intro x; exact hf_nonneg _
    · intro x hx
      exact hf_one (sumNorm_v3 n s x) hx
  have hint_piZ : Integrable (fun x : Fin (n + 1) → Euc l => f (sumNorm_v3 n s x))
      (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    refine Integrable.of_bound
      (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd _
  have hint_piG : Integrable (fun x : Fin (n + 1) → Euc l => f (sumNorm_v3 n s x))
      (Measure.pi (fun _ : Fin (n + 1) => μG)) := by
    refine Integrable.of_bound
      (hf_cont.measurable.comp (measurable_sumNorm s)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hf_bdd _
  have hG_eq : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) =
      ∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))) := by
    rw [integral_map (measurable_sumNorm s).aemeasurable
      hf_cont.measurable.aestronglyMeasurable]
  have hG_le : (∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG)))) ≤
      (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real
          {y : Euc l | ProofsB.euclidQuad B y < (3 * S) / 4} := by
    have hmeasG' : MeasurableSet {y : Euc l | ProofsB.euclidQuad B y < (3 * S) / 4} :=
      measurableSet_lt (ProofsB.measurable_euclidQuad B) measurable_const
    refine integral_le_measureReal_of_le_indicator hmeasG'
      hf_cont.measurable.aestronglyMeasurable ?_ ?_ ?_
    · intro y; exact hf_bdd y
    · intro y; exact hf_nonneg y
    · intro y hy
      have hle : (3 * S) / 4 ≤ ProofsB.euclidQuad B y := le_of_not_gt hy
      exact hf_zero y hle
  have hsub_event : {y : Euc l | ProofsB.euclidQuad B y < (3 * S) / 4} ⊆ eventG := by
    intro y hy
    change ProofsB.euclidQuad B y < (3 * S) / 4 at hy
    change ProofsB.euclidQuad B y - S ≤ -(S / 4)
    linarith
  have hG_le_tail : (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real
          {y : Euc l | ProofsB.euclidQuad B y < (3 * S) / 4} ≤
      Real.exp (-(cTail * S)) := by
    refine (measureReal_mono hsub_event (by simp)).trans ?_
    simpa [eventG] using hTail
  calc (Measure.pi (fun _ : Fin (n + 1) => μZ)).real eventZ
      ≤ ∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)) :=
        hZ_int
    _ ≤ (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
        have hsub : (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
            (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤
            |(∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
              (∫ x, f (sumNorm_v3 n s x) ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| :=
          le_abs_self _
        linarith [hrep, hsub]
    _ ≤ Real.exp (-(cTail * S)) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
        have hGchain : (∫ x, f (sumNorm_v3 n s x)
              ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤ Real.exp (-(cTail * S)) := by
          rw [hG_eq]
          exact hG_le.trans hG_le_tail
        linarith
    _ = quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTail * S)) := by ring
    _ = _ := by rw [hSdef]

end ReplacementBounds

end

end RieszChaos
