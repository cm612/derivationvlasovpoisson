module

public import RieszChaos.ProofsB.GaussianQuadraticReplace

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB.Mixture

open RieszChaos PathLossMixture

noncomputable section

variable {l n : ℕ} {B : Matrix (Fin l) (Fin l) ℝ}

theorem quadratic_majorant_upper_integral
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
    (∫ x : Fin (n + 1) → Euc l,
        gaussCutoff (quadU B B.trace (gaussPLMatrixEnergy B) (sumNorm_v3 n s x))
        ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) ≤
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
  -- compare integrals and append the Gaussian proxy tail
  have hG_eq : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) =
      ∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))) := by
    rw [integral_map (measurable_sumNorm s).aemeasurable
      hf_cont.measurable.aestronglyMeasurable]
  let eventG : Set (Euc l) := {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y}
  have hmeasG : MeasurableSet eventG :=
    measurableSet_le measurable_const (ProofsB.measurable_euclidQuad B)
  have hG_le : (∫ y : Euc l, f y ∂(Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG)))) ≤
      (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real eventG := by
    refine integral_le_measureReal_of_le_indicator hmeasG
      hf_cont.measurable.aestronglyMeasurable ?_ ?_ ?_
    · intro y; exact hf_bdd y
    · intro y; exact hf_nonneg y
    · intro y hy
      have hlt : ProofsB.euclidQuad B y < S / 4 := lt_of_not_ge hy
      exact hf_zero y (le_of_lt hlt)
  have htail' : (Measure.map (sumNorm_v3 n s)
        (Measure.pi (fun _ : Fin (n + 1) => μG))).real eventG ≤
      Real.exp (-(cTail * S)) := by
    rw [hSdef] at hTail ⊢
    exact hTail
  have hGchain : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤ Real.exp (-(cTail * S)) := by
    rw [hG_eq]
    exact hG_le.trans htail'
  have hAB : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) ≤
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) +
        quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
    have hsub : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
        (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤
        |(∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
        (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))| := le_abs_self _
    linarith [hrep, hsub]
  have hABdiff : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
      (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) ≤
      quadraticReplaceError n B S M2 M4 M6 s K2 K3 :=
    le_trans (le_abs_self _) hrep
  have hmain : (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
        ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) ≤
      quadraticReplaceError n B S M2 M4 M6 s K2 K3 + Real.exp (-(cTail * S)) := by
    calc (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
          ∂(Measure.pi (fun _ : Fin (n + 1) => μZ)))
        = (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
            ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) +
          ((∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
            ∂(Measure.pi (fun _ : Fin (n + 1) => μZ))) -
          (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
            ∂(Measure.pi (fun _ : Fin (n + 1) => μG)))) := by ring
      _ ≤ (∫ x : Fin (n + 1) → Euc l, f (sumNorm_v3 n s x)
            ∂(Measure.pi (fun _ : Fin (n + 1) => μG))) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 :=
          by linarith [hABdiff]
      _ ≤ Real.exp (-(cTail * S)) +
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 := by
          linarith [hGchain]
      _ = quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTail * S)) := by ring
  simpa [f, hSdef] using hmain

end

end RieszChaos.ProofsB.Mixture
