module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Ctr

/-!
# zsp_11: the recentred truncation `Q~`

For a cutoff `φ`, a kernel `Q` and a probability `μ`:
`I(z) = ∫ φ(u) Q(z,u) dμ(u)`, `c(z) = φ(z) I(z)`, `c₀ = ∫ c dμ`, and
`Q~(z,z') = φ(z) φ(z') Q(z,z') - c(z) - c(z') + c₀`.
`Q~` is symmetric, jointly `C¹`, and centred: `∫ Q~(z,z') dμ(z') = 0`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace RieszChaos.ProofsB

variable {μ : Measure RieszChaos.Phase}

/-- `I(z) = ∫ φ(u) Q(z,u) dμ(u)`. -/
noncomputable def zsp11_I (μ : Measure RieszChaos.Phase) (φ : RieszChaos.Phase → ℝ)
    (Q : RieszChaos.Phase → RieszChaos.Phase → ℝ) (z : RieszChaos.Phase) : ℝ :=
  ∫ u, φ u * Q z u ∂μ

/-- `c(z) = φ(z) I(z)`. -/
noncomputable def zsp11_c (μ : Measure RieszChaos.Phase) (φ : RieszChaos.Phase → ℝ)
    (Q : RieszChaos.Phase → RieszChaos.Phase → ℝ) (z : RieszChaos.Phase) : ℝ :=
  φ z * zsp11_I μ φ Q z

/-- `c₀ = ∫ c dμ`. -/
noncomputable def zsp11_c0 (μ : Measure RieszChaos.Phase) (φ : RieszChaos.Phase → ℝ)
    (Q : RieszChaos.Phase → RieszChaos.Phase → ℝ) : ℝ :=
  ∫ z, zsp11_c μ φ Q z ∂μ

/-- The recentred truncation `Q~(z,z') = φ(z)φ(z')Q(z,z') - c(z) - c(z') + c₀`. -/
noncomputable def zsp11_Qt (μ : Measure RieszChaos.Phase) (φ : RieszChaos.Phase → ℝ)
    (Q : RieszChaos.Phase → RieszChaos.Phase → ℝ) (z z' : RieszChaos.Phase) : ℝ :=
  φ z * φ z' * Q z z' - zsp11_c μ φ Q z - zsp11_c μ φ Q z' + zsp11_c0 μ φ Q

theorem zsp11_Qt_symm {φ : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} (hQs : ∀ z z', Q z z' = Q z' z)
    (z z' : RieszChaos.Phase) : zsp11_Qt μ φ Q z z' = zsp11_Qt μ φ Q z' z := by
  unfold zsp11_Qt
  rw [hQs z z']
  ring

theorem zsp11_Qt_contDiff {φ : RieszChaos.Phase → ℝ} (hφ : ContDiff ℝ 1 φ)
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hI : ContDiff ℝ 1 (zsp11_I μ φ Q)) :
    ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => zsp11_Qt μ φ Q p.1 p.2) := by
  have hc : ContDiff ℝ 1 (zsp11_c μ φ Q) := hφ.mul hI
  have h1 : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase =>
      φ p.1 * φ p.2 * Q p.1 p.2) :=
    ((hφ.comp contDiff_fst).mul (hφ.comp contDiff_snd)).mul hQ
  have h2 : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => zsp11_c μ φ Q p.1) :=
    hc.comp contDiff_fst
  have h3 : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => zsp11_c μ φ Q p.2) :=
    hc.comp contDiff_snd
  exact ((h1.sub h2).sub h3).add contDiff_const

theorem zsp11_Qt_centred [IsProbabilityMeasure μ] {φ : RieszChaos.Phase → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ}
    (hQc : ∀ z, Continuous (fun u => Q z u))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hci : Integrable (zsp11_c μ φ Q) μ) (z : RieszChaos.Phase) :
    ∫ z', zsp11_Qt μ φ Q z z' ∂μ = 0 := by
  have hA : ∀ z' : RieszChaos.Phase, φ z * φ z' * Q z z' = φ z * (φ z' * Q z z') :=
    fun z' => mul_assoc _ _ _
  have hAi : Integrable (fun z' => φ z * (φ z' * Q z z')) μ :=
    (zsp11_integrable_mul_cont hφc hφ0 hφ1 (hQi z) (hQc z)).const_mul (φ z)
  have hAi' : Integrable (fun z' => φ z * φ z' * Q z z') μ :=
    hAi.congr (Eventually.of_forall fun z' => (hA z').symm)
  have hcz : Integrable (fun _ : RieszChaos.Phase => zsp11_c μ φ Q z) μ := integrable_const _
  have hI0 : ∫ z', φ z * (φ z' * Q z z') ∂μ = φ z * zsp11_I μ φ Q z := by
    rw [integral_const_mul]
    rfl
  have hi1 : Integrable (fun z' => φ z * φ z' * Q z z' - zsp11_c μ φ Q z) μ := hAi'.sub hcz
  have hi2 : Integrable (fun z' => φ z * φ z' * Q z z' - zsp11_c μ φ Q z - zsp11_c μ φ Q z') μ :=
    hi1.sub hci
  have hint : ∫ z', φ z * φ z' * Q z z' ∂μ = φ z * zsp11_I μ φ Q z := by
    rw [integral_congr_ae (Eventually.of_forall hA), hI0]
  unfold zsp11_Qt
  rw [integral_add hi2 (integrable_const _), integral_sub hi1 hci, integral_sub hAi' hcz,
    integral_const, integral_const, hint]
  simp only [zsp11_c0, zsp11_c, probReal_univ, one_smul, smul_eq_mul]
  ring

end RieszChaos.ProofsB
