module

public import RieszChaos.ProofsB.SoftReverse.RvsFinM

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Representation of one kernel on a fixed finite partition. -/
lemma rvs_single {Y : Type} [Fintype Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : Ω → Y) (hc : ∀ y, MeasurableSet (c ⁻¹' {y})) (F : Ω × Ω → ℝ) (hFm : Measurable F)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R) (hFB : ∀ q, |F q| ≤ L)
    (hsym : ∀ p : Ω × Ω, F p.swap = F p) (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0)
    (hrow : ∀ z, ∫ w, F (z, w) ^ 2 ∂μ ≤ R ^ 2) :
    (rvsHL μ c F).IsSymmetric ∧ (∀ z, ‖rvsHL μ c F (rvsEV μ c z)‖ ≤ R) ∧
      (∀ z w, |inner ℝ (rvsEV μ c z) (rvsHL μ c F (rvsEV μ c w))| ≤ L) ∧
      (∀ z w, rvsPr μ c F z w = inner ℝ (rvsEV μ c z) (rvsHL μ c F (rvsEV μ c w))) := by
  have hF : Integrable F (μ.prod μ) := rvsInt_of_bdd hFm hFB
  have hF2 : Integrable (fun q => F q ^ 2) (μ.prod μ) := rvsInt_sq_of_bdd hFm hFB
  have hsymM : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x := fun x y => rvsM_symm μ c hc hsym x y
  refine ⟨rvsHL_symm μ c F hsymM, fun z => rvsHL_norm_le μ c hc F hsymM hF hF2 hcent hR0 hrow z,
    fun z w => ?_, fun z w => rvsPr_eq_EV μ c hc F hsymM hF hcent z w⟩
  rw [← rvsPr_eq_EV μ c hc F hsymM hF hcent z w, rvsPr_eq]
  exact rvsK_bound c hc hL0 hFB _ _

/-- The joint partition of finitely many partitions. -/
lemma rvs_joint_cells {s : ℕ} {Y : Fin s → Type} (c : ∀ r, Ω → Y r)
    (hc : ∀ r y, MeasurableSet (c r ⁻¹' {y})) (x : ∀ r, Y r) :
    MeasurableSet ((fun z r => c r z) ⁻¹' {x}) := by
  have : (fun z r => c r z) ⁻¹' {x} = ⋂ r, c r ⁻¹' {x r} := by
    ext z
    simp [funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun r => hc r (x r)

/-- **G2, finite-rank representation.** For finitely many bounded, symmetric, centred kernels
with row bound `R`, and every `ε > 0`, there are a dimension `m`, a bounded measurable
centred feature map `e` with `∫ ⟪e,a⟫⟪e,b⟫ = ⟪a,b⟫`, and symmetric `h r` such that the
approximation error is at most `ε`, `‖h r (e z)‖ ≤ R` and `|⟪e z, h r (e w)⟫| ≤ L`. -/
theorem rvs_finite_rank (μ : Measure Ω) [IsProbabilityMeasure μ] {s : ℕ}
    (H : Fin s → Ω × Ω → ℝ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hmeas : ∀ r, Measurable (H r)) (hbdd : ∀ r q, |H r q| ≤ L)
    (hsym : ∀ r p, H r p.swap = H r p) (hcent : ∀ r z, ∫ w, H r (z, w) ∂μ = 0)
    (hrow : ∀ r z, ∫ w, H r (z, w) ^ 2 ∂μ ≤ R ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (e : Ω → EuclideanSpace ℝ (Fin m)),
      Measurable e ∧ (∃ C : ℝ, ∀ z, ‖e z‖ ≤ C) ∧ ∫ z, e z ∂μ = 0 ∧
      (∀ a b : EuclideanSpace ℝ (Fin m), ∫ z, inner ℝ (e z) a * inner ℝ (e z) b ∂μ = inner ℝ a b) ∧
      ∃ h : Fin s → (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ r, (h r).IsSymmetric) ∧
        (∀ r, ∫ p, (H r p - inner ℝ (e p.1) (h r (e p.2))) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2) ∧
        (∀ r z, ‖h r (e z)‖ ≤ R) ∧
        (∀ r z w, |inner ℝ (e z) (h r (e w))| ≤ L) := by
  intro ε hε
  have hδ : 0 < ε ^ 2 / 8 := by positivity
  have hA : ∀ r, ∃ (Y : Type) (_ : Finite Y) (c : Ω → Y),
      (∀ y, MeasurableSet (c ⁻¹' {y})) ∧ RvsApprP μ Y c (H r) (ε ^ 2 / 8) := fun r =>
    rvsAppr_of_bdd (μ := μ) ⟨hmeas r, L, hbdd r⟩ (ε ^ 2 / 8) hδ
  choose Y hYfin c hcm happ using hA
  letI : ∀ r, Fintype (Y r) := fun r => Fintype.ofFinite (Y r)
  set cj : Ω → (∀ r, Y r) := fun z r => c r z with hcj_def
  have hcj : ∀ x, MeasurableSet (cj ⁻¹' {x}) := fun x => rvs_joint_cells c hcm x
  have hS : ∀ r, (rvsHL μ cj (H r)).IsSymmetric ∧ (∀ z, ‖rvsHL μ cj (H r) (rvsEV μ cj z)‖ ≤ R) ∧
      (∀ z w, |inner ℝ (rvsEV μ cj z) (rvsHL μ cj (H r) (rvsEV μ cj w))| ≤ L) ∧
      (∀ z w, rvsPr μ cj (H r) z w = inner ℝ (rvsEV μ cj z) (rvsHL μ cj (H r) (rvsEV μ cj w))) :=
    fun r => rvs_single μ cj hcj (H r) (hmeas r) hL hR (hbdd r) (hsym r) (hcent r) (hrow r)
  have hbound : ∀ r, ∫ p, (H r p - inner ℝ (rvsEV μ cj p.1) (rvsHL μ cj (H r) (rvsEV μ cj p.2))) ^ 2
      ∂(μ.prod μ) ≤ ε ^ 2 := by
    intro r
    obtain ⟨G, hG⟩ := happ r
    set Gj : (∀ r, Y r) → (∀ r, Y r) → ℝ := fun x y => G (x r) (y r) with hGj_def
    have hGj : ∫ q : Ω × Ω, (H r q - rvsCellFn cj Gj q) ^ 2 ∂(μ.prod μ) ≤ ε ^ 2 / 8 := hG
    have h8 := rvsApprox_ineq μ cj hcj (hmeas r) (hbdd r) Gj
    have hint : ∫ p, (H r p - inner ℝ (rvsEV μ cj p.1) (rvsHL μ cj (H r) (rvsEV μ cj p.2))) ^ 2
        ∂(μ.prod μ) = ∫ q : Ω × Ω, (H r q - rvsPr μ cj (H r) q.1 q.2) ^ 2 ∂(μ.prod μ) := by
      congr 1
      funext p
      rw [(hS r).2.2.2 p.1 p.2]
    rw [hint]
    linarith
  obtain ⟨C, hC⟩ := rvsEV_bdd μ cj
  exact ⟨Module.finrank ℝ (rvsW μ cj), rvsEV μ cj, rvsEV_meas μ cj hcj, ⟨C, hC⟩,
    rvsEV_mean μ cj hcj, fun a b => rvsEV_cov μ cj hcj a b, fun r => rvsHL μ cj (H r),
    fun r => (hS r).1, hbound, fun r z => (hS r).2.1 z, fun r z w => (hS r).2.2.1 z w⟩

end RieszChaos.ProofsB
