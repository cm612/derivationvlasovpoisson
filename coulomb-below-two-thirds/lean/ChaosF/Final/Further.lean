module

public import ChaosF.Final.Proofs.FluxF6B
public import ChaosF.Final.Proofs.SgfForm
public import ChaosF.Final.Proofs.SgaIF
public import ChaosF.Final.Proofs.SmcStmt
public import ChaosF.Final.Proofs.TheExample
public import ChaosF.Final.Statement
public import ChaosF.Final.Extras
public import ChaosF.Final.Proofs.AdjOp
public import ChaosF.Final.Proofs.CltWeak
public import ChaosF.Final.Proofs.ExaFinal
public import ChaosF.Setting.General
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Part F: the remaining statements of Sections 1 and 11-12 (all `sorry`)

* `main_example` (L154-161): the initial density proportional to `exp(-√(1+|x|²+|v|²))` generates a datum of `eq:data`, not stationary;
* `main_tagged_core` (L186-189): a given particle enters the core of another one with probability `≤ C N ε²`;
* `main_smooth_core` (L208-231): smooth forces, the same estimates;
* `main_signed_flux` (L11641-11667): `sup_t |∫_0^t ∫ J_N · ∇_v φ| ≤ C_φ p²/N`;
* `main_clt` (Corollary `weak:clt`, L11669-11684): finite-dimensional fluctuations;
* `main_thermal_further`, `main_thermal_clt`, `main_thermal_example` (Corollary `I:thermal`, L11717-11733): flux, weak observables, signed flux and
  fluctuations under the thermal condition, and the example.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology

/-! ## The example (L154-161) -/

/-- `exp(-√(1+|x|²+|v|²))` (not normalised). -/
noncomputable def exampleWeight (z : Phase) : ℝ := Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

/-- On a short interval the solution issued from the normalised `exampleWeight` is a datum of the theorem, and it is not stationary. -/
theorem main_example : ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ChaosData T pad C₀ c₀ f ∧
    (∀ z, f 0 z = (∫ w, exampleWeight w)⁻¹ * exampleWeight z) ∧ ∃ t ∈ Icc 0 T, ∃ z, f t z ≠ f 0 z :=
  ChaosF.Proofs.exa_example

/-! ## A tagged particle (L186-189) -/

/-- `P{∃ j ≠ i, ∃ t ≤ T, |X_i(t) - X_j(t)| ≤ ε} ≤ C N ε²`. -/
theorem main_tagged_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ coreRadius β N} ≤
      ENNReal.ofReal (C * N * coreRadius β N ^ 2) :=
  ChaosF.Proofs.tag_core_of ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc (main_trajectories ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc)

/-! ## The smooth core (L208-231) -/

/-- `K` is a smooth radial repulsive force, linear near the origin, equal to `K_ε` for `|x| ≥ r_N = exp(-p²)`, `|K| ≤ C₁ ε^{-2}`. -/
structure SmoothCore (ζ : ℝ → ℝ) (β C₁ : ℝ) (N : ℕ) (K : Pos → Pos) : Prop where
  smooth : ContDiff ℝ ∞ K
  radial : ∃ k : ℝ → ℝ, (∀ r, 0 ≤ k r) ∧ ∀ x, K x = k ‖x‖ • x
  linear : ∃ δ l : ℝ, 0 < δ ∧ ∀ x : Pos, ‖x‖ ≤ δ → K x = l • x
  eq_core : ∀ x : Pos, Real.exp (-likelihoodScale N ^ 2) ≤ ‖x‖ → K x = coreForce ζ (coreRadius β N) x
  bounded : ∀ x : Pos, ‖K x‖ ≤ C₁ * coreRadius β N ^ (-2 : ℝ)

/-- The remark: likelihood, entropy, total variation, trajectories, encounters, flux and weak observables for every smooth core, with
constants depending also on `C₁` (and on the bound `K₀` of the test). -/
theorem main_smooth_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁) (hK₀ : 0 < K₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), SmoothCore ζ β C₁ N K →
        General.MainConclusion K T C c f N ∧ General.TrajectoryConclusion K β T pad C c f N ∧
        General.FluxConclusion K β T C f N hN ∧
        ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
          (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood K T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
  by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  have hsmall := small_input χ hχ ζ hζ
  obtain ⟨C, c, hC', hc', h⟩ := smc_smooth_core ζ hζ β hβ T pad C₀ c₀ C₁ K₀ hT hpad hC hc hC₁ hK₀
    (main_result ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc)
    (main_trajectories ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc)
    (main_weak ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀)
    (ChaosF.Proofs.flf_fix ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc stop_removed)
    (ChaosF.Proofs.fli_int ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc stop_removed
      (fun T pad Cf cf a ha => ChaosF.Proofs.trj_near ζ hζ T pad Cf cf a ha
        (fun a' ha' => hsmall T pad Cf cf a' ha')
        (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha))
      (fun T pad Cf cf a ha => ChaosF.Proofs.trw_far T pad Cf cf a ha))
  exact ⟨C, c, hC', hc', fun f hf N hN K hK =>
    h f hf N hN K ⟨hK.smooth, hK.radial, hK.eq_core, hK.bounded⟩⟩

/-! ## The signed effect of the flux (L11641-11667) -/

/-- `sup_{t ≤ T} |∫_0^t ∫ J_N(u)·∇_vφ_u dz du| ≤ C p²/N` for the flux `J_N` (any version `J`: `General.IsFlux` determines it a.e.). -/
def SignedFluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
    |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N

theorem main_signed_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N), SignedFluxConclusion ζ β T C f φ N hN :=
  by
  have hMarg : ChaosF.Proofs.sgf_MargKL ζ β T pad C₀ c₀ := by
    obtain ⟨C, c, hC1, -, h⟩ := main_result ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc
    exact ⟨C, hC1, fun f hf N hN t ht => ChaosF.Proofs.flx_marg_kl ζ hζ β hf hN ht (h f hf N hN)⟩
  obtain ⟨C, hC', h⟩ := ChaosF.Proofs.sga_signed_flux_general ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀
    (main_result ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc)
    (main_weak ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hC hc hK₀)
    (ChaosF.Proofs.sga_quad_of ζ hζ β hβ T pad C₀ c₀ hMarg ChaosF.Proofs.sgf_form)
  exact ⟨C, hC', fun f hf φ hφ N hN => h f hf φ hφ N hN⟩

/-! ## The limit of the fluctuations (`weak:clt`) -/

/-- The additional regularity of `weak:clt`: exponential bounds on the phase derivatives of `f` through order five, bounded spatial derivatives of
`E` through order four, on the padded window. -/
def ExtraRegularity (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 5 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) ∧
  ∃ C : ℝ, ∀ t ∈ paddedWindow T pad, ∀ (x : Pos) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C

/-- `C_b^4(ℝ⁶)`. -/
def CbFour (ψ : Phase → ℝ) : Prop :=
  ContDiff ℝ 4 ψ ∧ ∃ K : ℝ, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j ψ z‖ ≤ K

/-- `φ` is a solution of the adjoint equation `L_f φ = 0`, `φ_τ = ψ`, in the class of tests, on a (possibly smaller) padded window. -/
def AdjointSolution (T pad : ℝ) (f : ℝ → Phase → ℝ) (τ : ℝ) (ψ : Phase → ℝ) (φ : ℝ → Phase → ℝ) : Prop :=
  φ τ = ψ ∧ ∃ pad' K : ℝ, 0 < pad' ∧ pad' ≤ pad ∧ WeakTest T pad' K φ ∧
    ∀ t ∈ paddedWindow T pad', ∀ z, linearisedGenerator f φ t z = 0

/-- `Σ_ij = Cov_{f_0}(φ^i_0, φ^j_0)`. -/
noncomputable def limitCovariance {n : ℕ} (f : ℝ → Phase → ℝ) (φ : Fin n → ℝ → Phase → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (∫ z, φ i 0 z * φ j 0 z * f 0 z) - (∫ z, φ i 0 z * f 0 z) * ∫ z, φ j 0 z * f 0 z

/-- `(√N ⟨ν_N(t_j), ψ^j⟩)_j`. -/
noncomputable def fluctuationVector {n N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (τ : Fin n → ℝ)
    (ψ : Fin n → Phase → ℝ) (Z₀ : Config N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt N * fluctuationPairing f (τ j) (ψ j) (particleFlow ζ β (τ j) Z₀)

/-- The conclusion of `weak:clt`: the adjoint solutions exist and are unique on `[0,T]`, `Σ` is a covariance matrix, and the fluctuations
converge in law to `𝒩(0, Σ)` (the maps are a.e. measurable and `∫ h(…) → ∫ h d𝒩(0,Σ)` for every bounded continuous `h`). -/
def CltConclusion (ζ : ℝ → ℝ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ (n : ℕ) (τ : Fin n → ℝ) (ψ : Fin n → Phase → ℝ), (∀ j, τ j ∈ Icc 0 T) → (∀ j, CbFour (ψ j)) →
    ∃ φ : Fin n → ℝ → Phase → ℝ, (∀ j, AdjointSolution T pad f (τ j) (ψ j) (φ j)) ∧
      (∀ j, ∀ φ' : ℝ → Phase → ℝ, AdjointSolution T pad f (τ j) (ψ j) φ' → ∀ t ∈ Icc 0 T, φ' t = φ j t) ∧
      (limitCovariance f φ).PosSemidef ∧
      (∀ N : ℕ, 2 ≤ N → AEMeasurable (fluctuationVector (N := N) ζ β f τ ψ) (productLaw f 0 N)) ∧
      ∀ h : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, h (fluctuationVector (N := N) ζ β f τ ψ Z₀) ∂(productLaw f 0 N)) atTop
          (𝓝 (∫ y, h y ∂(multivariateGaussian 0 (limitCovariance f φ))))

theorem main_clt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hf' : ExtraRegularity T pad f) : CltConclusion ζ β T pad f := by
  have he : ChaosF.Proofs.adj_WeakTest = WeakTest := by
    funext T pad K φ
    exact propext ⟨fun h => { h with }, fun h => { h with }⟩
  have hD : ChaosF.Proofs.adj_Data T pad f :=
    { smooth := hf.smooth, positive := hf.positive, probability := hf.probability, equation := hf.equation, extra := hf' }
  have h := ChaosF.Proofs.clt_of_weak ζ hζ β hβ T pad f
    (fun T pad C₀ c₀ K hT hpad hC hc hK => by
      rw [he]
      exact main_weak ζ hζ β hβ T pad C₀ c₀ K hT hpad hC hc hK)
    C₀ c₀ hf hf' (ChaosF.Proofs.adj_op T pad f hf.T_pos hf.pad_pos hD)
  unfold ChaosF.Proofs.clt_Conclusion ChaosF.Proofs.adj_AdjointSolution at h
  rw [he] at h
  exact h

/-! ## The thermal condition (`I:thermal`) -/

/-- Flux, weak observables and signed flux under the thermal condition. -/
theorem main_thermal_further (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N),
      FluxConclusion ζ β T C f N hN ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        SignedFluxConclusion ζ β T C f φ N hN :=
  (thermal_all ζ hζ β hβ γ T pad C₀ c₀ K₀ hγ hT hpad hC hc hK₀).2.2.2.1

/-- The fluctuations under the thermal condition. -/
theorem main_thermal_clt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ) (hγ : 0 < γ)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (hf' : ExtraRegularity T pad f) : CltConclusion ζ β T pad f := by
  have he : ChaosF.Proofs.adj_WeakTest = WeakTest := by
    funext T pad K φ
    exact propext ⟨fun h => { h with }, fun h => { h with }⟩
  have h := (thermal_all ζ hζ β hβ γ T pad C₀ c₀ 1 hγ hf.T_pos hf.pad_pos hf.C_pos hf.c_pos one_pos).2.2.2.2 f hf hf'
  unfold ChaosF.Proofs.clt_Conclusion ChaosF.Proofs.adj_AdjointSolution at h
  rw [he] at h
  exact h

/-- `exp(-√(1+|x|²) - γ|v|²/2 + ψ(x,v))` (not normalised). -/
noncomputable def thermalWeight (γ : ℝ) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2) - γ * ‖z.2‖ ^ 2 / 2 + ψ z)

/-- The example of `I:thermal`: any `ψ ∈ C_b^∞(ℝ⁶)`, no smallness or symmetry. -/
theorem main_thermal_example (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ThermalData γ T pad C₀ c₀ f ∧
      ∀ z, f 0 z = (∫ w, thermalWeight γ ψ w)⁻¹ * thermalWeight γ ψ z :=
  ChaosF.Proofs.the_example γ hγ ψ hψ hψ'

end ChaosF
