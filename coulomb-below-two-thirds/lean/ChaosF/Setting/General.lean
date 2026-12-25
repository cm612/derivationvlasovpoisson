module

public import ChaosF.Final.ExtrasDefs

/-! # Part F: the objects of the setting for an arbitrary pair force `K : ℝ³ → ℝ³`

Needed three times in the paper: the smooth core replacing `g` for `ε r < r_N` (remark L208-231), the core at an arbitrary radius with an
arbitrary `0 < σ_* < 1` (Theorem `thm:tailbarrier`, L13170-13187), and the unregularised Coulomb force (same theorem, L13186).  Every definition is
the definition of `Setting/Basic.lean`, `Setting/Law.lean`, `Final/Extras.lean` with `K` in place of `coreForce ζ (coreRadius β N)`; the
`*_core` lemmas below (all `rfl`) say that nothing changed.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

namespace General

/-- Entire collision-free solution of `Ẋ_i = V_i`, `V̇_i = q ∑_{j≠i} K(X_i - X_j)`. -/
def IsEntire {N : ℕ} (K : Pos → Pos) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧ ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t

/-- The initial data with an entire collision-free solution (conull and the solution unique there: `flow_general`). -/
def goodInitial {N : ℕ} (K : Pos → Pos) : Set (Config N) := {Z | ∃ γ : ℝ → Config N, IsEntire K Z γ}

/-- The flow on the good set, the identity off it. -/
noncomputable def flow {N : ℕ} (K : Pos → Pos) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial K then (Classical.choose h) t else Z

/-- `F_N(t)`. -/
noncomputable def particleLaw {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  (productLaw f 0 N).map (flow K t)

/-- The density version `F_N(t, Z) = ∏_i f_0((Φ_{-t} Z)_i)` on the good set, `0` off it. -/
noncomputable def particleDensity {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial K then ∏ i, f 0 (flow K (-t) Z i) else 0

/-- `Λ_t(Z_0) = log (F_N(t)/f_t^{⊗N})(Z(t))` on the good set, `0` off it. -/
noncomputable def likelihood {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial K then
      Real.log (particleDensity K f t (flow K t Z)) - Real.log (referenceDensity f t (flow K t Z)) else 0

/-- `F_N(t)` is a probability measure with the density version `particleDensity`, constant along the flow. -/
def DensityVersion (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  Measurable (fun p : ℝ × Config N => particleDensity K f p.1 p.2) ∧
  (∀ t, IsProbabilityMeasure (particleLaw (N := N) K f t)) ∧
  (∀ t, particleLaw (N := N) K f t =
    volume.withDensity (fun Z => ENNReal.ofReal (particleDensity K f t Z))) ∧
  (∀ t (Z : Config N), Z ∈ goodInitial K → particleDensity K f t (flow K t Z) = ∏ i, f 0 (Z i))

/-- The three claims of Theorem `I:result` for the force `K` (same constants `C, c`, same `p`). -/
def MainConclusion (K : Pos → Pos) (T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion K f N ∧
  (productLaw f 0 N) {Z : Config N | ∃ t ∈ Icc 0 T, C * likelihoodScale N < |likelihood K f t Z|} ≤
    ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) K f t) (productLaw f t N) ≤ ENNReal.ofReal (C * likelihoodScale N)) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc 0 T,
    tvDist (marginal (particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale N / N)

/-- The unordered pairs which come within `r` on `[0,T]`. -/
noncomputable def encounterPairs {N : ℕ} (K : Pos → Pos) (T r : ℝ) (Z : Config N) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun ij : Fin N × Fin N =>
    ij.1 < ij.2 ∧ ∃ t ∈ Icc 0 T, ‖(flow K t Z ij.1).1 - (flow K t Z ij.2).1‖ ≤ r

/-- The good event of `paths:results` for the force `K` (`ε = N^{-β}` in the count). -/
def TrajectoryGood {N : ℕ} (K : Pos → Pos) (β T C : ℝ) (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) : Prop :=
  (∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ Icc 0 T, ‖flow K t Z i - φ t 0 (Z i)‖ ≤ s i) ∧
      (N : ℝ)⁻¹ * ∑ i, s i ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ))) ∧
  ∀ r : ℝ, 0 ≤ r → ((encounterPairs K T r Z).card : ℝ) ≤ C * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2

def TrajectoryConclusion (K : Pos → Pos) (β T pad C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
    (productLaw f 0 N) {Z : Config N | ¬ TrajectoryGood K β T C φ Z} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- The law of `Z_1(t)`. -/
noncomputable def firstMarginal {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) : Measure Phase :=
  (particleLaw (N := N) K f t).map (fun Z : Config N => Z ⟨0, hN⟩)

/-- The law of `(Z_1(t), Z_2(t))`. -/
noncomputable def pairMarginal {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 1 < N) :
    Measure (Phase × Phase) :=
  (particleLaw (N := N) K f t).map (fun Z : Config N => (Z ⟨0, by omega⟩, Z ⟨1, hN⟩))

/-- `E_N` with the UNCUT kernel. -/
noncomputable def fluxField {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) (x : Pos) : Pos :=
  ∫ z', CoulombCutoff.coulombKernel 1 (x - z'.1) ∂(firstMarginal (N := N) K f t hN)

/-- `J` is the flux `J_N` on `[0,T]` (clause 1 of `FluxConclusion`): it determines `J t` almost everywhere, for each `t`. -/
def IsFlux (K : Pos → Pos) (T : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (J t) volume ∧
      (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
        (firstMarginal (N := N) K f t (by omega))) ∧
      ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
        ∫ z, inner ℝ (ψ z) (J t z) =
          (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1)) ∂(pairMarginal (N := N) K f t (by omega))) -
            ∫ z, inner ℝ (ψ z) (fluxField (N := N) K f t (by omega) z.1) ∂(firstMarginal (N := N) K f t (by omega))

/-- `flux:eq` for the force `K`. -/
def FluxConclusion (K : Pos → Pos) (β T C : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∃ J : ℝ → Phase → Pos,
    IsFlux K T f N hN J ∧
    (∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) K f t (by omega) z.1))
          ∂(firstMarginal (N := N) K f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) K f t (by omega) z.1))
          ∂(firstMarginal (N := N) K f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0) ∧
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ)))) ∧
    (∀ t ∈ Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤
      ENNReal.ofReal (C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / N)))

/-- The good event of `weak:result` for the force `K`. -/
def WeakGood {N : ℕ} (K : Pos → Pos) (T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |fluctuationPairing f t (φ t) (flow K t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (flow K u Z₀)| ≤
    C * likelihoodScale N / N

/-! ## Nothing changed for the core force (`rfl`) -/

theorem goodInitial_core (ζ : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    goodInitial (N := N) (coreForce ζ (coreRadius β N)) = ChaosF.goodInitial ζ β := rfl

theorem flow_core (ζ : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    flow (N := N) (coreForce ζ (coreRadius β N)) = ChaosF.particleFlow ζ β := rfl

theorem likelihood_core (ζ : ℝ → ℝ) (β : ℝ) (N : ℕ) :
    likelihood (N := N) (coreForce ζ (coreRadius β N)) = ChaosF.likelihood ζ β := rfl

theorem densityVersion_core (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) :
    DensityVersion (coreForce ζ (coreRadius β N)) f N = ChaosF.DensityVersion ζ β f N := rfl

theorem mainConclusion_core (ζ : ℝ → ℝ) (β T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) :
    MainConclusion (coreForce ζ (coreRadius β N)) T C c f N = ChaosF.MainConclusion ζ β T C c f N := rfl

theorem trajectoryConclusion_core (ζ : ℝ → ℝ) (β T pad C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) :
    TrajectoryConclusion (coreForce ζ (coreRadius β N)) β T pad C c f N =
      ChaosF.TrajectoryConclusion ζ β T pad C c f N := rfl

theorem fluxConclusion_core (ζ : ℝ → ℝ) (β T C : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    FluxConclusion (coreForce ζ (coreRadius β N)) β T C f N hN = ChaosF.FluxConclusion ζ β T C f N hN := rfl

theorem weakGood_core (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) :
    WeakGood (N := N) (coreForce ζ (coreRadius β N)) T C f φ = ChaosF.WeakGood ζ β T C f φ := rfl

/-! ## The flow exists -/

/-- The forces for which the flow is defined almost everywhere (L391-408 for the core; L13207 for Coulomb): radial, repulsive, bounded
away from the origin, Lipschitz away from the origin.  No condition at the origin. -/
structure FlowKernel (K : Pos → Pos) : Prop where
  radial : ∃ k : ℝ → ℝ, (∀ r, 0 ≤ k r) ∧ ∀ x, K x = k ‖x‖ • x
  bounded_away : ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ x : Pos, η ≤ ‖x‖ → ‖K x‖ ≤ B
  lipschitz_away : ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, η ≤ ‖x‖ → η ≤ ‖y‖ → ‖K x - K y‖ ≤ L * ‖x - y‖

end General

end ChaosF
