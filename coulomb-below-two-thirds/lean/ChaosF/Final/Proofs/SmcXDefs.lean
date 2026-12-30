module

public import ChaosF.Final.Proofs.SmcA
public import ChaosF.Final.Proofs.FinDens

/-! # Part F, flux chain for a general force `K` (SmcX): the definitions (step 1 of the brief).

The Flux chain (`FluxDefs` ... `FluxTop`) is generalised from the core force `coreForce ζ (coreRadius β N)` to a force
`K : Pos → Pos` at `N` particles.  The only facts about the force used by the chain are bundled in `smx_Force`:
the flow kernel (`General.FlowKernel`, flow and its measurability by `bf_flow_general`), the measurability of `K`, and the
bound `‖K x‖ ≤ CK / coreRadius β N ^ 2`.  For the core they come from `smc_Core` (`smx_force_of_core`). -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff

/-- The facts about the force `K` used by the flux chain: the radius `ε > 0` (`ε = coreRadius β N` for the core),
the flow kernel, measurability, and the bound `‖K x‖ ≤ CK / ε^2`. -/
structure smx_Force (ε CK : ℝ) (K : Pos → Pos) : Prop where
  pos : 0 < ε
  flow : General.FlowKernel K
  meas : Measurable K
  bound : ∀ x : Pos, ‖K x‖ ≤ CK / ε ^ 2

theorem smx_coreRadius_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < coreRadius β N := by
  have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact Real.rpow_pos_of_pos this _

theorem smx_force_of_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ : ℝ) (N : ℕ) (hN : 1 ≤ N) (K : Pos → Pos)
    (hK : smc_Core ζ β C₁ N K) : smx_Force (coreRadius β N) C₁ K where
  pos := smx_coreRadius_pos β hN
  flow := smc_flowKernel ζ hζ β C₁ N hN K hK
  meas := hK.smooth.continuous.measurable
  bound x := by
    have hε := smx_coreRadius_pos β hN
    have e : C₁ * coreRadius β N ^ (-2 : ℝ) = C₁ / coreRadius β N ^ 2 := by
      rw [Real.rpow_neg hε.le, Real.rpow_two, div_eq_mul_inv]
    exact (hK.bounded x).trans e.le

/-- The joint measurability of the flow of `K` (`bf_flow_general`). -/
theorem smx_flow_joint {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2) :=
  (ChaosF.BarrierProofs.bf_flow_general K hK.flow N hN).2.2.2.1

/-- The density version of `F_N(t)` for a force with the flow kernel (`fin_density`, the datum at time `0`). -/
theorem smx_dens_of {ε CK : ℝ} {K : Pos → Pos} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) : General.DensityVersion K f N :=
  fin_density hK.flow (fin_dens_chaos hf.toBaseData (⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩ :
    (0 : ℝ) ∈ paddedWindow T pad)) hN

/-- `∑_i |F^K_i - E_t(X_i)|`, the particle gap for the force `K`. -/
noncomputable def smx_gap {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ≥0∞ :=
  ∑ i, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ℝ≥0∞)

/-- `A_t = ∫ ∑_i |F_i - E_t(X_i)| dF_N(t)`. -/
noncomputable def smx_A (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z, smx_gap K f t Z ∂(General.particleLaw (N := N) K f t)

/-- `B_t = ∫ |E_N(t,x) - E_t(x)| dg_N(t)`. -/
noncomputable def smx_B (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ((‖General.fluxField (N := N) K f t (by omega) z.1 - E f t z.1‖₊ : NNReal) : ℝ≥0∞)
    ∂(General.firstMarginal (N := N) K f t (by omega))

/-- The spatial density `rho_N(t,·)` of the first marginal. -/
noncomputable def smx_rhoN (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) : Pos → ℝ≥0∞ :=
  ((General.firstMarginal (N := N) K f t (by omega)).map Prod.fst).rnDeriv volume

/-- The spatial density `rho_t(x) = ∫ f_t(x,v) dv` of the datum. -/
noncomputable def smx_rhot (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ v, f t (x, v))

/-- Item 1 of `FluxConclusion` at a fixed time (the representation of the flux `J` by the pair marginal). -/
def smx_Rep (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (J : Phase → Pos) : Prop :=
  Integrable J volume ∧
    (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
      (General.firstMarginal (N := N) K f t (by omega))) ∧
    ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
      ∫ z, inner ℝ (ψ z) (J z) =
        (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1))
            ∂(General.pairMarginal (N := N) K f t (by omega))) -
          ∫ z, inner ℝ (ψ z) (General.fluxField (N := N) K f t (by omega) z.1)
            ∂(General.firstMarginal (N := N) K f t (by omega))

/-- Item 2 of `FluxConclusion` (the equation in `D'`), for the family `J`. -/
def smx_Eq (K : Pos → Pos) (f : ℝ → Phase → ℝ) (T : ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) : Prop :=
  ∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, General.fluxField (N := N) K f t (by omega) z.1))
          ∂(General.firstMarginal (N := N) K f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, General.fluxField (N := N) K f t (by omega) z.1))
          ∂(General.firstMarginal (N := N) K f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0

/-- Statement F5 for the forces `K` with `smx_Force (coreRadius β N) C₁ K` (local bound of the density). -/
def smx_F5Stmt (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smx_Force (coreRadius β N) C₁ K → ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      smx_rhoN K f N hN t x ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z

/-- Statement F6 for the cores `K` with `smc_Core ζ β C₁ N K` (entropy excess and sup bound of the density). -/
def smx_F6Stmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T,
      (∫⁻ x in {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x}, smx_rhoN K f N hN t x ≤
          ENNReal.ofReal (C * likelihoodScale N / (N : ℝ))) ∧
      (∀ᵐ x ∂(volume : Measure Pos), smx_rhoN K f N hN t x ≤
          ENNReal.ofReal (C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)))

/-- Statement F7 for the cores `K` with `smc_Core ζ β C₁ N K`: `∫ rho_N |E_N - E_t| <= C N^(-1/3)`. -/
def smx_F7Stmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ CB : ℝ, 0 < CB ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T,
      smx_B K f N hN t ≤ ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))

end ChaosF.Proofs.SmcX
