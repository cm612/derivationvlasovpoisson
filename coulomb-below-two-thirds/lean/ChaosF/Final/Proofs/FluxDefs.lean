module

public import ChaosF.Final.ExtrasDefs

/-! # Part F, flux correction (`flux:eq`): inputs, auxiliary terms and the intermediate statements.

The conclusion `FluxConclusion` (`Final/Extras.lean`) is reused directly: `Extras.olean` is importable, so no copy is made.
Inputs of `main_flux_of` (`FluxTop.lean`):
* `flx_Main` : `hM`, the conclusion `MainConclusion` of `main_result` (with its own constants);
* `flx_Int`  : `hI` (`paths:integrated`), in lintegral form: the bad set is `{Z | C N D < ∫⁻_0^T ∑_i |F_i - E_t(X_i)| dt}`
  (lintegral, not Bochner, so that no junk value of a non-integrable integral can make the hypothesis too strong);
* `flx_Fix`  : `hF` (`paths:fixed`), `∫⁻ ∑_i |F_i - E_t(X_i)| d(F_N(t)) <= C (N D + p^2 M)`.
`D = N^(-1/3)`, `p = likelihoodScale N`, `M = N^-1 / coreRadius^2`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- The particle gap `∑_i |F_i - E_t(X_i)|` at the configuration `Z` (`F_i = newtonForce`, `X_i` the position of particle `i`). -/
noncomputable def flx_gap {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ENNReal :=
  ∑ i, ((‖newtonForce ζ β Z i - E f t (Z i).1‖₊ : NNReal) : ENNReal)

/-- `A_t = ∫ ∑_i |F_i - E_t(X_i)| dF_N(t)`, the expectation of the particle gap at time `t`. -/
noncomputable def flx_A (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (t : ℝ) : ENNReal :=
  ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t)

/-- `B_t = ∫ |E_N(t,x) - E_t(x)| dg_N(t)` (`g_N(t)` the first marginal, `E_N` the uncut field of `FluxConclusion`). -/
noncomputable def flx_B (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) : ENNReal :=
  ∫⁻ z, ((‖fluxField (N := N) ζ β f t (by omega) z.1 - E f t z.1‖₊ : NNReal) : ENNReal)
    ∂(firstMarginal (N := N) ζ β f t (by omega))

/-- The spatial density `rho_N(t,·)` of the first marginal (Radon-Nikodym derivative with respect to Lebesgue measure on `Pos`). -/
noncomputable def flx_rhoN (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) : Pos → ENNReal :=
  ((firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst).rnDeriv volume

/-- The spatial density `rho_t(x) = ∫ f_t(x,v) dv` of the datum. -/
noncomputable def flx_rhot (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ENNReal :=
  ENNReal.ofReal (∫ v, f t (x, v))

/-- Input `hM`: the conclusion of `main_result` (with some constants). -/
def flx_Main (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

/-- Input `hI` (`paths:integrated`), lintegral form: `F_N` gives `P(C N D < ∫_0^T ∑|F_i - E_t X_i| dt) <= C e^{-c p}`
along the particle flow. -/
def flx_Int (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ), 2 ≤ N →
      (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z)} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- Input `hF` (`paths:fixed`): `∫ ∑_i |F_i - E_t(X_i)| dF_N(t) <= C (N D + p^2 M)` for `t ∈ [0,T]`. -/
def flx_Fix (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ), 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t) ≤
        ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)))

/-- Item 1 of `FluxConclusion` at a fixed time `t`: `J` is integrable, the uncut kernel is integrable against `g_N(t)`,
and `J` represents `(1-q) K_eps F^(2) - E_N g_N` against bounded measurable test fields. -/
def flx_Rep (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (J : Phase → Pos) : Prop :=
  Integrable J volume ∧
    (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
      (firstMarginal (N := N) ζ β f t (by omega))) ∧
    ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
      ∫ z, inner ℝ (ψ z) (J z) =
        (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))
            ∂(pairMarginal (N := N) ζ β f t (by omega))) -
          ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1)
            ∂(firstMarginal (N := N) ζ β f t (by omega))

/-- Item 2 of `FluxConclusion` (the equation in `D'`), for the family `J`. -/
def flx_Eq (ζ : ℝ → ℝ) (β : ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) : Prop :=
  ∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0

/-- Statement F5 (local bound: `rho_N(t,x) <= C N^(3/2) ∫_{|z-x| <= N^(-1/2)} rho_N(t,z) dz` almost everywhere). -/
def flx_F5Stmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      flx_rhoN ζ β f N hN t x ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z

/-- Statement F6 (entropy: the excess `a = rho_N 1{rho_N > 2 rho_t}` has `||a||_1 <= C p/N`, and `||rho_N||_inf <= C(1+N^(1/2) p)`). -/
def flx_F6Stmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      (∫⁻ x in {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x}, flx_rhoN ζ β f N hN t x ≤
          ENNReal.ofReal (C * likelihoodScale N / (N : ℝ))) ∧
      (∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x ≤
          ENNReal.ofReal (C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)))

/-- Statement F7 (`int rho_N |E_N - E_t| <= C D`, from F5, F6 and the kernel bound `||K * w||_inf <= C ||w||_1^(1/3) ||w||_inf^(2/3)`). -/
def flx_F7Stmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ CB : ℝ, 0 < CB ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      flx_B ζ β f N hN t ≤ ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))

/-- General form of `flx_Main` for a class `Cls` of densities (`flx_Main` is `flx_MainG` with `Cls := ChaosData`). -/
def flx_MainG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

theorem flx_Main_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_Main ζ β T pad C₀ c₀ ↔ flx_MainG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- General form of `flx_Int` for a class `Cls`. -/
def flx_IntG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ), 2 ≤ N →
      (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, flx_gap ζ β f t (particleFlow ζ β t Z)} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

theorem flx_Int_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_Int ζ β T pad C₀ c₀ ↔ flx_IntG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- General form of `flx_Fix` for a class `Cls`. -/
def flx_FixG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ), 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∫⁻ Z, flx_gap ζ β f t Z ∂(particleLaw (N := N) ζ β f t) ≤
        ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)))

theorem flx_Fix_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_Fix ζ β T pad C₀ c₀ ↔ flx_FixG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- General form of `flx_F5Stmt` for a class `Cls`. -/
def flx_F5StmtG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume : Measure Pos),
      flx_rhoN ζ β f N hN t x ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z

theorem flx_F5Stmt_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_F5Stmt ζ β T pad C₀ c₀ ↔ flx_F5StmtG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- General form of `flx_F6Stmt` for a class `Cls`. -/
def flx_F6StmtG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      (∫⁻ x in {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x}, flx_rhoN ζ β f N hN t x ≤
          ENNReal.ofReal (C * likelihoodScale N / (N : ℝ))) ∧
      (∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x ≤
          ENNReal.ofReal (C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)))

theorem flx_F6Stmt_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_F6Stmt ζ β T pad C₀ c₀ ↔ flx_F6StmtG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- General form of `flx_F7Stmt` for a class `Cls`. -/
def flx_F7StmtG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ CB : ℝ, 0 < CB ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ t ∈ Icc 0 T,
      flx_B ζ β f N hN t ≤ ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))

theorem flx_F7Stmt_iff (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) :
    flx_F7Stmt ζ β T pad C₀ c₀ ↔ flx_F7StmtG ζ β T (ChaosData T pad C₀ c₀) := Iff.rfl

end ChaosF
