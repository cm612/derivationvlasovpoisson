module

public import ChaosF.Final.ExtrasDefs

/-! # Job S-A: definitions for `sga_signed_flux` (prefix `sga_`)

Imports: `ExtrasDefs` only (the overlay chain). `General` and `FluxDefs` import `Final/Extras` in this build, and `Extras` and
`ExtrasDefs` declare the same names (`pairNormal`, ...), so they cannot be imported together with `WeaB5`. Hence the
top-level copies `sgaIsFlux` (= `General.IsFlux (coreForce ζ (coreRadius β N))`, unfolded) and `sgaFlxMain` (= `flx_Main`).

The signed flux bound `main_signed_flux` (`Final/Further.lean`) for the flux `J_N` of `General.IsFlux`:
* `sgaConclusion`: the conclusion `SignedFluxConclusion` of `Further.lean`, copied verbatim;
* `sgaQuad`: the input `hQ` of the quadratic term (`sgf_quad`, Part B), in the exact form of the brief;
* `sgaRem`: the remainder `R_t(Z_0)`, the quantity of `WeakGood` (`Final/Extras.lean`), so that `WeakGood` is `|R_t| <= C p/N`;
* `sgaS`: the mean-field term `S(u) = int <A, E_N - E> dg - int <A, E_N - E> f`, with `A = nabla_v phi_u`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- `General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J`, unfolded to the top-level marginals (copy of `flx_Rep` over `[0,T]`). -/
def sgaIsFlux (ζ : ℝ → ℝ) (β T : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (J t) volume ∧
    (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
      (firstMarginal (N := N) ζ β f t (by omega))) ∧
    ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
      ∫ z, inner ℝ (ψ z) (J t z) =
        (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))
            ∂(pairMarginal (N := N) ζ β f t (by omega))) -
          ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1)
            ∂(firstMarginal (N := N) ζ β f t (by omega))

/-- `flx_Main` (copy, `FluxDefs.lean`): the conclusion `MainConclusion` of `main_result` with some constants. -/
def sgaFlxMain (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

/-- The conclusion of `main_signed_flux` for one datum `f`, one test `φ` and one `N`: `SignedFluxConclusion` (copied). -/
def sgaConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∀ J : ℝ → Phase → Pos, sgaIsFlux ζ β T f N hN J → ∀ t ∈ Icc 0 T,
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
    |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N

/-- General form of `sgaFlxMain` for a class `Cls` of data (the body of `flx_MainG`). -/
def sgaFlxMainG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ), 2 ≤ N → MainConclusion ζ β T C c f N

/-- The input `hQ` (`sgf_quad`, Part B): under `flx_Main`, the quadratic mean-field term is `<= C K p^2/N`
for every bounded measurable vector field `A`. -/
def sgaQuad (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  sgaFlxMain ζ β T pad C₀ c₀ → ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ u ∈ Icc 0 T, ∀ (A : Phase → Pos) (K : ℝ), Measurable A → 0 ≤ K → (∀ z, ‖A z‖ ≤ K) →
      |(∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
          ∂(firstMarginal (N := N) ζ β f u (by omega))) -
        ∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z| ≤
        C * K * likelihoodScale N ^ 2 / N

/-- General form of `sgaQuad` for a class `Cls` of data: the input of the quadratic term under `sgaFlxMainG`. -/
def sgaQuadG (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  sgaFlxMainG ζ β T Cls → ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (N : ℕ) (hN : 2 ≤ N), ∀ u ∈ Icc 0 T, ∀ (A : Phase → Pos) (K : ℝ), Measurable A → 0 ≤ K → (∀ z, ‖A z‖ ≤ K) →
      |(∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
          ∂(firstMarginal (N := N) ζ β f u (by omega))) -
        ∫ z, inner ℝ (A z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z| ≤
        C * K * likelihoodScale N ^ 2 / N

/-- The remainder `R_t(Z_0) = <ν_t, φ_t> - <ν_0, φ_0> - int_0^t <ν_u, L_f φ_u> du` of the weak form: the expression of
`WeakGood` (so `WeakGood` says `|R_t(Z_0)| <= C p/N` for all `t` in `[0,T]`). -/
noncomputable def sgaRem (ζ : ℝ → ℝ) (β : ℝ) (f φ : ℝ → Phase → ℝ) {N : ℕ} (t : ℝ) (Z₀ : Config N) : ℝ :=
  fluctuationPairing f t (φ t) (particleFlow ζ β t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
    ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀)

/-- The mean-field term `S(u) = int <A_u, E_N - E> dg_u - int <A_u, E_N - E> f_u`, `A_u = nabla_v phi_u`. -/
noncomputable def sgaS (ζ : ℝ → ℝ) (β : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (u : ℝ) : ℝ :=
  (∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1)
      ∂(firstMarginal (N := N) ζ β f u (by omega))) -
    ∫ z, inner ℝ (velocityGrad φ u z) (fluxField (N := N) ζ β f u (by omega) z.1 - E f u z.1) * f u z

end ChaosF
