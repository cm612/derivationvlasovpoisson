module

public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.ProofsB.VarSup.OverlapData

/-! # The initial layer for Maxwellian velocities: definitions (TeX 2154–2233)

The kernels of the proof of `eq:maxwell` and the exact statements of its steps. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

/-- The assumptions of Section `sec:maxwell` (TeX 2157–2161), with the convention that `f_0` is a
probability density. -/
structure MaxwellProfile (β : ℝ) (ρ₀ : Pos → ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  hβ : 0 < β
  density_pos : ∀ x, 0 < ρ₀ x
  /-- The positive order derivatives of `log ρ₀` have polynomial growth. -/
  log_density : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
    ‖iteratedFDeriv ℝ n (fun y => Real.log (ρ₀ y)) x‖ ≤ C * (1 + ‖x‖) ^ k
  initial : ∀ x v : Pos, f 0 (x, v) =
    ρ₀ x * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖v‖ ^ 2 / 2)
  classical : IsClassicalVlasovOnInterval 2 T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z) = 1

namespace ProofsB.Mxw

/-- A positive solution whose logarithm has derivatives of polynomial growth: `BaseProfile` without
the global bound of the score. -/
structure PolyProfile (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  classical : IsClassicalVlasovOnInterval 2 T f
  schwartz : UniformSchwartz T f
  field_boundedLipschitz : UniformBoundedLipschitzField 2 T f
  initial_mass_one : (∫ z : Phase, f 0 z) = 1
  log_poly : UniformPolynomialLogDerivativeBounds T f

/-- A family of symbols with polynomial bounds which do not depend on the index. -/
structure SymbolFamily {ι : Type} (T : ℝ) (a : ι → ℝ → Phase → Pos) : Prop where
  each : ∀ i, UniformPolynomialSymbolBounds T (a i)
  bound : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
    ‖iteratedFDeriv ℝ n (a i s) z‖ ≤ C * japaneseBracket z ^ k

/-- The kernel `(g(z) - g(z')) · L(x - x')`. -/
noncomputable def ker (g : Phase → Pos) (L : Pos → Pos) (z z' : Phase) : ℝ :=
  ⟪g z - g z', L (position z - position z')⟫_ℝ

/-- `B_s(g, L)` of TeX 2183–2184: the pair average of the kernel, centred in both variables. -/
noncomputable def B {N : ℕ} (f : ℝ → Phase → ℝ) (s : ℝ) (g : Phase → Pos) (L : Pos → Pos)
    (Z : Config N) : ℝ :=
  pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s) (ker g L)) Z

theorem symbolKernel_eq_ker (a : ℝ → Phase → Pos) (s : ℝ) :
    symbolKernel 2 a s = ker (a s) (rieszKernel 2) := rfl

/-- The truncated Coulomb potential `Y` (TeX 2196–2198). -/
noncomputable def Y (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : ℝ := (χ (‖y‖ / τ) - χ (‖y‖ / r)) / ‖y‖

/-- The inner radius `r = (N √τ)⁻¹` (TeX 2193). -/
noncomputable def rad (N : ℕ) (τ : ℝ) : ℝ := ((N : ℝ) * Real.sqrt τ)⁻¹

/-- The energy correction `W_s` (TeX 2193–2199). -/
noncomputable def W (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (τ r : ℝ) (N : ℕ) : ConfigObservable N :=
  fun s Z => pairKernelAverage (separatelyCentredKernel (vlasovMeasure f s)
    (fun z z' => Y χ τ r (position z - position z'))) Z

/-- The range of the time scale: `N^{-2ω} ≤ τ ≤ N^{-ω/3}` and `2τ ≤ T+1`, `N ≥ 1` (TeX 2172–2175). -/
def Admissible (T : ℝ) (N : ℕ) (τ : ℝ) : Prop :=
  1 ≤ N ∧ (N : ℝ) ^ (-2 * coulombOmega) ≤ τ ∧ τ ≤ (N : ℝ) ^ (-coulombOmega / 3) ∧ 2 * τ ≤ T + 1

/-- The general-symbol part of `lem:micro` for one profile and each fixed symbol. -/
def SymbolInput (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ a : ℝ → Phase → Pos, UniformPolynomialSymbolBounds T a →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc (0 : ℝ) T → ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Icc (0 : ℝ) T → MicroIntegrable T f (S N) (P N)
        (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T,
        microCoulombError T f (S N) (P N)
          (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s ≤
            C * (N : ℝ) ^ ε

/-- A correction of size `C` for one symbol, one particle number and one flow, with transport
residual at most `C N^(ω+ε)` in first norm. -/
def Good (T : ℝ) (f : ℝ → Phase → ℝ) (ε : ℝ) {N : ℕ} (S : ℝ → Config N → Config N)
    (a : ℝ → Phase → Pos) (C : ℝ) : Prop :=
  ∃ P : ConfigObservable N, Measurable (Function.uncurry P) ∧ TransportDifferentiable T S P ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ Z, |P s Z| ≤ C) ∧
    (∀ s ∈ Icc (0 : ℝ) T, MicroIntegrable T f S P
      (fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)) s) ∧
    ∀ s ∈ Icc (0 : ℝ) T, configL1Norm f s (fun Z => particleTransportDerivative T S P s Z +
      B f s (a s) (rieszKernel 2) Z) ≤ C * (N : ℝ) ^ (coulombOmega + ε)

/-! ## The steps -/

/-- Step 0: a Maxwell profile is a polynomial profile. -/
def StepProfile : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f → PolyProfile T f

/-- Step 1 (TeX 2176–2181): Taylor's formula for the score, uniformly in `τ`. -/
def StepTaylor : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f →
    ∃ c : Pos → Pos, ContDiff ℝ (⊤ : ℕ∞) c ∧
      (∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C * (1 + ‖x‖) ^ k) ∧
      ∃ a : {τ : ℝ // 0 < τ ∧ 2 * τ ≤ T + 1} → ℝ → Phase → Pos, SymbolFamily T a ∧
        ∀ τ, ∀ s ∈ Icc (0 : ℝ) (2 * τ.1), ∀ z : Phase,
          velocityScore f s z = -β • velocity z + s • c (position z) + τ.1 ^ 2 • a τ s z

/-- Step 2: the bound of the symbol lemma is uniform for a bounded family of symbols. -/
def StepUniform : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f → SymbolInput T f →
  ∀ a : ℕ → ℝ → Phase → Pos, SymbolFamily T a →
    ∀ S : (N : ℕ) → ℝ → Config N → Config N, (∀ N, IsRieszParticleFlow 2 (S N)) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, Good T f ε (S N) (a N) C

/-- Step 3 (TeX 2185–2187): the contribution of `c`. -/
def StepC : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ c : Pos → Pos, ContDiff ℝ 1 c →
    (∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖c x‖ + ‖fderiv ℝ c x‖ ≤ C * (1 + ‖x‖) ^ k) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (B (N := N) f s (fun z => c (position z)) (rieszKernel 2)) (productLaw f s N) ∧
      ∫ Z, |B (N := N) f s (fun z => c (position z)) (rieszKernel 2) Z| ∂productLaw f s N ≤ C

/-- Step 4 (TeX 2203–2210): the velocity part against the potential, `N r + τ^(-1/2)`. -/
def StepVelocity : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T,
    ∀ τ r : ℝ, 0 < r → 2 * r ≤ τ → τ ≤ T + 1 →
      let L := fun y => rieszKernel 2 y + gradient (Y χ τ r) y
      Integrable (B (N := N) f s velocity L) (productLaw f s N) ∧
      ∫ Z, |B (N := N) f s velocity L Z| ∂productLaw f s N ≤ C * ((N : ℝ) * r + τ ^ (-(1 / 2) : ℝ))

/-- Step 5 (TeX 2200–2204): the energy correction is transported, and `D_N W = -B(v, -∇Y)`. -/
def StepEnergy : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
    ∀ τ r : ℝ, 0 < r → r ≤ τ →
      Measurable (Function.uncurry (W f χ τ r N)) ∧ TransportDifferentiable T S (W f χ τ r N) ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ Z : Config N, IsCollisionFree Z →
        particleTransportDerivative T S (W f χ τ r N) s Z = B f s velocity (gradient (Y χ τ r)) Z

/-- Step 6 (TeX 2212–2220): moments of `W` and the second moment of its derivative. -/
def StepMoments : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∀ χ : ℝ → ℝ, SmoothCutoff χ →
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ τ : ℝ, 0 < τ →
      τ ≤ T + 1 → rad N τ ≤ τ →
        Integrable (fun Z => W f χ τ (rad N τ) N s Z ^ (2 * p)) (productLaw f s N) ∧
        ∫ Z, W f χ τ (rad N τ) N s Z ^ (2 * p) ∂productLaw f s N ≤ C * τ ^ p) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ τ r : ℝ, 0 < r → r ≤ τ → τ ≤ T + 1 →
      Integrable (fun Z => B (N := N) f s velocity (gradient (Y χ τ r)) Z ^ 2) (productLaw f s N) ∧
      ∫ Z, B (N := N) f s velocity (gradient (Y χ τ r)) Z ^ 2 ∂productLaw f s N ≤ C * r⁻¹

/-- Step 7: from a bounded correction to the total variation distance, on `[0,t]`, without a global
bound of the score. Model: `varSup_overlap_bound`. -/
def StepOverlap : Prop := ∀ {T : ℝ} {f : ℝ → Phase → ℝ}, PolyProfile T f →
  ∃ V : ℝ, 0 ≤ V ∧ ∀ {N : ℕ} {S : ℝ → Config N → Config N}, IsRieszParticleFlow 2 S → 0 < N →
    ∀ {Q : ConfigObservable N}, VarSupTransport T S Q → Measurable (Function.uncurry Q) →
    ∀ {t C A R : ℝ}, 0 ≤ t → t ≤ T → 0 ≤ R →
      (∀ s ∈ Icc (0 : ℝ) t, ∀ Z, |Q s Z| ≤ C) →
      (∀ s ∈ Icc (0 : ℝ) t, Integrable (varSupResidualAt T f S Q s) (productLaw f s N)) →
      (∀ s ∈ Icc (0 : ℝ) t, (∫ Z, |Q s Z| ∂productLaw f s N) ≤ A) →
      (∀ s ∈ Icc (0 : ℝ) t, (∫ Z, |varSupResidualAt T f S Q s Z| ∂productLaw f s N) ≤ R) →
      tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
        2 * Real.exp C * A + t * (Real.exp C * (R + V))

/-- The statement `eq:maxwell`, TeX 2162–2166. -/
def Target : Prop := ∀ {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ},
  MaxwellProfile β ρ₀ T f → SymbolInput T f →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S → ∀ t ∈ Icc (0 : ℝ) T,
        tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
          C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t + t ^ 3 * (N : ℝ) ^ coulombOmega)

end ProofsB.Mxw
end RieszChaos
