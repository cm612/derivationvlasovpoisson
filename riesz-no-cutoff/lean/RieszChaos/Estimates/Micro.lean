module

public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Smooth corrections for the likelihood (`lem:micro`)

This module states Lemma 5 (`lem:micro`, `eq:micro` and `eq:microC`) of
`Coulomb-subcritical-rev1.tex`, TeX 396–417, including the general-symbol
variant proved at TeX 1997–2016.

A correction is a time-dependent observable on `N`-particle configurations.
`particleTransportDerivative` is the space-time derivative along the actual
Newton flow, and `configL1Norm` is the expectation norm under the product law
`G_s`.  Subcritical corrections are jointly `C¹`, permutation symmetric and
bounded, and all corrections are differentiable along collision-free particle
trajectories.  Integrability of every observable and transport residual is an
explicit conclusion of the three lemma statements.  For times close to `T+1`,
the lag is cut off after `T`, so the construction remains in the profile
interval.

The general-symbol statement includes the polynomial-growth relaxation for
positive-order log-density derivatives, joint time continuity of the symbol
and its phase derivatives, and the sharp short-horizon property: agreement of
two profiles and symbols on `[0,s+N^{-2ω}]` forces equality of corrections
and of collision-free transport residuals for every `r ∈ [0,s]`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos

/-- A real-valued, time-dependent observable on `N`-particle configurations. -/
abbrev ConfigObservable (N : ℕ) := ℝ → Config N → ℝ

/-- A profile-and-symbol-dependent correction family for the third part of
`lem:micro`. -/
abbrev SymbolCorrectionFamily (N : ℕ) :=
  (ℝ → Phase → ℝ) → (ℝ → Phase → Pos) → ConfigObservable N

/-! ## Transport and regularity of configuration observables -/

/-- The space-time transport derivative `D_N` along the particle flow, at
time `s` and configuration `Z`: the within-interval derivative of
`t ↦ P(t, S_{t-s}Z)` at `t = s` (TeX 368–376, 396–405). -/
noncomputable def particleTransportDerivative {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) (s : ℝ)
    (Z : Config N) : ℝ :=
  derivWithin (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s

/-- Differentiability needed for the particle transport derivative, required
only at collision-free configurations (TeX 77–82, 396–405). -/
def TransportDifferentiable {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop :=
  ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, IsCollisionFree Z →
    DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z))
      (profileTimeInterval T) s

/-- A bounded measurable correction with the regularity required by `D_N`. -/
structure BoundedTransportCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop where
  measurable : Measurable (Function.uncurry P)
  bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, |P s Z| ≤ C
  transport : TransportDifferentiable T S P

/-- A `C¹` permutation-symmetric subcritical correction.  Symmetry is
invariance under every permutation of the particle labels. -/
structure SmoothSymmetricCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) : Prop
    extends BoundedTransportCorrection T S P where
  smooth : ContDiffOn ℝ 1 (Function.uncurry P)
    (profileTimeInterval T ×ˢ (Set.univ : Set (Config N)))
  symmetric : ∀ (s : ℝ) (σ : Equiv.Perm (Fin N)) (Z : Config N),
    P s (Z ∘ σ) = P s Z

/-- The zero observable is a bounded transport correction for every flow. -/
theorem zero_boundedTransportCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) :
    BoundedTransportCorrection T S (fun _ _ => (0 : ℝ)) where
  measurable := measurable_const
  bounded := ⟨0, le_rfl, by simp⟩
  transport := by
    intro s hs Z hZ
    fun_prop

/-- The zero observable is a smooth symmetric correction, proving the
regularity predicates in `lemma_micro_subcritical` non-vacuous. -/
theorem zero_smoothSymmetricCorrection {N : ℕ} (T : ℝ)
    (S : ℝ → Config N → Config N) :
    SmoothSymmetricCorrection T S (fun _ _ => (0 : ℝ)) where
  toBoundedTransportCorrection := zero_boundedTransportCorrection T S
  smooth := contDiffOn_const
  symmetric := by intros; rfl

/-! ## Product-law norms and residuals -/

/-- Pointwise supremum norm of a configuration observable at a fixed time. -/
noncomputable def configSupNorm {N : ℕ} (P : Config N → ℝ) : ℝ :=
  sSup (Set.range fun Z : Config N => |P Z|)

/-- The `L¹(G_s)` norm of a configuration observable, written as the
expectation of its absolute value under `G_s = f_s^{⊗N}` (TeX 368–376). -/
noncomputable def configL1Norm {N : ℕ} (f : ℝ → Phase → ℝ) (s : ℝ)
    (P : Config N → ℝ) : ℝ :=
  ∫ Z : Config N, |P Z| ∂productLaw f s N

/-- Integrability of a correction and of its transport residual for a
time-dependent pair kernel `Q`. -/
def MicroIntegrable {N : ℕ} (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : Prop :=
  Integrable (P s) (productLaw f s N) ∧
    Integrable (fun Z : Config N => particleTransportDerivative T S P s Z +
      pairKernelAverage (Q s) Z) (productLaw f s N)

/-- The quantity inside `sup_{0 ≤ s ≤ T}` in the subcritical `eq:micro`:
`‖P‖_∞ + ‖D_NP + B_N(b_s-b_s^R)‖_1`. -/
noncomputable def microSubcriticalError {N : ℕ} (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) (P : ConfigObservable N) (R s : ℝ) : ℝ :=
  configSupNorm (P s) + configL1Norm f s (fun Z =>
    particleTransportDerivative T S P s Z +
      pairKernelAverage (fun z z' =>
        bKernel (linearisedKernel α f) s z z' -
          bKernel (regularisedLinearisedKernel α χ R f) s z z') Z)

/-- Uniform time supremum of the subcritical correction error, in `ℝ≥0∞`
so an unbounded supremum is `∞`, never a junk real value. -/
noncomputable def microSubcriticalSupremum (α T : ℝ)
    (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : (N : ℕ) → ℝ → ConfigObservable N) (N : ℕ) (R : ℝ) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T =>
    ENNReal.ofReal (microSubcriticalError α T f χ (S N) (P N R) R s.1))

/-- The quantity inside `sup_{0 ≤ s ≤ T}` in `eq:microC`, for any chosen
separately centred symmetric pair-kernel family `Q`. -/
noncomputable def microCoulombError {N : ℕ} (T : ℝ)
    (f : ℝ → Phase → ℝ) (S : ℝ → Config N → Config N)
    (P : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ) (s : ℝ) : ℝ :=
  (N : ℝ) ^ coulombOmega * configL1Norm f s (P s) +
    (N : ℝ) ^ (-coulombOmega) * configL1Norm f s (fun Z =>
      particleTransportDerivative T S P s Z + pairKernelAverage (Q s) Z)

/-- Uniform time supremum of the Coulomb correction error, in `ℝ≥0∞`
so an unbounded supremum is `∞`, never a junk real value. -/
noncomputable def microCoulombSupremum (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (P : (N : ℕ) → ConfigObservable N)
    (Q : ℝ → Phase → Phase → ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T =>
    ENNReal.ofReal (microCoulombError T f (S N) (P N) Q s.1))

/-- Extended-nonnegative-real version of `LessSim`: an eventual explicit
constant bound, with no finite-real or bounded-supremum convention hidden in
the left-hand side. -/
def LessSimENNReal (A : ℕ → ℝ≥0∞) (B : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    A N ≤ ENNReal.ofReal (C * B N)

/-! ## Polynomially growing symbols and log derivatives -/

/-- Uniform polynomial bounds on all positive-order phase derivatives of
`log f_s`, the relaxation of `eq:strong` allowed for the general-symbol
assertion of `lem:micro` (TeX 408–413, 1997–2016). -/
structure UniformPolynomialLogDerivativeBounds (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  bound : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun z' : Phase => Real.log (f s z')) z‖ ≤
        C * japaneseBracket z ^ k

/-- Strong log-derivative bounds are polynomial bounds with exponent zero. -/
theorem UniformLogDerivativeBounds.toPolynomial {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : UniformLogDerivativeBounds T f) : UniformPolynomialLogDerivativeBounds T f where
  bound n hn := by
    rcases h.bound n hn with ⟨C, hC, hbound⟩
    exact ⟨0, C, hC, by simpa using hbound⟩

/-- The constant-one density satisfies the polynomial log-derivative bounds. -/
theorem exists_uniformPolynomialLogDerivativeBounds (T : ℝ) :
    ∃ f : ℝ → Phase → ℝ, UniformPolynomialLogDerivativeBounds T f := by
  refine ⟨fun _ _ => 1, ⟨?_⟩⟩
  intro n hn
  exact ⟨0, 0, le_rfl, by simp⟩

/-- A smooth phase-space symbol with uniform polynomial bounds on the symbol
and all its phase derivatives (TeX 406–413, 1997–2016). -/
structure UniformPolynomialSymbolBounds (T : ℝ)
    (a : ℝ → Phase → Pos) : Prop where
  smooth : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (a s)
  /-- The symbol is jointly continuous in time and phase, so its short-time
  averaged primitive has genuine time derivatives. -/
  continuous : ContinuousOn (Function.uncurry a)
    (profileTimeInterval T ×ˢ (Set.univ : Set Phase))
  /-- Every positive-order phase derivative is likewise jointly continuous
  on `[0,T+1] × Phase`. -/
  continuous_iteratedFDeriv : ∀ n : ℕ, 0 < n → ContinuousOn
    (fun p : ℝ × Phase => iteratedFDeriv ℝ n (a p.1) p.2)
    (profileTimeInterval T ×ˢ (Set.univ : Set Phase))
  bound : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (a s) z‖ ≤ C * japaneseBracket z ^ k

/-- The zero symbol satisfies the smooth polynomial bounds. -/
theorem exists_uniformPolynomialSymbolBounds (T : ℝ) :
    ∃ a : ℝ → Phase → Pos, UniformPolynomialSymbolBounds T a := by
  refine ⟨fun _ _ => 0, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    exact contDiff_const
  · simpa only [Function.uncurry_def] using (continuousOn_const : ContinuousOn
      (fun _ : ℝ × Phase => (0 : Pos))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
  · intro n hn
    have hzero : (fun p : ℝ × Phase =>
        iteratedFDeriv ℝ n ((fun _ _ => (0 : Pos)) p.1) p.2) = 0 := by
      funext p
      change iteratedFDeriv ℝ n (0 : Phase → Pos) p.2 = 0
      rw [iteratedFDeriv_zero]
      rfl
    rw [hzero]
    exact continuousOn_const
  · intro n
    exact ⟨0, 0, le_rfl, by simp⟩

/-- The uncentred general-symbol kernel
`(a_s(z)-a_s(z')) · K(x-x')` (TeX 405–410). -/
noncomputable def symbolKernel (α : ℝ) (a : ℝ → Phase → Pos) (s : ℝ)
    (z z' : Phase) : ℝ :=
  ⟪a s z - a s z', rieszKernel α (position z - position z')⟫_ℝ

/-- Canonical separate centring of a two-point kernel with respect to `μ`:
subtract its two one-variable means and add back its double mean. -/
noncomputable def separatelyCentredKernel (μ : Measure Phase)
    (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  Q z z' - (∫ w : Phase, Q z w ∂μ) - (∫ w : Phase, Q w z' ∂μ) +
    ∫ w : Phase, (∫ w' : Phase, Q w w' ∂μ) ∂μ

/-! ## Lemma 5(i): subcritical smooth corrections -/

/-- The subcritical part of `lem:micro`, `eq:micro` (TeX 396–403).
After choosing the smooth symmetric corrections, the limit is first
`limsup_N`, then `R ↓ 0`, in that order. -/
theorem lemma_micro_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  sorry

/-! ## Lemma 5(ii): Coulomb bounded corrections -/

/-- The Coulomb part of `lem:micro`, `eq:microC` for the score kernel
`b_s = T_s + T_s^*` (TeX 403–406).  The bound is uniform in `N` and time,
and its right-hand side allows every fixed polynomial loss `N^ε`. -/
theorem lemma_micro_coulomb {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N) (bKernel (linearisedKernel 2 f)) s) ∧
      ∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S P (bKernel (linearisedKernel 2 f)) N)
        (fun N : ℕ => (N : ℝ) ^ ε) := by
  sorry

/-! ## Lemma 5(iii): general smooth symbols and short horizon -/

/-- The general-symbol part of `lem:micro` (TeX 405–417, 1997–2016).
The log-density derivatives may grow polynomially. The last conjunct is the
sharp short-horizon assertion: if `f,f'` and `a,a'` agree on
`[0,s+N^{-2ω}]`, then the corrections and their transport residuals agree
for each `r ∈ [0,s]`, the latter on collision-free configurations. -/
theorem lemma_micro_symbol {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile 2 T f) (hpoly : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    ∃ P : (N : ℕ) → SymbolCorrectionFamily N,
      (∀ N, Measurable (Function.uncurry (P N f a))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N f a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N f a s Z| ≤ C) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (Function.uncurry (symbolKernel 2 a s))
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        IsSeparatelyCentred (vlasovMeasure f s)
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s))) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s) ∧
      (∀ ε : ℝ, 0 < ε → LessSimENNReal
        (fun N : ℕ => microCoulombSupremum T f S (fun N => P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) N)
        (fun N : ℕ => (N : ℝ) ^ ε)) ∧
      (∀ (N : ℕ) (f' : ℝ → Phase → ℝ) (a' : ℝ → Phase → Pos) s,
        s ∈ Set.Icc (0 : ℝ) T →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t) →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t) →
        ∀ r ∈ Set.Icc (0 : ℝ) s,
          P N f a r = P N f' a' r ∧
          ∀ Z : Config N, IsCollisionFree Z →
            particleTransportDerivative T (S N) (P N f a) r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
            particleTransportDerivative T (S N) (P N f' a') r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z) := by
  sorry

end RieszChaos
