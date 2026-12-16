module

public import CoulombCutoff.Setting.ParticleSystem
public import CoulombCutoff.Setting.VlasovPoisson
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Laws, densities, the logarithmic ratio and the bad set

Realises the objects of rev4 §1-2 (`F_N`, `λ(t)`, k-marginals, product laws): nodes A.Set.14-18.
Differs from the paper (Q(ii)): `F_N` is not defined explicitly there; here
`F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)`. The bad set is stated with the outer measure `volume`-free
`Measure` applied directly (D3).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The initial one-particle measure `f_in dz` (A.Set.14). -/
noncomputable def initialMeasure (fin : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (fin z))

/-- The law of the initial configuration: `(f_in dz)^{⊗N}` (A.Set.14). -/
noncomputable def initialLaw (fin : Phase → ℝ) (N : ℕ) : Measure (Config N) :=
  Measure.pi (fun _ : Fin N => initialMeasure fin)

/-- Joint density `F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)`, constant along the flow (A.Set.15). -/
noncomputable def jointDensity {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  ∏ i, fin ((Φ (-t) Z) i)

/-- The logarithmic ratio `λ(t) = log (F_N / f_t^{⊗N})` along the trajectory started at `Z₀`
(rev4 `eq:log`; A.Set.16). -/
noncomputable def logRatio {N : ℕ} (Φ : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (t : ℝ) (Z₀ : Config N) : ℝ :=
  Real.log (jointDensity Φ fin t (Φ t Z₀)) - Real.log (∏ i, f t ((Φ t Z₀) i))

/-- The `k`-particle marginal of the law of `Z(t)` (first `k` particles; A.Set.17). -/
noncomputable def marginalLaw {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (t : ℝ)
    (k : ℕ) (h : k ≤ N) : Measure (Config k) :=
  ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (Fin.castLE h i))

/-- The product law `(f_t dz)^{⊗k}` (A.Set.17). -/
noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) : Measure (Config k) :=
  Measure.pi (fun _ : Fin k => volume.withDensity (fun z => ENNReal.ofReal (f t z)))

/-- `productLaw f t k` is `Measure.pi` of the one-particle law `f_t dz` (bookkeeping, A.S2.3,
A.S3.2; the one copy of the lemma, REVIEW_FINDINGS F14; `vlasovMeasure` of S2Log and `sliceMeasure`
of S3Product are definitionally `volume.withDensity (ofReal ∘ f t)`, so `rfl` converts). -/
theorem productLaw_eq_pi (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) :
    productLaw f t k =
      Measure.pi (fun _ : Fin k => volume.withDensity (fun z => ENNReal.ofReal (f t z))) := rfl

/-- The bad set `{Z₀ | ∃ t ∈ [0,T], |λ(t)| > A N^{7/50}}` (rev4 `eq:log`, `p = N^{7/50}`; A.Set.18).
Its (outer) measure under `initialLaw` is what the theorems bound. -/
noncomputable def badSet {N : ℕ} (Φ : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (T A : ℝ) : Set (Config N) :=
  {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, A * (N : ℝ) ^ (7 / 50 : ℝ) < |logRatio Φ f fin t Z₀|}

end CoulombCutoff
