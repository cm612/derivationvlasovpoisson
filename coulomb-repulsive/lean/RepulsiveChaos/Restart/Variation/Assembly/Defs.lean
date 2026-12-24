module
public import RepulsiveChaos.Restart.Rest.Coefficient.Uniform
public import RepulsiveChaos.Restart.Repeated.Assembly
public import RepulsiveChaos.Restart.Shells
public import RepulsiveChaos.Restart.Shell.Taylor.GramAssembly
public import RepulsiveChaos.Restart.Variation.PositiveTail

/-! Definitions for the proof of `shell_variation_test` (plan: `VariationAssemblySplit.lean`). -/

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Class `I_κ = {i | κ i = true}` of the colouring `κ` (the marks of the first class). -/
def colourT {N : ℕ} (κ : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter (fun i => κ i = true)

/-- Class `J_κ = {j | κ j = false}`. -/
def colourF {N : ℕ} (κ : Fin N → Bool) : Finset (Fin N) := Finset.univ.filter (fun j => κ j = false)

/-- The vector `c` of VT5 for the colouring `κ`: first component of the coefficient with sources in `I_κ`, zero outside `I_κ`
(so that it depends on `Z|_{I_κ}` only, as VT5 demands for all `i`). -/
noncomputable def classCoef {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) : Phase :=
  if κ i = true then (coefficient δ σ back ell bound f φ a b Z (colourT κ) i).1 else 0

/-- The weight of VT6 for the colouring `κ`: `K₀ ‖coefficient‖/ell` (flag included in the norm) for `i ∈ I_κ`, zero outside. -/
noncomputable def classWeight {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b K₀ : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) : ℝ :=
  if κ i = true then K₀*‖coefficient δ σ back ell bound f φ a b Z (colourT κ) i‖/ell else 0

/-- The clamped Taylor cost: monotone and nonnegative on all of `ℝ`, equal to `shellTaylorCost … w` for `w ≥ 0`. -/
noncomputable def costClamp (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (ball : ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) (s : ℝ) : ℝ :=
  shellTaylorCost δ N late sh ball φ t z z' (max s 0)

/-- The VT5 bad event for the colouring `κ` and the list `S` (`c` is the vector of the first class). -/
def sigEvent {N : ℕ} (δ γ η : ℝ) (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (c : Config N → Fin N → Phase) (κ : Fin N → Bool) (S : Finset (Fin N)) : Set (Config N) :=
  {Z | (∀ j ∈ colourF κ ∩ S, |∑ i ∈ colourT κ ∩ S, g (Z i) (Z j) (c Z i)| ≤ spacingD N*(N:ℝ)^(-γ)) ∧
    (∑ i ∈ colourT κ ∩ S, ‖c Z i‖^2*∑ i' ∈ colourT κ ∩ S, gradGram N μ g (Z i) (Z i')) ≤
      (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
    spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
      |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, g (Z i) (Z j) (c Z i)|}

/-- The VT6 bad event for the colouring `κ` and the list `S` (`wt` is the weight of the first class). -/
def posEvent {N : ℕ} (δ γ η : ℝ) (μ : Measure Phase) (M' : Phase → Phase → ℝ → ℝ)
    (wt : Config N → Fin N → ℝ) (κ : Fin N → Bool) (S : Finset (Fin N)) : Set (Config N) :=
  {Z | (∀ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, M' (Z i) (Z j) (wt Z i) ≤ spacingD N*(N:ℝ)^(-γ)) ∧
    (∑ i ∈ colourT κ ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
    spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤ ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, M' (Z i) (Z j) (wt Z i)}

/-- Standing data of VT11 at fixed `(N, f, φ, a, b, back, late, sh)` (blueprint abbreviation). -/
structure VTSetting (δ σ T pad Cdata cdata Csh : ℝ) (tuning : StepTuning) (N : ℕ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (sh : RestartShell) : Prop where
  shell : ShellSetting δ σ T pad Cdata cdata Csh N f φ b sh
  ha : a ∈ Icc 0 T
  hb : b ∈ Icc a T
  hlen : b-a ≤ stepLength tuning N

/-- (VA3) The numeric profile: everything the deterministic part of VT11 needs, with `Λ := Cb L^Kb` standing for the log-power constants of the retained lists.
`Bg` = constant of ST9 (`‖g‖ ≤ Bg (U/ell) I`), `Bm` = constant of ST5 (`M ≤ Bm U w I`, `∫ M ≤ Bm U w² m/N`), `Cgg` = sup constant of GG (`‖g‖ ≤ Cgg U/ell`), `BI` = bound `I ≤ BI` (ST2),
`B` = clip constant of CU (`bound = B D²`), `C₁` the constant of the statement, `γ₀ = δ/24`, `γf` the final gain, `η₅, η₆` those of VT5, VT6.  `ell, U, m, σ'` are those of a valid shell (`σ' = lagEnd`). -/
def NumProfile (δ : ℝ) (N : ℕ) (U ell m σ' Bg Bm Cgg BI B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ : ℝ) : Prop :=
  let L := logScale N
  let p := likelihoodScale δ N
  let D := spacingD N
  let Λ := Cb*L^Kb
  -- premise 1 of VT5 and VT6 (sup), `I:cap`
  Bg*(U/ell)*(Λ*(ell+p*D^2))*(Λ*(1+m)) ≤ D*(N:ℝ)^(-γ₀) ∧
  Bm*U*(4*C₁*(Λ*(ell+p*D^2))/ell)*(Λ*(1+m)) ≤ D*(N:ℝ)^(-γ₀) ∧
  -- premise 2 of VT5 (variance) and of VT6 (mean)
  (Λ*D)*(Λ*(coreM δ N*σ'^3+σ'^4)) ≤ (N:ℝ)^((1/6-δ/8)-γ₀)*D^2 ∧
  Bm*U*m*(4*C₁/ell)^2*(Λ*D) ≤ (N:ℝ)^((1/6-δ/8)-γ₀)*D ∧
  -- the repeated source (VT10 bound times the pointwise constants)
  (Bg+2*C₁*Bm)*(Λ*((spacingD N*σ'^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
      p*(U/ell*(1+m)*(ell+B*D^2)))) ≤ p*D*(N:ℝ)^(-δ/24) ∧
  -- crude bounds of the exceptional colourings
  (N:ℝ)^3*(Cgg*(U/ell))*(ell+2*(B*D^2)) ≤ (N:ℝ)^5 ∧
  (N:ℝ)^2*(Bm*U*(4*C₁*((N:ℝ)*(ell+2*(B*D^2)))/ell)*BI) ≤ (N:ℝ)^10 ∧
  -- the final gain
  8*(p*D*(N:ℝ)^(-η₅))+8*(2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^5)+p*D*(N:ℝ)^(-δ/24) ≤ p*D*(N:ℝ)^(-γf) ∧
  8*(p*D*(N:ℝ)^(-η₆))+8*(2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^10)+p*D*(N:ℝ)^(-δ/24) ≤ p*D*(N:ℝ)^(-γf)

/-- The pointwise facts on the shell objects (all from the library, section B and `shell_gradient_gram`, ST2, ST5, `shellVisit_symm`), with `I = shellVisit … ball`, `M' = costClamp … ball`.
`Cgg` is the sup constant of `shell_gradient_gram`, `Bg` that of VB1, `Bm` that of VB6, `BI` the bound `I ≤ BI` of ST2. -/
structure VTShellFacts (δ : ℝ) (N : ℕ) (late : Bool) (sh : RestartShell) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (b ball Bg Bm Cgg BI : ℝ) : Prop where
  g_meas : Measurable (Function.uncurry (shellGradient δ N late sh f φ b))
  g_cen : ∀ z, (∫ z', shellGradient δ N late sh f φ b z z' ∂markLaw f b) = 0
  g_sup : ∀ z z', ‖shellGradient δ N late sh f φ b z z'‖ ≤ Cgg*(shellU δ N sh.r/shellEll δ N late sh.r)
  g_vis : ∀ z z', ‖shellGradient δ N late sh f φ b z z'‖ ≤
    Bg*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b z z'
  I_nn : ∀ z z', 0 ≤ shellVisit δ N late sh.r ball φ b z z'
  I_bd : ∀ z z', shellVisit δ N late sh.r ball φ b z z' ≤ BI
  I_symm : ∀ z z', shellVisit δ N late sh.r ball φ b z z' = shellVisit δ N late sh.r ball φ b z' z
  M_meas : Measurable (fun q : Phase × Phase × ℝ => costClamp δ N late sh ball φ b q.1 q.2.1 q.2.2)
  M_mono : ∀ z z', Monotone (costClamp δ N late sh ball φ b z z')
  M_nn : ∀ z z' s, 0 ≤ costClamp δ N late sh ball φ b z z' s
  M_lin : ∀ z z' (s : ℝ), 0 ≤ s → costClamp δ N late sh ball φ b z z' s ≤
    Bm*shellU δ N sh.r*s*shellVisit δ N late sh.r ball φ b z z'
  M_int : ∀ (z : Phase) (s : ℝ), Integrable (fun z' => costClamp δ N late sh ball φ b z z' s) (markLaw f b)
  M_mean : ∀ (z : Phase) (s : ℝ), 0 ≤ s → (∫ z', costClamp δ N late sh ball φ b z z' s ∂markLaw f b) ≤
    Bm*shellU δ N sh.r*s^2*shellMass δ N late sh.r/N

/-- The part of the profile at one array which does not depend on the colourings (from `clipped_coefficient_uniform`, VT1, VT2, VT10).  Everything is stated for the list `S₀`, `ball` is the large ball `ball'`.
`Λ = Cb L^Kb`.  `coef` holds for every class `J` whose event `GJ J` holds (`clipped_coefficient_uniform`: the retained list `S Z` is common to all classes, `S₀ ⊆ S Z`; sums over `S₀ ⊆ S Z` are smaller). -/
structure VTBase (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B Cb : ℝ) (Kb : ℕ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N)) : Prop where
  card : ((N-S₀.card:ℕ):ℝ) ≤ Cb*logScale N^Kb*likelihoodScale δ N
  rows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), shellVisit δ N late sh.r ball φ b (Z i) (Z j)) ≤
    Cb*logScale N^Kb*(1+shellMass δ N late sh.r)
  gram : ∀ i ∈ S₀, (∑ j ∈ S₀, gradGram N (markLaw f b) (shellGradient δ N late sh f φ b) (Z i) (Z j)) ≤
    Cb*logScale N^Kb*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4)
  coef : ∀ J : Finset (Fin N), Z ∈ GJ J →
    (∀ i ∈ S₀, ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z J i‖ ≤
      Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2)) ∧
    (∑ i ∈ S₀, ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z J i‖^2) ≤
      Cb*logScale N^Kb*spacingD N
  rep : (∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*
        ‖clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z j))‖) ≤
    Cb*logScale N^Kb*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
      likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2)))

set_option maxRecDepth 10000 in
/-- The profile at one array `Z`: `VTBase` plus the two colour statements, for the concrete objects `g = shellGradient`, `M' = costClamp … ball'`, `c_κ = classCoef`, `w_κ = classWeight (4 C₁)`, confidence/gain `γ₀`, `η₅, η₆`, budget `Bud`. -/
structure VTProfile (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ η₅ η₆ Bud : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N)) : Prop where
  base : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀
  gj : ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) < (N:ℝ)^(-100:ℤ)*2^N
  cols : ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Bud →
    ((Finset.univ.filter (fun κ : Fin N → Bool =>
      Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
          (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
      Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
          (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)).card : ℝ) <
      (N:ℝ)^(-100:ℤ)*2^N

end RepulsiveChaos.VariationAssembly
