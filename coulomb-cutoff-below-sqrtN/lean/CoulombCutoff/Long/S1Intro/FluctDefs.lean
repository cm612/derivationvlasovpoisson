module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Short.S5Consequences.CountLimit
public import CoulombCutoff.Infra.Fluct.Sobolev
public import CoulombCutoff.Setting.Data

/-!
# Objects of rev3 §1.3-1.4: encounter count, adjoint solutions, `𝒵_N`, `𝒴_N`

Realises the inline definitions of rev3 used by Theorems 3 and 4: the encounter count `C_I`
(L263-264), the adjoint linearised equation `eq:adjoint` and its solutions `b_s^{t,φ}`
(L291-301), the fluctuation field `𝒵_N(t)` and the linearised fluctuation `𝒴_N(t)` defined by
duality from the same sample (L302-311); node B.1.13.

Reused from Stage A (not second versions):
* `encounterCount` (A.S5.8) is hard-wired to `ε = N^{-51/100}`; the rev3 count is
  `pairEncounterCount Φ ε I`, with `encounterCount Φ I = pairEncounterCount Φ (shortCutoff N) I`
  definitionally (`encounterCount_eq_pairEncounterCount`);
* `𝒵_N(t)` is `fluctElement r f t (Φ t Z₀) : HNeg r` (Fourier transform `fluctFourier`), and
  `⟨𝒵_N(s), φ⟩` is `fluctPairing f φ s` (A.S5.10-11);
* the adjoint equation and its solutions are `IsAdjointSolution ω f T t φ b` (on the window
  `(-1, T+1)`, terminal datum `b_t = φ`) and `AdjointC2b T Λ b` (`C²_b` bounds on `[-1, T+1]`)
  (A.S5.9); `IsC2Bounded Λ φ` is the `C²_b` ball.

New here:
* `IsAdjointFamily ω f T b`: `b t φ = b^{t,φ}` solves `eq:adjoint` with final datum `φ` at
  `t`, with `C²_b` bounds, for every `t ∈ [0, T]` and every `φ ∈ C²_b(ℝ⁶)` (L291-296; the
  paper's solution operator: "denote by `b_s = b_s^{t,φ}` its solution with final datum `φ`");
* `linFluctPairing f b t φ Z₀ = ⟨𝒴_N(t), φ⟩ := ⟨𝒵_N(0), b_0^{t,φ}⟩` (L309-310);
* `linFluctFourier`, `linFluctElement`: `𝒴_N(t)` as an element of `HNeg r`, through its Fourier
  transform `ξ ↦ ⟨𝒴_N(t), e^{-i⟨ξ,·⟩}⟩ = ⟨𝒵_N(0), b_0^{t,cos⟨ξ,·⟩}⟩ - i ⟨𝒵_N(0), b_0^{t,sin⟨ξ,·⟩}⟩`
  (the equation is real-linear; `cos⟨ξ,·⟩, sin⟨ξ,·⟩ ∈ C²_b`), junk value `0` if not in `L²`
  (it is, for `r > 3`).

Differs from the paper: the solution operator is a hypothesis (`IsAdjointFamily`), not a
`choose`; existence is the paper's claim L2189-2205 (A.S5.9 for rev4 data), uniqueness (also
claimed there) makes every such family agree on `C²_b` data, which is what makes
`ξ ↦ b_0^{t,cos⟨ξ,·⟩}` measurable. The consistency of `linFluctElement` with the duality
definition is `hNegPairing_linFluctElement` (stated, `sorry`).

Main declarations: `pairEncounterCount`, `encounterCount_eq_pairEncounterCount`,
`IsAdjointFamily`, `cosTest`, `sinTest`, `linFluctPairing`, `linFluctFourier`,
`linFluctElement`, `linFluctFourier_zero`, `hNegPairing_linFluctElement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev3 `C_I` (L263-264; B.1.13): the number of unordered pairs `{i, j}` (written `i < j`) with
`|X_i(t) - X_j(t)| ≤ ε` for some `t ∈ I`, along the flow `Φ` started at `Z₀`. -/
noncomputable def pairEncounterCount {N : ℕ} (Φ : ℝ → Config N → Config N) (ε : ℝ) (I : Set ℝ)
    (Z₀ : Config N) : ℕ :=
  Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧ ∃ t ∈ I, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ ε}

/-- The rev4 count `encounterCount` (A.S5.8) is the rev3 count `C_I` at `ε = N^{-51/100}`
(bookkeeping; B.1.13). -/
theorem encounterCount_eq_pairEncounterCount {N : ℕ} (Φ : ℝ → Config N → Config N) (I : Set ℝ)
    (Z₀ : Config N) : encounterCount Φ I Z₀ = pairEncounterCount Φ (shortCutoff N) I Z₀ :=
  rfl

/-- The solution operator of rev3 `eq:adjoint` (L291-301; B.1.13): for every `t ∈ [0, T]` and
every `φ ∈ C²_b(ℝ⁶)`, `b t φ = (s ↦ b_s^{t,φ})` solves
`∂_s b + v·∇_x b + E_s·∇_v b = -𝓛_s b`, `b_t = φ`, on `(-1, T+1)` (`IsAdjointSolution`), and is
bounded in `C²_b` on `[-1, T+1]` (`AdjointC2b`), as solved in §7 (L2189-2205). -/
def IsAdjointFamily (ω : ℝ) (f : ℝ → Phase → ℝ) (T : ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ φ) →
    IsAdjointSolution ω f T t φ (b t φ) ∧ ∃ Λ : ℝ, AdjointC2b T Λ (b t φ)

/-- The test function `z ↦ cos⟨ξ, z⟩`, real part of `phaseChar ξ` (B.1.13). -/
noncomputable def cosTest (ξ : Phase) (z : Phase) : ℝ := Real.cos (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2)

/-- The test function `z ↦ sin⟨ξ, z⟩`, minus the imaginary part of `phaseChar ξ` (B.1.13). -/
noncomputable def sinTest (ξ : Phase) (z : Phase) : ℝ := Real.sin (inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2)

/-- rev3 L309-310 (B.1.13): `⟨𝒴_N(t), φ⟩ := ⟨𝒵_N(0), b_0^{t,φ}⟩
= N^{-1/2} ∑_i (b_0^{t,φ}(Z_i(0)) - ∫ b_0^{t,φ} f_0 dz)`, `Z₀` the initial configuration. -/
noncomputable def linFluctPairing (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ)
    (t : ℝ) (φ : Phase → ℝ) {N : ℕ} (Z₀ : Config N) : ℝ :=
  fluctPairing f (b t φ 0) 0 Z₀

/-- The Fourier transform of `𝒴_N(t)` (B.1.13):
`ξ ↦ ⟨𝒴_N(t), cos⟨ξ,·⟩⟩ - i ⟨𝒴_N(t), sin⟨ξ,·⟩⟩ = ⟨𝒴_N(t), e^{-i⟨ξ,·⟩}⟩` (convention of
`fluctFourier`). -/
noncomputable def linFluctFourier (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ)
    (t : ℝ) {N : ℕ} (Z₀ : Config N) (ξ : Phase) : ℂ :=
  (linFluctPairing f b t (cosTest ξ) Z₀ : ℂ) - Complex.I * (linFluctPairing f b t (sinTest ξ) Z₀ : ℂ)

/-- `𝒴_N(t)` as an element of `H^{-r}(ℝ⁶)` (`HNeg r`; rev3 L309-310, B.1.13), junk value `0` if
`linFluctFourier` is not in `L²((1 + |ξ|²)^{-r} dξ)` (it is, for `r > 3`). -/
noncomputable def linFluctElement (r : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z₀ : Config N) : HNeg r :=
  open scoped Classical in
  if h : MemLp (linFluctFourier f b t Z₀) 2 (hNegWeight r) then h.toLp _ else 0

/-- Sanity check of the definitions (B.1.13): `𝒴_N(0) = 𝒵_N(0)` on the Fourier side, since
`b_0^{0,φ} = φ`. -/
theorem linFluctFourier_zero {ω T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase → ℝ}
    (hf : Integrable (f 0)) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) (ξ : Phase) :
    linFluctFourier f b 0 Z₀ ξ = fluctFourier f 0 Z₀ ξ := by
  sorry

/-- rev3 L302-310 ("We define the latter by duality"; B.1.13): `linFluctElement` represents
`𝒴_N(t)`, i.e. its pairing with a smooth compactly supported real test function `φ` is
`⟨𝒴_N(t), φ⟩ = ⟨𝒵_N(0), b_0^{t,φ}⟩`, for `r > 3`, `t ∈ [0, T]`, a long datum and its classical
solution (linearity and uniqueness of the adjoint solutions, Fourier inversion). -/
theorem hNegPairing_linFluctElement {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) {N : ℕ}
    (Z₀ : Config N) :
    hNegPairing r (linFluctElement r f b t Z₀) φ = linFluctPairing f b t φ Z₀ := by
  sorry

end CoulombCutoff
