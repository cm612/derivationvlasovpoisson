module

public import CoulombCutoff.Long.S1Intro.Fluct
public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S7Fluct.ShearAux

/-!
# Regularity of the fluctuation fields (rev3 Theorem 4, `𝒵_N ∈ C([0,T], H^{-r})`)

Realises the regularity implicit in rev3 Theorem 4 (`theo:fluct`, L304-320: "`𝒵_N` converges in
law in `C([0,T], H^{-r}(ℝ⁶))`", "`E sup_{0 ≤ t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²`"); node B.1.5, regularity
clause (G4, G5). Statement: `FluctRegularityStatement` (`Long/S1Intro/Fluct.lean`).

Route (informal):
* `fluctFourier f t Z` is continuous in `ξ` and bounded by `2 √N` (`|e^{-i⟨ξ,z⟩}| = 1`,
  `∫ f_t = 1`); `(1 + |ξ|²)^{-r}` is integrable on `ℝ⁶` for `r > 3`, so it is in `L²` of the
  weight;
* `linFluctFourier f b t Z₀` is bounded by `2 √N C` by the `j = 0` bound of `adjoint_bounds` and
  `adjoint_unique` (every `IsAdjointFamily` agrees with the solution of `adjoint_bounds` at
  `s = 0 ∈ (-1, T+1)`), and measurable in `ξ` (continuity of `ξ ↦ b_0^{t, cos⟨ξ,·⟩}(z)` by the
  Duhamel formula along characteristics and dominated convergence);
* `t ↦ 𝒵_N(t)` is continuous: dominated convergence on the Fourier side (the particle paths are
  continuous, `t ↦ ∫ e^{-i⟨ξ, z⟩} f_t dz = ∫ e^{-i⟨ξ, φ_{t,0} z⟩} f_in dz` is continuous by
  Liouville), with the integrable bound `4N (1 + |ξ|²)^{-r}`;
* `Z₀ ↦ 𝒵_N(·)` is continuous into `C([0,T], H^{-r})` (uniform continuity of the flow on
  `[0, T] × K` for compact `K`), hence Borel measurable;
* the supremum is a supremum over rational times of measurable functions (continuity of both
  fields in `t`; `linFluctPath_eq_unshearPath` for `𝒴_N`).

Main declarations: `fluct_regularity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `𝒵̂_N(t)` lies in `L²((1+|ξ|²)^{-r} dξ)`: `|𝒵̂_N(t)(ξ)| ≤ 2 √N` (`|e^{-iξ·z}| = 1`, the Vlasov
measure `f_t dz` has mass `≤ 1`: mass conservation), continuous in `ξ`, and the weight is finite for
`r > 3` (`isFiniteMeasure_hNegWeight`). Risk: low-medium (needs `∫ f_t = 1`, `f_t ≥ 0` from
`IsClassicalVPSolution`). -/
theorem memLp_fluctFourier
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 3 < r)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ)
    {ε C₀ : ℝ} (hε : 0 < ε) {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (Z₀ : Config N) :
    MemLp (fluctFourier f t (Φ t Z₀)) 2 (hNegWeight r) := by
  sorry

/-- `t ↦ 𝒵_N(t)` is continuous into `H^{-r}` (rev3 L319-320; B.1.5 G4): dominated convergence on the
Fourier side with the bound `2 √N`, the particle paths `Φ · Z₀` being continuous (`IsParticleFlow`)
and `t ↦ ∫ e^{-i⟨ξ,z⟩} f_t dz` continuous (Liouville + continuity of the Vlasov flow). Risk:
medium. -/
theorem continuous_fluctElement_time
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 3 < r)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ)
    {ε C₀ : ℝ} (hε : 0 < ε) {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) :
    Continuous (fun t : Set.Icc (0 : ℝ) T => fluctElement r f (t : ℝ) (Φ t Z₀)) := by
  sorry

/-- `Z₀ ↦ 𝒵_N(·) ∈ C([0,T], H^{-r})` is Borel (indeed continuous: uniform continuity of the flow on
`[0,T] × K`, `K` compact, and the bound `2 √N`; B.1.5 G5). Risk: medium-high (continuity of the
particle flow `Φ` in the initial datum, uniformly in `t`; if `IsParticleFlow` only gives
measurability the route must be through measurable selection of the ODE flow). -/
theorem measurable_fluctPath
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 3 < r)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ)
    {ε C₀ : ℝ} (hε : 0 < ε) {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) : Measurable (fluctPath r T f Φ) := by
  sorry

/-- `Z₀ ↦ sup_{t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²` is a.e.-measurable (B.1.5 G5): both fields are
continuous in `t` (`continuous_fluctElement_time`, and `linFluctPath_eq_unshearPath` with
`exists_unshear_clm` for `𝒴_N`) and measurable in `Z₀` for fixed `t`
(`measurable_fluctPath`, `measurable_linFluctElement` in `Shear.lean`), so the supremum is a
supremum over the rationals of `[0,T]` of measurable functions. Risk: medium. -/
theorem aemeasurable_sup_fluct
    {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 3 < r)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ)
    {ε C₀ : ℝ} (hε : 0 < ε) {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) :
    AEMeasurable (fun Z₀ : Config N => ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2))
      (initialLaw fin N) := by
  sorry

/-- **Regularity of the fluctuation fields** (rev3 L304-320; B.1.5, G4, G5): no junk values,
continuity of `t ↦ 𝒵_N(t)`, measurability of the path map and of the supremum in the rate. -/
theorem fluct_regularity : FluctRegularityStatement := by
  intro ω hω T hT r hr W n fin hfin f hf hf0 b hb N ε C₀ hε Kε hK Φ hΦ
  refine ⟨fun Z₀ t ht => ⟨?_, ?_⟩, fun Z₀ => ?_, ?_, ?_⟩
  · exact memLp_fluctFourier hω hT hr hfin hf hf0 hb N hε hK hΦ t ht Z₀
  · exact memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀
  · exact continuous_fluctElement_time hω hT hr hfin hf hf0 hb N hε hK hΦ Z₀
  · exact measurable_fluctPath hω hT hr hfin hf hf0 hb N hε hK hΦ
  · exact aemeasurable_sup_fluct hω hT hr hfin hf hf0 hb N hε hK hΦ

end CoulombCutoff
