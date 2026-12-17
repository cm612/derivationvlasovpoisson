module

public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Infra.Fluct.GaussianProcess

/-!
# The sheared linearised fluctuation `𝒴^♯_N` and undoing the shear (rev3 §7)

Realises the sheared coordinates of the proof of Theorem 4 (rev3 L2254-2259: "Let us work in the
coordinates `S_t(x,v) := (x - tv, v)` to avoid any moment assumption. By Fourier transformation and
density these shears act continuously on `H^{-r}` with uniformly bounded norms on `[0,T]`. Write
`Z^♯(t,ξ), Y^♯(t,ξ)` for the pairings with `φ_{t,ξ}(z) := e^{-iξ·S_t(z)}`") and the last step
("undoing the shear proves the convergence", L2314-2315); node B.7.7, G46.

Lean form. Since `ξ·S_t(z) = ⟨S_tᵀ ξ, z⟩` with `S_tᵀ ξ = (ξ_x, ξ_v - t ξ_x) = vShear (-t) id ξ`,
the pairing of `𝒴_N(t)` with `φ_{t,ξ}` is the Fourier transform of `𝒴_N(t)` at `S_tᵀ ξ`:
* `shearLinFluctFourier f b t Z₀ ξ = Y^♯(t, ξ) = linFluctFourier f b t Z₀ (vShear (-t) id ξ)`;
* `shearLinFluctElement r f b t Z₀ : HNeg r`, the sheared field `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)`
  (junk value `0` off `L²`), and `shearLinFluctPath`, its path in `C([0,T], H^{-r})` (junk value
  `0` if not continuous);
* `hNegVShear r h u`: `û ↦ û ∘ vShear h id` on `HNeg r` (junk value `0` off `L²`), i.e. the
  push-forward by `S_{-h}`; `hNegVShear r t` undoes the shear at time `t`;
* `unshearPath r T x = (t ↦ hNegVShear r t (x t))` on `C([0,T], H^{-r})` (junk value `0` if not
  continuous).
Claims:
* `hNegVShear_clm`: `hNegVShear r h` is a bounded operator of norm `≤ (1 + |h|)^r` (`r ≥ 0`;
  the operator of `shear_continuous_on_HNeg`, B.I7.1);
* `exists_unshear_clm`: `unshearPath r T` is a continuous linear map on `C([0,T], H^{-r})` (uniform
  bounds and strong continuity of `h ↦ hNegVShear r h` on the compact set `x([0,T])`);
* `linFluctElement_eq_hNegVShear`: `𝒴_N(t) = hNegVShear r t 𝒴^♯_N(t)` and
  `𝒴^♯_N(t) = hNegVShear r (-t) 𝒴_N(t)` (for `r > 3` both Fourier transforms are bounded, hence in
  `L²((1+|ξ|²)^{-r})`);
* (in `Convergence.lean`, where `linFluctPath` is defined) `linFluctPath_eq_unshearPath`;
* `measurable_linFluctElement`, `measurable_shearLinFluctPath`: the fields are measurable (indeed
  continuous) functions of the initial sample.

Differs from the paper: the paper's `Y^♯` is written through pairings; here it is an element of
`HNeg r` given by its Fourier transform, as `𝒴_N` in B.1.13. The `σ`-algebra of
`C([0,T], H^{-r})` is the Borel one (A.S5.11), registered here as a `BorelSpace`.

Main declarations: `shearLinFluctFourier`, `shearLinFluctElement`, `shearLinFluctPath`,
`hNegVShear`, `unshearPath`, `hNegVShear_clm`, `exists_unshear_clm`,
`linFluctElement_eq_hNegVShear`, `measurable_linFluctElement`,
`measurable_shearLinFluctPath`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Borel `σ`-algebra of `C([0,T], H^{-r})` (A.S5.11) is a `BorelSpace` (B.7.7). -/
instance hNegPathBorelSpace (r T : ℝ) : BorelSpace C(Set.Icc (0 : ℝ) T, HNeg r) := ⟨rfl⟩

/-- `Y^♯(t, ξ) = ⟨𝒴_N(t), e^{-iξ·S_t(·)}⟩ = 𝒴̂_N(t)(S_tᵀ ξ)`, `S_tᵀ ξ = (ξ_x, ξ_v - t ξ_x)`
(rev3 L2254-2259; B.7.7). -/
noncomputable def shearLinFluctFourier (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z₀ : Config N) (ξ : Phase) : ℂ :=
  linFluctFourier f b t Z₀ (vShear (-t) id ξ)

/-- The sheared field `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)` in `H^{-r}` (rev3 L2254-2259; B.7.7), junk value
`0` if its Fourier transform is not in `L²((1 + |ξ|²)^{-r} dξ)`. -/
noncomputable def shearLinFluctElement (r : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z₀ : Config N) : HNeg r :=
  open scoped Classical in
  if h : MemLp (shearLinFluctFourier f b t Z₀) 2 (hNegWeight r) then h.toLp _ else 0

/-- The path `t ↦ 𝒴^♯_N(t)` in `C([0,T], H^{-r})` (B.7.7; junk value `0` if not continuous). -/
noncomputable def shearLinFluctPath (r T : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) {N : ℕ} (Z₀ : Config N) :
    C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => shearLinFluctElement r f b (t : ℝ) Z₀) then
    ⟨_, h⟩ else 0

/-- The shear on `H^{-r}` on the Fourier side, `û ↦ û ∘ vShear h id`,
`(ξ_x, ξ_v) ↦ (ξ_x, ξ_v + h ξ_x)`: the push-forward by `S_{-h}` (rev3 L2254-2257; B.7.7), junk
value `0` off `L²`. -/
noncomputable def hNegVShear (r h : ℝ) (u : HNeg r) : HNeg r :=
  open scoped Classical in
  if hu : MemLp (fun ξ => (u : Phase → ℂ) (vShear h id ξ)) 2 (hNegWeight r) then hu.toLp _
  else 0

/-- Undoing the shear on paths, `x ↦ (t ↦ (S_t^{-1})_# x(t))` (rev3 L2314-2315; B.7.7), junk value
`0` if the result is not continuous. -/
noncomputable def unshearPath (r T : ℝ) (x : C(Set.Icc (0 : ℝ) T, HNeg r)) :
    C(Set.Icc (0 : ℝ) T, HNeg r) :=
  open scoped Classical in
  if h : Continuous (fun t : Set.Icc (0 : ℝ) T => hNegVShear r (t : ℝ) (x t)) then ⟨_, h⟩ else 0

/-- rev3 L2255-2257 (B.7.7, B.I7.1): the shear is a bounded operator on `H^{-r}`, `r ≥ 0`, of
norm at most `(1 + |h|)^r`. -/
theorem hNegVShear_clm {r : ℝ} (hr : 0 ≤ r) (h : ℝ) :
    ∃ V : HNeg r →L[ℂ] HNeg r, (∀ u : HNeg r, V u = hNegVShear r h u) ∧ ‖V‖ ≤ (1 + |h|) ^ r := by
  sorry

/-- rev3 L2314-2315 ("undoing the shear"; B.7.7, G46): undoing the shear is a continuous linear
map on `C([0,T], H^{-r})`, `r ≥ 0`. -/
theorem exists_unshear_clm {r : ℝ} (hr : 0 ≤ r) (T : ℝ) :
    ∃ U : C(Set.Icc (0 : ℝ) T, HNeg r) →L[ℝ] C(Set.Icc (0 : ℝ) T, HNeg r),
      ∀ x, U x = unshearPath r T x := by
  sorry

/-- rev3 L2254-2259 (B.7.7, G46): `𝒴_N(t) = (S_t^{-1})_# 𝒴^♯_N(t)` and `𝒴^♯_N(t) = (S_t)_# 𝒴_N(t)`
in `H^{-r}`, `r > 3`. -/
theorem linFluctElement_eq_hNegVShear {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ}
    (Z₀ : Config N) :
    linFluctElement r f b t Z₀ = hNegVShear r t (shearLinFluctElement r f b t Z₀) ∧
      shearLinFluctElement r f b t Z₀ = hNegVShear r (-t) (linFluctElement r f b t Z₀) := by
  sorry

/-- The field `𝒴_N(t)` is a measurable function of the initial sample (B.7.7; it is continuous,
the adjoint solutions being bounded uniformly in the frequency), `r > 3`. -/
theorem measurable_linFluctElement {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    Measurable (fun Z₀ : Config N => linFluctElement r f b t Z₀) := by
  sorry

/-- The sheared path `t ↦ 𝒴^♯_N(t)` is a measurable function of the initial sample with values in
`C([0,T], H^{-r})` (Borel), `r > 3` (B.7.7). -/
theorem measurable_shearLinFluctPath {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    Measurable (fun Z₀ : Config N => shearLinFluctPath r T f b Z₀) := by
  sorry

end CoulombCutoff
