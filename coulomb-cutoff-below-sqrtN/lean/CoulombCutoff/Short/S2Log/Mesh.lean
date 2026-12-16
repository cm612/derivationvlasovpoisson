module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The mesh argument (Theorem 1, step 5)

Realises step 5 of the proof of rev4 Theorem 1 (node A.S2.12): "test `P` also on a sufficiently
fine polynomial mesh starting at `s` and interpolate from the preceding mesh point to obtain
`sup |P| = o(p)` up to the stop".

Lean form: (i) `abs_le_of_mesh`, a deterministic interpolation lemma for a Lipschitz function
whose derivative is at most `L` wherever it exists; (ii) `sup_P_small_on_mesh`, the union bound
over the mesh `u_m = s + m h`, `h = δ p N^{-κ}`: on the event "initial velocities `≤ N`, not yet
stopped", `sup_{[s,T]} |P| > 2δ p` has `initialLaw` measure at most
`(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`, where the fixed-time smallness `μ_u^{⊗N}(|P| > δ p) ≤ e^{-Ap}`
at the mesh times is the hypothesis `hmesh`, transferred by `eq:transfer` at level `2β`.
The paper does not state the mesh size; the polynomial derivative bound `N^κ` of Proposition 3
(A.S4.23) fixes it.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Interpolation (A.S2.12): if `g` is Lipschitz on `[a,b]`, every derivative of `g` at a point
of `[a,b]` is at most `L`, and `|g| ≤ δ'` on the mesh `a + m h ≤ b`, then
`|g| ≤ δ' + L h` on `[a,b]`. -/
theorem abs_le_of_mesh {g : ℝ → ℝ} {a b h L δ' : ℝ} {K : NNReal} (hh : 0 < h) (hL : 0 ≤ L)
    (hg : LipschitzOnWith K g (Set.Icc a b))
    (hder : ∀ u ∈ Set.Icc a b, ∀ d, HasDerivAt g d u → |d| ≤ L)
    (hmesh : ∀ m : ℕ, a + m * h ≤ b → |g (a + m * h)| ≤ δ') :
    ∀ u ∈ Set.Icc a b, |g u| ≤ δ' + L * h := by
  sorry

/-- rev4 Theorem 1, step 5 (A.S2.12): `sup_{[s,T]} |P| ≤ 2 δ p` up to the stop, except on an
event of `initialLaw`-measure at most `(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`. -/
theorem sup_P_small_on_mesh {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {P : ℝ → Config N → ℝ} {T s β A δ κ h : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hβ : 1 ≤ β)
    (hδ : 0 < δ) (hh : h = δ * pScale N * (N : ℝ) ^ (-κ))
    (hPloc : LocallyLipschitzOn (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
      (fun q : ℝ × Config N => P q.1 q.2))
    (hPder : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
      ∀ d : ℝ, HasDNDerivAt Φ P t Z d → |d| ≤ (N : ℝ) ^ κ)
    (hvel : ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2)
    (hpos : ∀ u ∈ Set.Icc s T, ∀ z, 0 < f u z)
    (hlaw : ∀ u ∈ Set.Icc s T, (initialLaw fin N).map (Φ u) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin u Z)))
    (hmesh : ∀ u ∈ Set.Icc s T,
      Measure.pi (fun _ : Fin N => vlasovMeasure f u) {Z | δ * pScale N < |P u Z|} ≤
        ENNReal.ofReal (Real.exp (-(A * pScale N)))) :
    initialLaw fin N {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        (∀ u ∈ Set.Icc s T, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        ∃ u ∈ Set.Icc s T, 2 * δ * pScale N < |P u (Φ u Z₀)|} ≤
      ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp ((2 * β - A) * pScale N)) := by
  sorry

end CoulombCutoff
