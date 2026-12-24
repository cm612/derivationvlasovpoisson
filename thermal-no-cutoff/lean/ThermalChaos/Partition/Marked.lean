module
public import ThermalChaos.Infra.OneSided

/-! Gate E2b, block P.  Product laws with prescribed marks and rem:fixed (P6). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- Positions of a phase configuration. -/
def configPos {g : Geometry} {N : ℕ} (Z : Config g N) : Fin N → Position g := fun i => (Z i).1

/-- Law of `N` positions of which the first `k` coordinates are prescribed to the values
`x 0, ..., x (k-1)` and the remaining ones are i.i.d. `mu`.  Explicit product integrals replace
conditional expectations given `X_1,...,X_k` (AUDIT E16).  Entries `x i` with `k ≤ i` are unused. -/
noncomputable def markedLaw (g : Geometry) (ρ : Position g → ℝ) (k : ℕ) {N : ℕ}
    (x : Fin N → Position g) : Measure (Fin N → Position g) :=
  Measure.pi fun i => if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ

/-- The prescribed positions (first `k` indices) are pairwise distinct in the periodic metric.
Needed wherever the Coulomb kernel itself is evaluated on two prescribed marks. -/
def MarksDistinct (g : Geometry) (k : ℕ) {N : ℕ} (x : Fin N → Position g) : Prop :=
  ∀ i j : Fin N, i ≠ j → (i : ℕ) < k → (j : ℕ) < k →
    0 < distance g (x i).val (x j).val

/-- Basic facts on `markedLaw`: probability measure; no mark gives the product law; positions
marginal of the initial law is the product law of `mu` (used to read position-only statements
under `initialLaw`). -/
theorem markedLaw_facts (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (β : ℝ) (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (k : ℕ) (x : Fin N → Position g) :
    IsProbabilityMeasure (markedLaw g ρ k x) ∧
    markedLaw g ρ 0 x = Measure.pi (fun _ : Fin N => mu g ρ) ∧
    (initialLaw g β ρ N).map (fun Z i => (Z i).1) = Measure.pi (fun _ : Fin N => mu g ρ) := by
  sorry

/-- P6, `rem:fixed` (TeX L414-421).  Fixed `s ≥ 0`, fixed number `k` of prescribed *distinct*
positions (AUDIT E01): the upper bound on `E exp(-s B_G)` stays uniform in `N`, in the marks and
in `rho`, with constant depending on `(Cρ, geometry, s, k)`.  `B_G` is the full centred sum on the
`N` positions, the first `k` being the marks.
Proof route: `green_split` (K2) with a fixed `a=a(s)`; `smooth_B_lower` (K3) for the smooth part
(`-C/a`, retained in full); delete from `Bkernel` of `shortGreen` the terms containing a mark:
each is `≥ -2 b q` (`centered_facts`), at most `kN` terms, total `≥ -2kb`; apply
`one_sided_exponential` with `n=N-k` to the remaining kernel (`KernelData` of `shortGreen`, `b ≤ Ca²`,
`v ≤ Ca`) as in `partition_estimate`; marks' own terms in `Bkernel` are bounded below because
`green ≥ -C` (`green_bounds`).
Differences from the paper: only distinct prescribed marks (ORDERS E1/E2a, AUDIT E01); constant
may depend on `s` (the paper says "for fixed s"); stated as an `ℝ≥0∞` integral so non-integrability
cannot be hidden. -/
theorem fixed_marks_partition (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal C := by
  sorry

end ThermalChaos
