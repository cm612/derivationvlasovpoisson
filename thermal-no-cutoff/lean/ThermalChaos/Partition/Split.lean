module
public import ThermalChaos.Partition.Marked

/-! Gate E2b, block P/A.  A1: separation of the Coulomb singularity (TeX L467-483, `eq:split`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- `j(x) = (1/r - 1/q)_+`, `r` the periodic distance, `1/q = N` (TeX L470).  Lean's `1/0 = 0`
makes `j(0) = 0`; the paper's value `+∞` at coinciding points is never used: every statement
below that evaluates `j` assumes pairwise positive distances or integrates against a law with no
atoms. -/
noncomputable def jKernel (g : Geometry) (N : ℕ) (x : Pos) : ℝ :=
  max (1 / distance g x 0 - (q N)⁻¹) 0

/-- `h = H_a - j` extended continuously at the singular set (TeX L470-471).  On `r < q` one has
`H_a - j = 1/q - (|·|⁻¹ * ν_a)(x)`, whence the value at `r = 0`; elsewhere `h = shortGreen - j`
(`shortGreen` is `H_a`, periodised in the torus: `Infra/Green.lean`). -/
noncomputable def hKernel (g : Geometry) (a : ℝ) (N : ℕ) (x : Pos) : ℝ :=
  if distance g x 0 = 0 then (q N)⁻¹ - smoothGreen (.trap 1) a 0
  else shortGreen g a x - jKernel g N x

/-- Pairwise positive periodic distance of an array of positions (no coincidences). -/
def PosDistinct (g : Geometry) {N : ℕ} (X : Fin N → Position g) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < distance g (X i).val (X j).val

/-- `L := B_g`, the centred sum of the smooth part (TeX L476). -/
noncomputable def Lval (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X

/-- `D := B_h`, centred sum of the capped short-range part (TeX L476). -/
noncomputable def Dval (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X

/-- `J := q Σ_{i<j} j(X_i - X_j)` (TeX L476), not centred. -/
noncomputable def Jval (g : Geometry) {N : ℕ} (X : Fin N → Position g) : ℝ :=
  q N * ∑ i, ∑ j ∈ Finset.Ioi i, jKernel g N ((X i).val - (X j).val)

/-- Row sum `q Σ_{j≠i} h(X_i - X_j)` and `R := max_i` of it (TeX L471).  For `N = 0` the
supremum is the junk value `0`; every statement uses `N ≥ 2`. -/
noncomputable def rowSum (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N → Position g)
    (i : Fin N) : ℝ :=
  q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), hKernel g a N ((X i).val - (X j).val)

noncomputable def Rval (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N → Position g) : ℝ :=
  ⨆ i, rowSum g a X i

/-- A1a, kernel properties (TeX L472-475): for `N` large compared with `1/a`,
`0 ≤ h ≤ H_a` off the singular set, `qh ≤ 1`, `h` even, measurable, vanishing for `r ≥ 2a`,
Lipschitz with constant `C q^{-2} = C N²` (constant independent of `a`), and `H_a = h + j`.
Proof route: `green_split` (K2: `0 ≤ shortGreen ≤ 1/r`, support in `r<2a`, `smoothGreen` even and
bounded by `C/a`), `mollifier_facts` (`euclidH`, `nu` radial, nonnegative); on `r < q`,
`h = 1/q - Φ(x)` with `0 ≤ Φ ≤ C/a`, hence `0 ≤ h ≤ 1/q` once `N ≥ C/a`; on `r ≥ q`, `h = shortGreen`
with `|∇ shortGreen| ≤ r^{-2} ≤ N²`; on `r < q`, `|∇Φ| ≤ C/a² ≤ N²`; continuity across `r = q` is
`j(q)=0`.  Torus: only one translate contributes since `2a < 1/8`.
Differences: values at the singular set are fixed explicitly (`hKernel` at `r=0`), and the
inequality `h ≤ H_a` is asserted off the singular set only. -/
theorem split_kernel (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (hKernel g a N) ∧ Measurable (jKernel g N) ∧
      (∀ x, hKernel g a N (-x) = hKernel g a N x) ∧
      (∀ x, 0 ≤ hKernel g a N x ∧ q N * hKernel g a N x ≤ 1) ∧
      (∀ x, 0 ≤ jKernel g N x) ∧
      (∀ x ∉ singularSet g, hKernel g a N x ≤ shortGreen g a x ∧
        shortGreen g a x = hKernel g a N x + jKernel g N x) ∧
      (∀ x, 2*a ≤ distance g x 0 → hKernel g a N x = 0) ∧
      (∀ x y, |hKernel g a N x - hKernel g a N y| ≤ C * (N:ℝ)^2 * ‖x - y‖) := by
  sorry

/-- A1b, `‖j * ρ‖_∞ ≤ C q²` (TeX L478-479): `j ≤ 1/r` on `r ≤ q`, radial integration, bounded
density.  Uniform in `ρ` (only `Cρ` used), in `x` and in `N ≥ 1`. -/
theorem jKernel_potential (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ x : Position g,
        Integrable (fun y : Position g => jKernel g N (x.val - y.val)) (mu g ρ) ∧
        (∫ y, jKernel g N (x.val - y.val) ∂mu g ρ) ≤ C * (q N)^2 := by
  sorry

/-- A1c, `h` is admissible for the one-sided exponential bound of P4 with `b ≤ C a²`,
`v ≤ C a` (TeX L418-419 region, used in L485-504): `KernelData` for the capped kernel. -/
theorem hKernel_data (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
        KernelData (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val))
          (C * a^2) (C * a) := by
  sorry

/-- A1d, `eq:split` (TeX L474-481): `B = L + D + J + O(1)`, with an `O(1)` constant independent of
`a`, `N` and `ρ`; also `J ≥ 0`.  Pairwise distinct positions are assumed (Lean's `green g 0`
is a junk value).
Proof route: `B_correction` (F3) gives `|B - B_G| ≤ C`; `green_split` gives `G = smoothGreen +
shortGreen + c` off the singular set, so by linearity of `centered` (all rows integrable by
`green_split`, `green_bounds`) `B_G = L + B_{shortGreen}`; `split_kernel` gives
`shortGreen = h + j` hence `B_{shortGreen} = D + B_j`; `B_j - J = q Σ_{i<j}(-j_μ(X_i) - j_μ(X_j)
+ ∫ j_μ)` and `jKernel_potential` bounds it by `C N² q³ ≤ C`. -/
theorem split_decomposition (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
        ∀ X : Fin N → Position g, PosDistinct g X →
          |B g ρ X - (Lval g a ρ X + Dval g a ρ X + Jval g X)| ≤ C ∧ 0 ≤ Jval g X := by
  sorry

end ThermalChaos
