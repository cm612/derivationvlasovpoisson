module

public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Limit.Kernel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Position-law input, force cutoffs and finite thinning definitions
from the VPFP endgame blueprint. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set
open scoped ENNReal
open VPFPChaos.Hierarchy (rd Qf)

/-- The wrapped position law `ρ_t` of the solution (a probability measure on `ℝ³`, carried by the cell, with density `r ∈ L^p`, `p = 256`; `‖r‖_1 = 1`). -/
structure PosLaw (G : Geometry) (ρ : Measure Pos) (Cρ : ℝ) : Prop where
  cell : ρ G.cellᶜ = 0
  dens : ∃ r : Pos → ℝ, Measurable r ∧ (∀ x, 0 ≤ r x) ∧
    ρ = volume.withDensity (fun x => ENNReal.ofReal (r x)) ∧
    eLpNorm r 256 (volume.restrict G.cell) ≤ ENNReal.ofReal Cρ

variable (I : Interaction)

/-- `K_{b,D} = K 1_{b ≤ |x| < D}` (paper L819), with the distance to the lattice on the torus. -/
noncomputable def KbD (b D : ℝ) (x : Pos) : Pos := if b ≤ dper I.geom x ∧ dper I.geom x < D then I.K x else 0

/-- `K_D = K 1_{|x| ≥ D}`, value `0` at the lattice. -/
noncomputable def KD (D : ℝ) (x : Pos) : Pos := if D ≤ dper I.geom x then I.K x else 0

/-- `K_D ∗ ρ`, the field of the far part (`h` in the paper). -/
noncomputable def hD (D : ℝ) (ρ : Measure Pos) (x : Pos) : Pos := ∫ y, KD I D (x - y) ∂ρ

open Classical in
/-- `𝒴_i = 0` off `J`, and for `i ∈ J`: `𝒴_i = (1/N) ∑_{j ∈ J∖{i}} [K_D(x_i - x_j) - h(x_i)]` (paper L843-848). `J` is the set `I` of active labels, `x = X̃(t)`. -/
noncomputable def Yvec (N : ℕ) (D : ℝ) (h : Pos → Pos) (x : Fin N → Pos) (J : Finset (Fin N)) (i : Fin N) : Pos :=
  if i ∈ J then (N : ℝ)⁻¹ • ∑ j ∈ J.erase i, (KD I D (x i - x j) - h (x i)) else 0

/-- The random partition of the labels: `0 ↦ S_1` (probability `1/4`), `1 ↦ S_2` (`1/4`), `2 ↦` neither (`1/2`) (paper L856). -/
noncomputable def assignLaw : Measure (Fin 3) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

/-- `(a_i)_{i<N}` independent with law `assignLaw`. -/
noncomputable def thinLaw (N : ℕ) : Measure (Fin N → Fin 3) := Measure.pi fun _ => assignLaw

/-- `𝖬_ij = (1/N) 1_{i ∈ S_1, j ∈ S_2} [K_D(x_i - x_j) - K_D(x_i - x'_j)]` (paper L858). -/
noncomputable def Mmat (N : ℕ) (D : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) (i j : Fin N) : Pos :=
  if a i = 0 ∧ a j = 1 then (N : ℝ)⁻¹ • (KD I D (x i - x j) - KD I D (x i - x' j)) else 0

/-- `(𝖬 1)_i = ∑_j 𝖬_ij`. -/
noncomputable def Mone (N : ℕ) (D : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) (i : Fin N) : Pos :=
  ∑ j, Mmat I N D x x' a i j

/-- The event `𝒢`: row and column sums of `|𝖬_ij|` at most `C_A`. -/
def GoodM (N : ℕ) (D CA : ℝ) (x x' : Fin N → Pos) (a : Fin N → Fin 3) : Prop :=
  (∀ i, ∑ j, ‖Mmat I N D x x' a i j‖ ≤ CA) ∧ (∀ j, ∑ i, ‖Mmat I N D x x' a i j‖ ≤ CA)

open Classical in
/-- `𝒱(x) = log E_* exp(q 1_𝒢 |𝖬 1|²)`, `E_*` the average over `x' ∼ ρ^{⊗N}` and the partition (paper L860-862). -/
noncomputable def Vfun (N : ℕ) (D q CA : ℝ) (ρ : Measure Pos) (x : Fin N → Pos) : ℝ :=
  Real.log (∫ y : (Fin N → Pos) × (Fin N → Fin 3),
    Real.exp (q * (if GoodM I N D CA x y.1 y.2 then 1 else 0) * ∑ i, ‖Mone I N D x y.1 y.2 i‖ ^ 2)
    ∂((Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)))

/-- `Q_i` for positions only: `N^{-1} ∑_j Q(r_ij)`. -/
noncomputable def QiP (G : Geometry) (N : ℕ) (x : Fin N → Pos) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, Qf N (rd G (x i) (x j))


end VPFPChaos
