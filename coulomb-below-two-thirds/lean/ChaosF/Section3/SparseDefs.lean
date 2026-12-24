module

public import ChaosF.Setting.Scales
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Part F, Section 3: objects of the sparse estimate of the force integral (Lemma `ad:lemma`, L790-925; nodes F-G2 to F-G5) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace Sparse

/-- `F_ij = q |K_ε(X_i - X_j)|` for the configuration `Z`. -/
noncomputable def pairF {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  charge N * ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖

/-- The interior equations of motion of the labels `A` on `[t₁,t₂]` with exterior accelerations `f` (L795-804).  In the applications `γ` is a physical
trajectory and `f i` the acceleration by the particles outside `A`, a continuous function of the time. -/
structure IsSystem {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (t₁ t₂ : ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) : Prop where
  distinct : ∀ t ∈ Icc t₁ t₂, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (γ t i).1 ≠ (γ t j).1
  position : ∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (fun u => (γ u i).1) (γ t i).2 (Icc t₁ t₂) t
  velocity : ∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt (fun u => (γ u i).2)
    (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ t i).1 - (γ t j).1) + f t i) (Icc t₁ t₂) t
  exterior : ∀ i ∈ A, ContinuousOn (fun t => f t i) (Icc t₁ t₂)

/-- The transported mark `((X - (t-a) V)/H, V)`: `z_i(t)` for `a = 0`, `T_a z_i` for the slab from `a` with `H_V` in place of `H`.  The norm of `Phase` is the
maximum of the two Euclidean norms. -/
noncomputable def mark (H a t : ℝ) (z : Phase) : Phase := (H⁻¹ • (z.1 - (t - a) • z.2), z.2)

/-- `u_ij = |w_ij| + r_ij/H`. -/
noncomputable def relSize (H : ℝ) (z z' : Phase) : ℝ := ‖z.2 - z'.2‖ + ‖z.1 - z'.1‖ / H

/-- The labels of `A` with transported mark within `ρ` of `c`. -/
noncomputable def near {N : ℕ} (A : Finset (Fin N)) (H a t ρ : ℝ) (c : Phase) (Z : Config N) : Finset (Fin N) :=
  A.filter fun i => ‖mark H a t (Z i) - c‖ ≤ ρ

/-- `μ(r) = 1/(1+r)`: comparable to the smooth function of the text (equal to `1` up to radius one, to `1/r` from radius two). -/
noncomputable def mu (r : ℝ) : ℝ := (1 + r)⁻¹

/-- `L = log(2N)`; the enlarged region `C_c` has radius `100 L² V`. -/
noncomputable def bigRadius (N : ℕ) (V : ℝ) : ℝ := 100 * logScale N ^ 2 * V

/-- `E_c(I)`. -/
noncomputable def budgetE {N : ℕ} (A : Finset (Fin N)) (H a V : ℝ) (c : Phase) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V

/-- `D_c(I)`: the pairs of `A` with at least one endpoint in `C_c`, each once. -/
noncomputable def budgetD {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (c : Phase) (γ : ℝ → Config N) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
    pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2

/-- `B_c(I)`, `s² = q/ε`. -/
noncomputable def budgetB {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (c : Phase) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t₁ t₂ : ℝ) : ℝ :=
  charge N / ε / V ^ 3 * ∫ t in t₁..t₂, ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ∑ j ∈ (near A H a t (bigRadius N V) c (γ t)).erase i,
    mu (‖(γ t i).1 - (γ t j).1‖ / ε) * (‖f t i‖ + ∑ l ∈ A.erase i, pairF ζ ε (γ t) i l)

/-- The local budget `a_c(I)`. -/
noncomputable def budget {N : ℕ} (c₀ : ℝ) (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (H a V : ℝ) (c : Phase) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t₁ t₂ : ℝ) : ℝ :=
  ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) + budgetE A H a V c γ f t₁ t₂ + budgetD ζ ε A H a V c γ t₁ t₂ +
    budgetB ζ ε A H a V c γ f t₁ t₂ + Real.exp (-c₀ * logScale N ^ 2)

/-- The deterministic scales of `ad:parameters` (`p`, `k`, `ν` included). -/
structure Params where
  (ν p k ε H Wr W : ℝ)

namespace Params
variable (P : Params) (N : ℕ)

/-- `s_up = N^{-ν} W/√p`. -/
noncomputable def sup : ℝ := (N : ℝ) ^ (-P.ν) * P.W / Real.sqrt P.p
/-- `R₀ = N^ν k s_up²/W_r`. -/
noncomputable def R0 : ℝ := (N : ℝ) ^ P.ν * P.k * P.sup N ^ 2 / P.Wr
noncomputable def Rmax : ℝ := (N : ℝ) ^ P.ν * P.R0 N
noncomputable def R1 : ℝ := (N : ℝ) ^ P.ν * P.W
noncomputable def Rflat : ℝ := (N : ℝ) ^ (-P.ν / 4) * P.R1 N
/-- `n(V) = N^{-ν} (V/s_up) max(V,R₁)²/(W R₀)`. -/
noncomputable def crowd (V : ℝ) : ℝ := (N : ℝ) ^ (-P.ν) * (V / P.sup N) * (max V (P.R1 N) ^ 2 / (P.W * P.R0 N))
/-- `H_V = H min(1, R₁/V)`. -/
noncomputable def HV (V : ℝ) : ℝ := P.H * min 1 (P.R1 N / V)

/-- `V` is one of the sizes `W_r, 2W_r, …` through the first one which is at least `R_max`. -/
def IsSize (V : ℝ) : Prop := ∃ l : ℕ, V = 2 ^ l * P.Wr ∧ (l = 0 ∨ 2 ^ (l - 1) * P.Wr < P.Rmax N)

/-- `ad:parameters`: every `≪` with a power gain `N^{-c}`, `k ≍ p`, and all scales between powers of `N`. -/
structure Admissible (c C₁ : ℝ) (m : ℕ) : Prop where
  pos : 0 < P.p ∧ 1 ≤ P.k ∧ 0 < P.ε ∧ 0 < P.H ∧ 0 < P.Wr ∧ 0 < P.W
  poly : ∀ x ∈ ({P.p, P.k, P.ε, P.H, P.Wr, P.W} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)
  H_one : P.H ≤ 1
  k_p : P.k ≤ C₁ * P.p ∧ P.p ≤ C₁ * P.k
  s_le : Real.sqrt (charge N / P.ε) ≤ P.sup N
  H_Wr : P.H ≤ (N : ℝ) ^ (-c) * P.Wr
  Wr_W : P.Wr ≤ (N : ℝ) ^ (-c) * P.W
  eps_le : P.ε ≤ P.H * P.Wr
  spatial : P.k * charge N / (P.H * P.Wr ^ 3) ≤ (N : ℝ) ^ (-P.ν)
  W_R0 : (N : ℝ) ^ (2 * P.ν) * P.W ≤ (N : ℝ) ^ (-c) * P.R0 N
  crowd_max : P.crowd N (2 * P.Rmax N) ≤ (N : ℝ) ^ (-c) * P.p
  ratio : (P.W / P.Wr) ^ 3 ≤ (N : ℝ) ^ (-c) * Real.sqrt P.p
  crowd_min : (N : ℝ) ^ c ≤ P.crowd N P.Wr

end Params

/-- The lattice of mesh `V` in `ℝ³ × ℝ³`. -/
def IsLattice (V : ℝ) (c : Phase) : Prop := ∃ a b : Fin 3 → ℤ, (∀ i, c.1 i = V * a i) ∧ ∀ i, c.2 i = V * b i

/-- The members at the time `t` of the growing family `𝓑` with entry times `entry` (right continuous). -/
noncomputable def members {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : ℝ) : Finset (Fin N) := A.filter fun i => entry i ≤ t

/-- First family: `V ≤ R₁`, the centre `c` has become crowded by the time `t`. -/
def Crowded1 {N : ℕ} (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t V : ℝ) (c : Phase) : Prop :=
  P.IsSize N V ∧ V ≤ P.R1 N ∧ IsLattice V c ∧
    ∃ t' ∈ Icc 0 t, P.crowd N V ≤ ((near (members A entry t') P.H 0 t' (10 * V) c (γ t')).card : ℝ)

/-- Second family: `V > R₁/L⁵`, the centre `c` has become crowded by the time `t` on the slab starting at `a = n H_V`. -/
def Crowded2 {N : ℕ} (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t V a : ℝ) (c : Phase) : Prop :=
  P.IsSize N V ∧ P.R1 N / logScale N ^ 5 < V ∧ IsLattice V c ∧ (∃ n : ℕ, a = n * P.HV N V) ∧
    ∃ t' ∈ Icc a (a + P.HV N V), t' ≤ t ∧
      P.crowd N V ≤ ((near (members A entry t') (P.HV N V) a t' (bigRadius N V) c (γ t')).card : ℝ)

/-- `K_t(z)`; for the second family `T_a z = ((H y + a v)/H_V, v)`. -/
noncomputable def level {N : ℕ} (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (z : Phase) : ℝ :=
  sSup ({P.Wr} ∪ {r | ∃ V c, Crowded1 P A entry γ t V c ∧ r = V - ‖z - c‖ / 1000} ∪
    {r | ∃ V a c, Crowded2 P A entry γ t V a c ∧
      r = P.HV N V / P.H * (V - ‖((P.HV N V)⁻¹ • (P.H • z.1 + a • z.2), z.2) - c‖ / (1000 * logScale N ^ 2))})

/-- `K_ij(t) = min(K_t(z_i), K_t(z_j))`. -/
noncomputable def pairLevel {N : ℕ} (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (t : ℝ) (i j : Fin N) : ℝ :=
  min (level P A entry γ t (mark P.H 0 t (γ t i))) (level P A entry γ t (mark P.H 0 t (γ t j)))

/-- `D(R)`. -/
noncomputable def sparseSum {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
    pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) / pairLevel P A entry γ t i j ^ 2

/-- The hypotheses `ad:given` and the regular counts, with constants `C₀ L^m`. -/
structure Given {N : ℕ} (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (tf C₀ : ℝ) (m : ℕ) : Prop where
  system : IsSystem ζ P.ε A 0 tf γ f
  card : (A.card : ℝ) ≤ P.k
  poly : ∀ i ∈ A, ∀ t ∈ Icc 0 tf, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)
  exterior : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ‖f t i‖ ≤ C₀ * P.k * P.H
  fast : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ P.W ≤ ‖(γ t i).2 - (γ t j).2‖),
      pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ C₀ * logScale N ^ m * P.k ^ 2 * (charge N / P.ε)
  work : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ ≤ C₀ * logScale N ^ m * P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε)
  triple : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ l ∈ A.erase i,
      pairF ζ P.ε (γ t) i l * mu (‖(γ t i).1 - (γ t j).1‖ / P.ε) ≤ C₀ * logScale N ^ m * P.k ^ 2 * P.W
  regular1 : ∀ t ∈ Icc 0 tf, ∀ V c, P.IsSize N V → V ≤ P.R1 N → IsLattice V c →
    ((near (A \ members A entry t) P.H 0 t (10 * V) c (γ t)).card : ℝ) ≤ C₀ * P.crowd N V
  regular2 : ∀ (n : ℕ) V c, P.IsSize N V → P.R1 N / logScale N ^ 5 < V → IsLattice V c → ∀ t ∈ Icc 0 tf,
    t ∈ Icc (n * P.HV N V) (n * P.HV N V + P.HV N V) →
    ((near (A \ members A entry t) (P.HV N V) (n * P.HV N V) t (bigRadius N V) c (γ t)).card : ℝ) ≤ C₀ * P.crowd N V

end Sparse

end ChaosF
