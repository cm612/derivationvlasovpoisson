module

public import ChaosF.Section3.Proofs.MxG
public import ChaosF.Section3.Proofs.MxJ
public import ChaosF.Section3.Proofs.MxPack

/-! # Part F, Section 3: data of the capacity estimate (FILE CpDefs, prefix `cp_`)

Slabs `m ∈ M` with starts `σ m`, ends `σ' m` and lengths `a m`; boxes `e ∈ 𝒞 m` of the lattice
`(Fin 3 → ℤ) × (Fin 3 → ℤ)`; source paths `X m e u` (position) and `V m e u` (velocity).
The weight of box `e` in slab `m` at time `u` is `cp_be`, and the test function is `cp_g`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The lattice indexing the boxes. -/
abbrev cp_Lat := (Fin 3 → ℤ) × (Fin 3 → ℤ)

/-- The weight of box `e` of a slab with start `σ` and length `a`, width `w`, at time `u`, for the
phase point `(x, v)`: `be(((x − (u−σ)v)/(a w), v/w) − centre e)`. -/
noncomputable def cp_be (a w σ u : ℝ) (e : cp_Lat) (x v : Pos) : ℝ :=
  mx_be (((a * w)⁻¹ • (x - (u - σ) • v), w⁻¹ • v) - mx_pt e)

/-- The test function `g(u,x,v) = s² Σ_m [u ∈ [σ m, σ' m)] Σ_{e ∈ 𝒞 m} be · ⟪G_ε(x − X), J_U(v − V)⟫`. -/
noncomputable def cp_g (ε U s w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos) (u : ℝ) (x v : Pos) : ℝ :=
  s ^ 2 * ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m,
    cp_be (a m) w (σ m) u e x v * inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))

/-- The geometry of the slabs: positive scales, lengths `a m ≥ σ' m − σ m`, and slabs with
disjoint interiors. -/
structure cp_Slabs (ε U w : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) : Prop where
  pos : 0 < ε ∧ 0 < w ∧ w ≤ U ∧ 0 < U
  slab : ∀ m ∈ M, σ m ≤ σ' m ∧ σ' m ≤ σ m + a m ∧ 0 < a m
  disj : ∀ m ∈ M, ∀ m' ∈ M, m ≠ m' → Disjoint (Ioo (σ m) (σ' m)) (Ioo (σ m') (σ' m'))

end ChaosF.Proofs
