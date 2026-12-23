module

public import VPFPChaos.Setting.Kernel
public import VPFPChaos.Setting.Noise
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Fin.Basic

/-!
# The particle system: pathwise solutions, lifetime, path laws

Decision C4 of `harness/DECISIONS.md` (plan D2, D3). The stochastic system of eq:sde is solved
pathwise, for each fixed initial configuration `z0 : Config N` and each noise path
`w : Fin N → C(ℝ≥0, Pos)`:
* `X_i(t) = X_i(0) + ∫_0^t V_i(s) ds`,
* `V_i(t) = V_i(0) + ∫_0^t F_i(Z(s)) ds + √(2σ) w_i(t)`,
where `F_i(z) = (1/N) ∑_{j ≠ i} K(x_i - x_j)` and the configuration stays in `𝒪`.
No stochastic integral is involved (the noise is additive).

The path space of one particle on `[0,T]` is `CemPath T := C([0,T], Phase) ⊕ Unit`; the value
`Sum.inr ()` is the cemetery `†`. All particles are sent to `†` when `T ≥ lifetime`, as in the
paper (L103: "We give all paths the isolated value † if ξ_N ≤ T").

Main declarations: `force`, `IsParticleSol`, `lifetime`, `CemPath`, `pathMap`, `particleLaw`,
`firstMarginal`, `IsSymmetric`.

Default values (C10). `lifetime` is a supremum over an ENNReal family and equals `0` when no
solution exists; then every path is `†`. This is harmful, not harmless, for the conclusions,
and `lifetime_pos` in `Sanity.lean` shows it does not occur on `𝒪`. `pathMap` uses
`Classical.choose` only under the hypothesis `T < lifetime`, where a solution exists
(`exists_solution_of_lt_lifetime`, proved below); by uniqueness (`Sanity.lean`) the choice does
not matter. The integrals are interval integrals, which are `0` for non-integrable integrands;
`IsParticleSol` requires integrability of the force, so this default is excluded by hypothesis.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

/-- The mean-field force of eq:sde: `F_i(z) = (1/N) ∑_{j ≠ i} K(x_i - x_j)`. -/
noncomputable def force (I : Interaction) (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)

/-- A pathwise solution of eq:sde on `[0,T]` (decision C4, plan D2), with initial
configuration `z0` and noise paths `w`. The solution is continuous, starts at `z0`, stays in
the collision-free set `𝒪` on `[0,T]`, has integrable force, and satisfies the integral form of
eq:sde with `V_i(t) = V_i(0) + ∫_0^t F_i ds + √(2σ) B_i(t)`. -/
structure IsParticleSol (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N)
    (T : ℝ≥0) (Z : ℝ → Config N) : Prop where
  /-- The configuration path is continuous on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Set.Icc (0 : ℝ) T)
  /-- The initial condition. -/
  start : Z 0 = z0
  /-- The configuration stays in `𝒪` (`X_i ≠ X_j` for `i ≠ j`, paper L81-88). -/
  mem_collisionFree : ∀ t ∈ Set.Icc (0 : ℝ) T, Z t ∈ collisionFree I.geom N
  /-- The forces are integrable along the path, so the time integrals are genuine. -/
  intervalIntegrable_force : ∀ i : Fin N, IntervalIntegrable (fun s => force I N (Z s) i) volume 0 T
  /-- `X_i(t) = X_i(0) + ∫_0^t V_i(s) ds`. -/
  position : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- `V_i(t) = V_i(0) + ∫_0^t F_i(Z(s)) ds + √(2σ) w_i(t)`. -/
  velocity : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (Z t i).2 = (z0 i).2 + (∫ s in (0 : ℝ)..t, force I N (Z s) i)
      + Real.sqrt (2 * I.σ) • noiseAt (w i) t

/-- The lifetime `ξ`: the supremum of the times `T` for which a solution on `[0,T]` exists.
Values are in `ℝ≥0∞`; the supremum of the empty family is `0` (see the module docstring). -/
noncomputable def lifetime (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Z : ℝ → Config N, IsParticleSol I w z0 T Z), (T : ℝ≥0∞)

/-- Restriction of a solution to a shorter time interval. -/
theorem isParticleSol_restrict {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T T' : ℝ≥0} {Z : ℝ → Config N} (hTT : T ≤ T')
    (h : IsParticleSol I w z0 T' Z) : IsParticleSol I w z0 T Z := by
  have hT' : (T : ℝ) ≤ (T' : ℝ) := NNReal.coe_le_coe.mpr hTT
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  refine ⟨h.continuousOn.mono (Set.Icc_subset_Icc le_rfl hT'), h.start,
    fun t ht => h.mem_collisionFree t ⟨ht.1, ht.2.trans hT'⟩, fun i => ?_,
    fun i t ht => h.position i t ⟨ht.1, ht.2.trans hT'⟩,
    fun i t ht => h.velocity i t ⟨ht.1, ht.2.trans hT'⟩⟩
  exact (h.intervalIntegrable_force i).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hT0 hT'))

/-- Below the lifetime there is a solution. This is order theory only: `T < ⨆ …` gives a
solution on some `[0,T']` with `T < T'`, which restricts to `[0,T]`. -/
theorem exists_solution_of_lt_lifetime {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) :
    ∃ Z : ℝ → Config N, IsParticleSol I w z0 T Z := by
  obtain ⟨T', hT'⟩ := lt_iSup_iff.mp h
  obtain ⟨hex, hlt⟩ := lt_iSup_iff.mp hT'
  obtain ⟨Z, hZ⟩ := hex
  exact ⟨Z, isParticleSol_restrict (ENNReal.coe_lt_coe.mp hlt).le hZ⟩

/-- A chosen solution on `[0,T]`, for `T < lifetime`. Its choice is irrelevant: solutions are
unique on `[0,T]` (`isParticleSol_unique` in `Sanity.lean`). -/
noncomputable def solOf (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)} {z0 : Config N}
    {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) : ℝ → Config N :=
  Classical.choose (exists_solution_of_lt_lifetime h)

theorem solOf_spec (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)} {z0 : Config N}
    {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) :
    IsParticleSol I w z0 T (solOf I h) :=
  Classical.choose_spec (exists_solution_of_lt_lifetime h)

/-- The path space of one particle on `[0,T]`: a continuous path in phase space, or the
cemetery `†`, written `Sum.inr ()`. Paper: `C([0,T], Ω) ⊔ {†}` (L113). -/
abbrev CemPath (T : ℝ≥0) : Type := C(Set.Icc (0 : ℝ) (T : ℝ), Phase) ⊕ Unit

/-- The path map (decision C4, plan D3). For `T < lifetime`, the `N` particles have the
continuous paths of a solution on `[0,T]`; otherwise all of them are the cemetery `†`
(paper L103). -/
noncomputable def pathMap (I : Interaction) {N : ℕ} (T : ℝ≥0) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) : Fin N → CemPath T :=
  if h : (T : ℝ≥0∞) < lifetime I w z0 then
    fun i => Sum.inl ⟨fun t => solOf I h (t : ℝ) i,
      continuousOn_pi.mp (solOf_spec I h).continuousOn i |>.domRestrict⟩
  else fun _ => Sum.inr ()

/-- The path map sends every particle to `†` when `T ≥ lifetime`. -/
theorem pathMap_of_le (I : Interaction) {N : ℕ} {T : ℝ≥0} {z0 : Config N}
    {w : Fin N → C(ℝ≥0, Pos)} (h : lifetime I w z0 ≤ (T : ℝ≥0∞)) :
    pathMap I T z0 w = fun _ => Sum.inr () := by
  unfold pathMap
  have h' : ¬ (T : ℝ≥0∞) < lifetime I w z0 := not_lt.mpr h
  simp [h']

/-- The law of the `N` particle paths on `[0,T]`, for initial law `μ` and Wiener noise `W`
(decision C3: the noise of `N` particles is `Measure.pi (fun _ => W)`). -/
noncomputable def particleLaw (I : Interaction) {N : ℕ} (T : ℝ≥0) (μ : Measure (Config N))
    (W : Measure C(ℝ≥0, Pos)) : Measure (Fin N → CemPath T) :=
  (μ.prod (Measure.pi fun _ : Fin N => W)).map (fun p => pathMap I T p.1 p.2)

/-- The marginal law of the first `k` particles (paper `P_N^{(k)}`, `k ≤ N`). -/
noncomputable def firstMarginal {α : Type*} [MeasurableSpace α] {N k : ℕ} (hk : k ≤ N)
    (ν : Measure (Fin N → α)) : Measure (Fin k → α) :=
  ν.map (fun ω i => ω (Fin.castLE hk i))

/-- Exchangeability: the law is invariant under permutations of the particle labels. -/
def IsSymmetric {N : ℕ} (μ : Measure (Config N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun z : Config N => fun i => z (σ i)) = μ

end VPFPChaos
