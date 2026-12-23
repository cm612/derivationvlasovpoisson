module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The Riesz particle flow

This module formalises the Newtonian particle system `eq:newton` of
`coulomb-subcritical-rev1.tex` (TeX 73–82) and the flow predicate required by
Gate 1 order 3: a total function `S : ℝ → Config N → Config N` satisfying the
equation off the initial collision set, preserving collision-freeness and
volume there, and satisfying the flow group law off that set. The flow itself
is totalised outside the collision-free set; no claim is made there.

The existence of the flow (`exists_rieszParticleFlow`) is a paper assertion
(TeX 77–82, energy conservation and velocity bounds) recorded as a Phase-2
`sorry` node. The nullity of the initial collision set is proved separately
(`volume_collisionSet_eq_zero`).

Main declarations: `rieszAcceleration`, `rieszParticleField`,
`IsRieszParticleFlow`, `exists_rieszParticleFlow`,
`volume_collisionSet_eq_zero`.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- The acceleration of particle `i`,
`𝔞_i = (1/N) ∑_{j ≠ i} K(x_i - x_j)`, where `K = rieszKernel α` is the
repulsive Riesz kernel of TeX 74–76 (`Coulomb-subcritical-rev1.tex`,
TeX 73–76). The sum is over `Finset.univ.erase i`; at `N = 0` there is no
index `i`, and at `N = 1` the sum is empty. -/
noncomputable def rieszAcceleration {N : ℕ} (α : ℝ) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    rieszKernel α (configPosition Z i - configPosition Z j)

/-- The vector field of the Riesz particle system on `Config N`:
`Z = (z_i) ↦ (ẋ_i, v̇_i) = (v_i, 𝔞_i)` (`Coulomb-subcritical-rev1.tex`,
TeX 73–76). -/
noncomputable def rieszParticleField {N : ℕ} (α : ℝ) (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, rieszAcceleration α Z i)

/-- For `N ≤ 1` the acceleration sum is empty, so `𝔞_i = 0`
(`Coulomb-subcritical-rev1.tex`, TeX 74). -/
lemma rieszAcceleration_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) (α : ℝ)
    (Z : Config N) (i : Fin N) : rieszAcceleration α Z i = 0 := by
  unfold rieszAcceleration
  have hcard : (Finset.univ.erase i).card = 0 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hempty : (Finset.univ.erase i : Finset (Fin N)) = ∅ := Finset.card_eq_zero.mp hcard
  simp [hempty]

/-- There is a collision-free configuration for every `N`
(`Coulomb-subcritical-rev1.tex`, TeX 80–82): assign to particle `i` the
distinct positions `(i : ℝ) • e₀` on a fixed nonzero axis `e₀`. In
particular the ODE condition of `IsRieszParticleFlow` is not vacuous. -/
lemma exists_isCollisionFree_config (N : ℕ) : ∃ Z : Config N, IsCollisionFree Z := by
  let e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  refine ⟨fun i => ((i : ℝ) • e, 0), ?_⟩
  intro i j hij heq
  apply hij
  apply Fin.ext
  change (i : ℝ) • e = (j : ℝ) • e at heq
  have h0 := congrArg (fun p : Pos => p (0 : Fin 3)) heq
  simp [e, EuclideanSpace.single] at h0
  exact_mod_cast h0

/-- Total function `S : ℝ → Config N → Config N` is a flow of the Riesz
particle system `eq:newton` off the initial collision set
(`Coulomb-subcritical-rev1.tex`, TeX 73–82).

The paper asserts that the flow `S_t` is globally defined and preserves
volume off the initial collision set (TeX 80–82). Accordingly every
dynamical and measure-theoretic assertion below is made for collision-free
initial configurations; the value of `S` on `collisionSet N` is an arbitrary
totalisation, chosen so that it does not interfere with the assertions on the
complement. In particular, the volume preservation is stated for Lebesgue
measure restricted to `(collisionSet N)ᶜ`, exactly as in the paper, and no
claim is made at colliding initial data, where the total convention
`K(0) = 0` is not the physical force.

The ODE field is evaluated at `S t Z`, matching the forward flow convention:
`d/dt S_t Z = F(S_t Z)` (TeX 74). The group law is stated in the same
convention: `S (s + t) Z = S s (S t Z)` for collision-free `Z` (TeX 81–82). -/
structure IsRieszParticleFlow {N : ℕ} (α : ℝ) (S : ℝ → Config N → Config N) : Prop where
  /-- `S_0 = id` (`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
  zero : ∀ Z : Config N, S 0 Z = Z
  /-- Each time-`t` map is Borel measurable, for pushforward of the initial
  law (`Coulomb-subcritical-rev1.tex`, TeX 81–82, 93–95). -/
  measurable : ∀ t : ℝ, Measurable (S t)
  /-- The Newtonian ODE `ẋ_i = v_i`, `v̇_i = 𝔞_i` off collisions
  (`Coulomb-subcritical-rev1.tex`, TeX 73–76, 80–82): at every time `t` and
  for every collision-free initial configuration `Z`,
  `s ↦ S s Z` has derivative `rieszParticleField α (S t Z)`. -/
  deriv : ∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
    HasDerivAt (fun s : ℝ => S s Z) (rieszParticleField α (S t Z)) t
  /-- The flow preserves collision-freeness for all times
  (`Coulomb-subcritical-rev1.tex`, TeX 78–82). -/
  preserves_collisionFree : ∀ (t : ℝ) (Z : Config N), IsCollisionFree Z →
    IsCollisionFree (S t Z)
  /-- The flow group law off the initial collision set
  (`Coulomb-subcritical-rev1.tex`, TeX 81–82):
  `S_{s+t} Z = S_s (S_t Z)` for collision-free `Z`. -/
  flow_add : ∀ (s t : ℝ) (Z : Config N), IsCollisionFree Z →
    S (s + t) Z = S s (S t Z)
  /-- Off-collision volume preservation: for every `t`, `S_t` pushes Lebesgue
  measure restricted to the complement of the initial collision set to
  itself (`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)
      ((volume : Measure (Config N)).restrict (collisionSet N)ᶜ)

/-- A collision-free initial configuration is never in the collision set at
positive or negative time (`Coulomb-subcritical-rev1.tex`, TeX 80–82). -/
lemma IsRieszParticleFlow.not_mem_collisionSet {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (t : ℝ) {Z : Config N} (hZ : Z ∉ collisionSet N) : S t Z ∉ collisionSet N := by
  rw [← isCollisionFree_iff_not_mem_collisionSet] at hZ ⊢
  exact hS.preserves_collisionFree t Z hZ

/-- The two time orders in the flow group law agree off the initial
collision set (`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
lemma IsRieszParticleFlow.flow_comm {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (s t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) :
    S s (S t Z) = S t (S s Z) := by
  rw [← hS.flow_add s t Z hZ, add_comm, hS.flow_add t s Z hZ]

/-- On the collision-free set, `S_{-t}` is the two-sided inverse of `S_t`
(`Coulomb-subcritical-rev1.tex`, TeX 81–82). -/
lemma IsRieszParticleFlow.flow_neg_apply {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) :
    S (-t) (S t Z) = Z := by
  have h := hS.flow_add (-t) t Z hZ
  rw [show (-t) + t = 0 by ring, hS.zero Z] at h
  exact h.symm

/-- The position coordinates of the flow satisfy `ẋ_i = v_i`
(`Coulomb-subcritical-rev1.tex`, TeX 73–76), obtained by projecting the
`Config N`-valued ODE onto particle `i` and its position coordinate. -/
lemma IsRieszParticleFlow.position_hasDerivAt {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) (i : Fin N) :
    HasDerivAt (fun s : ℝ => configPosition (S s Z) i) (configVelocity (S t Z) i) t := by
  have hcoord : HasDerivAt (fun s : ℝ => (S s Z) i)
      ((rieszParticleField α (S t Z)) i) t :=
    (hasDerivAt_pi.mp (hS.deriv t Z hZ)) i
  have h := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hcoord
  exact h

/-- The velocity coordinates of the flow satisfy `v̇_i = 𝔞_i`
(`Coulomb-subcritical-rev1.tex`, TeX 73–76), obtained by projecting the
`Config N`-valued ODE onto particle `i` and its velocity coordinate. -/
lemma IsRieszParticleFlow.velocity_hasDerivAt {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) (i : Fin N) :
    HasDerivAt (fun s : ℝ => configVelocity (S s Z) i)
      (rieszAcceleration α (S t Z) i) t := by
  have hcoord : HasDerivAt (fun s : ℝ => (S s Z) i)
      ((rieszParticleField α (S t Z)) i) t :=
    (hasDerivAt_pi.mp (hS.deriv t Z hZ)) i
  have h := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hcoord
  exact h

/-- Existence node for the Riesz particle flow: for every admissible exponent
`1 < α < 3` and every `N`, the Newtonian system `eq:newton` has a global
classical flow off the initial collision set, with all the properties of
`IsRieszParticleFlow` (`Coulomb-subcritical-rev1.tex`, TeX 73–82, in
particular the energy-conservation argument of TeX 77–81). This is a paper
assertion whose Phase-2 proof is deferred; it makes `IsRieszParticleFlow`
non-vacuous and is the existence node required by Gate 1 order 3. -/
theorem exists_rieszParticleFlow (α : ℝ) (hα : IsRieszExponent α) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N, IsRieszParticleFlow α S := by
  sorry

/-- The phase-space slab with a fixed position,
`{z : Phase | position z = p}`, has zero Lebesgue measure
(`Coulomb-subcritical-rev1.tex`, TeX 80–82, used for the nullity of the
initial collision set). -/
lemma volume_phase_position_eq_zero (p : Pos) :
    (volume : Measure Phase) {z : Phase | position z = p} = 0 := by
  have hset : {z : Phase | position z = p} = {p} ×ˢ (Set.univ : Set Pos) := by
    ext z
    simp [position]
  rw [hset, show (volume : Measure Phase) =
    (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
  rw [Measure.prod_prod]
  simp

/-- Lebesgue measure on `Config N` is σ-finite
(`Coulomb-subcritical-rev1.tex`, TeX 80–82, used for the nullity of the
initial collision set). -/
lemma sigmaFinite_volume_config (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  rw [show (volume : Measure (Config N)) =
    Measure.pi (fun _ : Fin N => (volume : Measure Phase)) from rfl]
  exact Measure.pi.sigmaFinite _

/-- For distinct particles `i ≠ j`, the configurations with coincident
positions form a Lebesgue-null set (`Coulomb-subcritical-rev1.tex`,
TeX 80–82). -/
lemma volume_collisionPair_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Config N))
      {Z : Config N | configPosition Z i = configPosition Z j} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have : SigmaFinite (volume : Measure (Config n)) := sigmaFinite_volume_config n
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) i
    let A : Set (Phase × Config n) :=
      {p | position p.1 = position (p.2 j')}
    have hE : {Z : Config (n + 1) | configPosition Z i = configPosition Z j} = e ⁻¹' A := by
      ext Z
      simp [e, A, configPosition, Fin.removeNth_apply, hj']
    have hA : MeasurableSet A := by
      have h1 : Continuous (fun p : Phase × Config n => position p.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun p : Phase × Config n => position (p.2 j')) :=
        continuous_fst.comp ((continuous_apply j').comp continuous_snd)
      exact (isClosed_eq h1 h2).measurableSet
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure Phase)) i
    have hvol : (volume : Measure (Config (n + 1))) =
        Measure.pi (fun _ : Fin (n + 1) => (volume : Measure Phase)) := rfl
    rw [hE, hvol, hmp.measure_preimage hA.nullMeasurableSet]
    have htarget : ((volume : Measure Phase).prod (volume : Measure (Config n))) =
        (volume : Measure Phase).prod
          (Measure.pi fun _ : Fin n => (volume : Measure Phase)) := by
      rfl
    rw [← htarget]
    rw [Measure.prod_apply_symm hA]
    change (∫⁻ y : Config n,
      (volume : Measure Phase) {x : Phase | (x, y) ∈ A}
        ∂(volume : Measure (Config n))) = 0
    have hright : Measurable (fun y : Config n =>
        (volume : Measure Phase) {x : Phase | (x, y) ∈ A}) :=
      measurable_measure_prodMk_right hA
    rw [lintegral_eq_zero_iff hright]
    filter_upwards with y
    have hsec : {x : Phase | (x, y) ∈ A} =
        {x : Phase | position x = position (y j')} := by
      ext x
      simp [A]
    rw [hsec]
    exact volume_phase_position_eq_zero (position (y j'))

/-- The initial collision set `collisionSet N` of TeX 80–82 is
Lebesgue-null in `Config N`. It is a finite union of the null pair-collision
sets `volume_collisionPair_eq_zero`. -/
theorem volume_collisionSet_eq_zero (N : ℕ) :
    (volume : Measure (Config N)) (collisionSet N) = 0 := by
  have hset : collisionSet N =
      ⋃ i : Fin N, ⋃ j : {j : Fin N // i ≠ j},
        {Z : Config N | configPosition Z i = configPosition Z j} := by
    ext Z
    simp only [collisionSet, Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, hij, hpos⟩
      exact ⟨i, ⟨j, hij⟩, hpos⟩
    · rintro ⟨i, ⟨j, hij⟩, hpos⟩
      exact ⟨i, j, hij, hpos⟩
  rw [hset, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro j
  exact volume_collisionPair_eq_zero j.2

/-- Since `collisionSet N` is Lebesgue-null
(`volume_collisionSet_eq_zero`), restricting Lebesgue measure to its
complement gives back Lebesgue measure (`Coulomb-subcritical-rev1.tex`,
TeX 80–82). -/
lemma restrict_collisionSet_compl_eq_volume (N : ℕ) :
    (volume : Measure (Config N)).restrict (collisionSet N)ᶜ = volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact compl_mem_ae_iff.2 (volume_collisionSet_eq_zero N)

/-- For an `IsRieszParticleFlow`, off-collision volume preservation is
equivalent to global Lebesgue-measure preservation, because the initial
collision set is null (`Coulomb-subcritical-rev1.tex`, TeX 80–82). -/
lemma IsRieszParticleFlow.volume_preserving_global {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ) :
    MeasurePreserving (S t) (volume : Measure (Config N)) (volume : Measure (Config N)) := by
  simpa only [restrict_collisionSet_compl_eq_volume N] using hS.volume_preserving t

end RieszChaos
