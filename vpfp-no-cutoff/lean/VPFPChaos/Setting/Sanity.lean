module

public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Infra.ODE.Continuation
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Sanity lemmas for the definitions

Decision C10 of `harness/DECISIONS.md`: every default value of a definition (`sSup`/`⨆`,
`toReal`, Bochner integral, `tvDist`, `klDiv`, `Classical.choose`, `if`, `Measure.map` of a
non-measurable map) is shown harmless here, and the basic facts used by the statement are
checked. Each statement below is either proved, or stated with `sorry` and listed in the report.
This file is the only one that may contain `sorry`.

Sorried lemmas (not yet proved):
* `pathMap_aemeasurable`: a.e. measurability of the path map (the default of `Measure.map`);
* `onePath_aemeasurable`: a.e. measurability of the one-particle path map.

The probability property of `particleLaw` and `onePathLaw` is proved from these two
measurability lemmas.

Main declarations: `lifetime_pos`, `isParticleSol_unique`, `lifetime_exit`,
`pathMap_aemeasurable`, `onePath_aemeasurable`, `pathMap_allCem_iff`, `particleLaw_isProbabilityMeasure`,
`onePathLaw_isProbabilityMeasure`, `wrap_mem_cell`, `noiseCoeff_pos`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-! ## Positivity -/

/-- The noise amplitude `√(2σ)` is positive. -/
theorem noiseCoeff_pos (I : Interaction) : 0 < Real.sqrt (2 * I.σ) :=
  Real.sqrt_pos.mpr (by linarith [I.σ_pos])

/-- The sign `ε` is nonzero. -/
theorem interaction_ε_ne_zero (I : Interaction) : I.ε ≠ 0 := by
  rcases I.ε_eq with h | h <;> simp [h]

/-! ## Cell and wrap -/

/-- On the whole space, `wrap` is the identity. -/
theorem wrap_whole (x : Pos) : Geometry.wrap .whole x = x := rfl

/-- The representative of a position lies in the cell (torus). -/
theorem wrap_mem_cell_torus (x : Pos) : Geometry.wrap .torus x ∈ Geometry.cell .torus := by
  intro i
  simp only [Geometry.wrap, PiLp.toLp_apply]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The difference between the representative and the position is a lattice vector. -/
theorem wrap_sub_mem_lattice_torus (x : Pos) :
    Geometry.wrap .torus x - x ∈ Geometry.lattice := by
  intro i
  refine ⟨-⌊x i⌋, ?_⟩
  simp only [Geometry.wrap, PiLp.sub_apply]
  unfold Int.fract
  push_cast
  ring

/-- Points of the cell are fixed by `wrap` (torus). -/
theorem wrap_eq_self_of_mem_cell_torus {x : Pos} (hx : x ∈ Geometry.cell .torus) :
    Geometry.wrap .torus x = x := by
  ext i
  have hi := hx i
  simp only [Geometry.wrap, PiLp.toLp_apply]
  exact Int.fract_eq_self.mpr hi

/-- `wrap` is idempotent (torus). -/
theorem wrap_wrap_torus (x : Pos) :
    Geometry.wrap .torus (Geometry.wrap .torus x) = Geometry.wrap .torus x :=
  wrap_eq_self_of_mem_cell_torus (wrap_mem_cell_torus x)

/-! ## Laws of the noise and of the initial data -/

/-- The product of the Wiener measures is a probability measure. -/
theorem wienerPi_isProbabilityMeasure {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (N : ℕ) : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := by
  have := hW.isProbabilityMeasure
  infer_instance

/-- The initial measure of a density in the class is a probability measure. -/
theorem initialMeasure_isProbabilityMeasure {G : Geometry} {α Mα Λ : ℝ} {f : Phase → ℝ}
    (hf : IsInitialDensity G α Mα Λ f) : IsProbabilityMeasure (initialMeasure f) := by
  constructor
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hf.2.2.2.2.1

/-- The law of the first `k` particles is a probability measure. This holds by the instance
`IsProbabilityMeasure (map f μ)`, which is valid for every `f` in this Mathlib version (the junk
value of `Measure.map` is a Dirac mass, see `pathMap_aemeasurable` for why this matters). -/
theorem firstMarginal_isProbabilityMeasure {α : Type*} [MeasurableSpace α] {N k : ℕ}
    (hk : k ≤ N) (ν : Measure (Fin N → α)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (firstMarginal hk ν) := by
  unfold firstMarginal
  infer_instance

/-! ## The path map -/

/-- Below the lifetime every particle is a continuous path. -/
theorem pathMap_inl_of_lt (I : Interaction) {N : ℕ} {T : ℝ≥0} {z0 : Config N}
    {w : Fin N → C(ℝ≥0, Pos)} (h : (T : ℝ≥0∞) < lifetime I w z0) (i : Fin N) :
    ∃ p, pathMap I T z0 w i = Sum.inl p := by
  simp [pathMap, h]

/-- All paths are `†` exactly when `ξ ≤ T` (for `N ≥ 1`). This identifies the event
`{ξ_N ≤ T}` of the paper (L103) with the event that all paths are `†`. -/
theorem pathMap_allCem_iff (I : Interaction) {N : ℕ} (hN : 0 < N) (T : ℝ≥0) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) :
    (∀ i : Fin N, pathMap I T z0 w i = Sum.inr ()) ↔ lifetime I w z0 ≤ (T : ℝ≥0∞) := by
  constructor
  · intro hall
    by_contra hlt
    obtain ⟨p, hp⟩ := pathMap_inl_of_lt I (not_le.mp hlt) (⟨0, hN⟩ : Fin N)
    have := hall ⟨0, hN⟩
    rw [hp] at this
    exact Sum.inl_ne_inr this
  · intro h i
    exact congrFun (pathMap_of_le I h) i

/-- The path map is a.e. measurable for the product of the initial and noise laws. This is the
essential sanity fact for `particleLaw`: in this Mathlib version, `Measure.map f μ` for a map
that is not a.e. measurable is the Dirac mass at an arbitrary point (`Classical.ofNonempty`),
which is a probability measure. So the statement "is a probability measure" holds for junk, and
only this lemma shows that `particleLaw` is the genuine image law. Sorried: measurability follows
from the continuous dependence of the solution on `(z0, w)` on the open sets `{T < lifetime}`
(Gronwall, with uniqueness), and from the cemetery map on the complement. -/
theorem pathMap_aemeasurable (I : Interaction) {N : ℕ} (T : ℝ≥0) (μ : Measure (Config N))
    [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    AEMeasurable (fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T p.1 p.2)
      (μ.prod (Measure.pi fun _ : Fin N => W)) := by
  sorry

/-- The law of the `N` particle paths is a probability measure (by the instance for pushforward
measures; the genuine content is `pathMap_aemeasurable`). -/
theorem particleLaw_isProbabilityMeasure (I : Interaction) {N : ℕ} (T : ℝ≥0)
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos))
    [IsProbabilityMeasure W] :
    IsProbabilityMeasure (particleLaw I T μ W) := by
  unfold particleLaw
  infer_instance

/-! ## Lifetime and solutions -/

/-- Local existence: on the collision-free set the lifetime is positive, for noise paths starting at
`0` (`hw0`, the Brownian start; the velocity equation at time `0` forces `w(0) = 0`). The default
of the supremum (`0`, when no solution exists) would make every path `†`, so this lemma rules it
out. Proved in `VPFPChaos.Infra.ODE.Continuation` (`particle_lifetime_pos`) from Picard-Lindelöf
on balls in `𝒪`, using `K = -∇g` smooth off the periods (`g_smooth`). -/
theorem lifetime_pos (I : Interaction) {N : ℕ} (z0 : Config N)
    (hz0 : z0 ∈ collisionFree I.geom N) (w : Fin N → C(ℝ≥0, Pos)) (hw0 : ∀ i, w i 0 = 0) :
    0 < lifetime I w z0 :=
  particle_lifetime_pos I z0 hz0 w hw0

/-- If the lifetime is finite, the path leaves every compact subset of `𝒪`: for every `T₀` below
the lifetime there is `T` in `[T₀, ξ)` such that every solution on `[0,T]` is outside `K` at some
time of `[T₀,T]`. Proved in `VPFPChaos.Infra.ODE.Continuation` (`particle_lifetime_exit`) from a
time-uniform local step and gluing; needs `w i 0 = 0` (Brownian start). -/
theorem lifetime_exit (I : Interaction) {N : ℕ} (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos))
    (hw0 : ∀ i, w i 0 = 0) (hfin : lifetime I w z0 ≠ ⊤) {K : Set (Config N)} (hK : IsCompact K)
    (hKO : K ⊆ collisionFree I.geom N) (T₀ : ℝ≥0) (hT₀ : (T₀ : ℝ≥0∞) < lifetime I w z0) :
    ∃ T : ℝ≥0, (T₀ : ℝ≥0∞) ≤ T ∧ (T : ℝ≥0∞) < lifetime I w z0 ∧
      ∀ Z : ℝ → Config N, IsParticleSol I w z0 T Z →
        ∃ t ∈ Set.Icc (T₀ : ℝ) T, Z t ∉ K :=
  particle_lifetime_exit I z0 w hw0 hfin hK hKO T₀ hT₀

/-! ## The one-particle path -/

/-- The one-particle path map is a.e. measurable, given continuity of the field and existence and
uniqueness of the one-particle solutions (part (a) of the main statement provides all three for
the canonical field). Sorried: as for `pathMap_aemeasurable`. -/
theorem onePath_aemeasurable (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    [IsProbabilityMeasure (initialMeasure fIn)]
    (hE : ContinuousOn (fun p : ℝ × Pos => E p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hex : ∀ (z0 : Phase) (w : C(ℝ≥0, Pos)), w 0 = 0 → ∃ γ : ℝ → Phase, IsOneParticleSol I E T z0 w γ)
    (huniq : ∀ (z0 : Phase) (w : C(ℝ≥0, Pos)) (γ γ' : ℝ → Phase),
      IsOneParticleSol I E T z0 w γ → IsOneParticleSol I E T z0 w γ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, γ' t = γ t) :
    AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => onePath I T E p.1 p.2)
      ((initialMeasure fIn).prod W) := by
  sorry

/-- The one-particle law is a probability measure (by the instance for pushforward measures; the
genuine content is `onePath_aemeasurable`). -/
theorem onePathLaw_isProbabilityMeasure (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos))
    [IsProbabilityMeasure (initialMeasure fIn)] [IsProbabilityMeasure W] :
    IsProbabilityMeasure (onePathLaw I T fIn E W) := by
  unfold onePathLaw
  infer_instance

/-! ## Entropy and total variation: the defaults are not used -/

/-- The entropy hypothesis is satisfied by the initial laws themselves (`H = 0`). So the
hypothesis `HasBoundedEntropy` is not empty, and the default `klDiv = ∞` is not what makes it
true. -/
theorem hasBoundedEntropy_initial (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)] :
    HasBoundedEntropy fIn (fun N : ℕ => Measure.pi fun _ : Fin N => initialMeasure fIn) := by
  unfold HasBoundedEntropy
  simp [InformationTheory.klDiv_self]

/-- Total variation between probability measures is never the default value: the excess
`etvDist` is finite, so `tvDist = (etvDist).toReal` is the true distance (the default `0` of
`toReal` would only appear for an infinite `etvDist`). -/
theorem etvDist_ne_top_of_probability (μ ν : Measure Phase) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : etvDist μ ν ≠ ⊤ :=
  etvDist_ne_top μ ν

/-! ## The whole-space interaction satisfies the structure -/

/-- `(‖y‖²)^{-1/2} = ‖y‖⁻¹`, for every `y` (both sides vanish at `0`). -/
theorem rpow_norm_sq_neg_half (y : Pos) : (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖y‖⁻¹ := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
  norm_num
  exact Real.rpow_neg_one _

/-- The derivative of `y ↦ ‖y‖⁻¹` at `x ≠ 0`, as a dual vector. -/
theorem hasFDerivAt_norm_inv {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖⁻¹) (InnerProductSpace.toDual ℝ Pos (-(‖x‖⁻¹ ^ 3) • x)) x := by
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h := ((hasStrictFDerivAt_norm_sq x).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hsq)).hasFDerivAt
  have hP : (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = ‖x‖⁻¹ ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]
    rw [show (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp [zpow_neg, inv_pow]
  convert h using 1
  · funext y
    exact (rpow_norm_sq_neg_half y).symm
  · ext v
    rw [hP]
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    ring

/-- The gradient of `y ↦ a / ‖y‖` at `x ≠ 0`. -/
theorem gradient_div_norm {a : ℝ} {x : Pos} (hx : x ≠ 0) :
    gradient (fun y : Pos => a / ‖y‖) x = -(a * ‖x‖⁻¹ ^ 3) • x := by
  have h : HasFDerivAt (fun y : Pos => a / ‖y‖)
      (InnerProductSpace.toDual ℝ Pos (-(a * ‖x‖⁻¹ ^ 3) • x)) x := by
    convert (hasFDerivAt_norm_inv hx).const_mul a using 1
    · funext y
      simp [div_eq_mul_inv]
    · ext v
      simp [InnerProductSpace.toDual_apply_apply]
      ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

/-- The whole-space potential `ε c / |x|` is smooth off the origin. -/
theorem whole_g_contDiffOn (c ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Pos => ε * c / ‖y‖) (Geometry.periods .whole)ᶜ := by
  intro x hx
  have hx' : x ≠ 0 := hx
  exact ((contDiffAt_const).div (contDiffAt_norm ℝ hx') (norm_ne_zero_iff.mpr hx')).contDiffWithinAt

/-- On `ℝ³`, the kernel `K = -∇g` for `g = ε c / |x|`, that is `K(x) = ε c x / |x|³`. -/
theorem whole_K_eq (c ε : ℝ) (x : Pos) (hx : x ∉ Geometry.periods .whole) :
    (ε * c / ‖x‖ ^ 3) • x = -gradient (fun y : Pos => ε * c / ‖y‖) x := by
  have hx' : x ≠ 0 := hx
  rw [gradient_div_norm hx', neg_smul, neg_neg, div_eq_mul_inv, inv_pow]

/-- The whole-space interaction: `g(x) = ε c / |x|` and `K(x) = ε c x / |x|³` on `ℝ³`. This
witnesses that the structure of decision C2 is satisfiable (its torus clauses are vacuous on
`ℝ³`). Default values: `g(0) = 0`, `K(0) = 0`, which never matter on `𝒪`. -/
noncomputable def wholeInteraction (c σ ε : ℝ) (hc : 0 < c) (hσ : 0 < σ) (hε : ε = 1 ∨ ε = -1) :
    Interaction where
  geom := .whole
  c := c
  σ := σ
  ε := ε
  g := fun y => ε * c / ‖y‖
  K := fun y => (ε * c / ‖y‖ ^ 3) • y
  c_pos := hc
  σ_pos := hσ
  ε_eq := hε
  g_smooth := whole_g_contDiffOn c ε
  g_whole := fun _ _ _ => rfl
  g_periodic := by intro h; cases h
  g_singular := by intro h; cases h
  g_laplacian := by intro h; cases h
  g_mean := by intro h; cases h
  K_eq := fun x hx => whole_K_eq c ε x hx


/-! ## Gate G0 sanity additions: block sizes and an admissible initial density -/
/-- Block size: `k N = ⌊N^{1/5}⌋`. -/
theorem exists_blockSize : ∃ k : ℕ → ℕ, (∀ N, k N ≤ N) ∧ (∀ N, 1 ≤ N → 1 ≤ k N) ∧
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) := by
  refine ⟨fun N => ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊, ?_, ?_, ?_⟩
  · intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have key : ((⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      refine (Nat.floor_le hN).trans ?_
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp
      · exact Real.rpow_le_self_of_one_le (by exact_mod_cast hpos) (by norm_num)
    exact_mod_cast key
  · intro N hN
    apply Nat.le_floor
    exact_mod_cast Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  · have hbig : (fun N : ℕ => ((⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ : ℕ) : ℝ)) =O[atTop]
        (fun N : ℕ => (N : ℝ) ^ (1 / 5 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      refine Filter.Eventually.of_forall fun N => ?_
      have hN : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hN, one_mul]
      exact (Nat.floor_le hN)
    refine hbig.trans_isLittleO ?_
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(3 / 25 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 25)).comp tendsto_natCast_atTop_atTop
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · exact (eventually_gt_atTop 0).mono fun N hN h =>
        absurd h (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne'
    · refine Tendsto.congr' ?_ hlim
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [← Real.rpow_sub (by exact_mod_cast hN)]
      norm_num

/-- The box `{0 < x_i < 1/2}` in position space. -/
def smallBox : Set Pos := {x | ∀ i, 0 < x i ∧ x i < 1 / 2}

theorem smallBox_isOpen : IsOpen smallBox := by
  have : smallBox = ⋂ i : Fin 3, ({x : Pos | 0 < x i} ∩ {x : Pos | x i < 1 / 2}) := by
    ext x; simp [smallBox, forall_and]
  rw [this]
  refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  · exact isOpen_lt (EuclideanSpace.proj i).continuous continuous_const

theorem smallBox_subset_cell (G : Geometry) : smallBox ⊆ G.cell := by
  intro x hx
  cases G
  · simp [Geometry.cell]
  · intro i
    exact ⟨(hx i).1.le, (hx i).2.trans (by norm_num)⟩

theorem point_mem : (WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)) : Pos) ∈ smallBox := by
  intro i
  simp
  norm_num

theorem point_mem_ball :
    (WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)) : Pos) ∈ Metric.ball (0 : Pos) 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
  simp
  norm_num


/-- The velocity-and-position box `S = (smallBox ∩ ball) × ball` in phase space, of positive finite
volume. -/
noncomputable def witnessSet : Set Phase := (smallBox ∩ Metric.ball (0 : Pos) 1) ×ˢ Metric.ball (0 : Pos) 1

theorem witnessSet_isOpen : IsOpen witnessSet :=
  (smallBox_isOpen.inter Metric.isOpen_ball).prod Metric.isOpen_ball

theorem witnessSet_pos : 0 < (volume : Measure Phase) witnessSet := by
  refine (witnessSet_isOpen).measure_pos _ ⟨(WithLp.toLp 2 (fun _ : Fin 3 => (1 / 4 : ℝ)), 0), ?_⟩
  exact ⟨⟨point_mem, point_mem_ball⟩, Metric.mem_ball_self one_pos⟩

theorem witnessSet_lt_top : (volume : Measure Phase) witnessSet < ⊤ := by
  have hsub : witnessSet ⊆ Metric.ball (0 : Pos) 1 ×ˢ Metric.ball (0 : Pos) 1 :=
    Set.prod_mono Set.inter_subset_right le_rfl
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

/-- A bounded initial density with compact support: `f = 1_S / vol(S)` with `S` as above. It lies
in the class `IsInitialDensity G α Mα Λ` for both geometries, with `Mα = e^α` and `Λ = 1/vol(S)`. -/
theorem exists_initialDensity (G : Geometry) {α : ℝ} (hα : 0 < α) :
    ∃ Mα Λ : ℝ, ∃ f : Phase → ℝ, IsInitialDensity G α Mα Λ f := by
  set Z : ℝ := (volume witnessSet).toReal with hZdef
  have hZ : 0 < Z := ENNReal.toReal_pos witnessSet_pos.ne' witnessSet_lt_top.ne
  have hZfin : ENNReal.ofReal Z = volume witnessSet := ENNReal.ofReal_toReal witnessSet_lt_top.ne
  have hSm : MeasurableSet witnessSet := witnessSet_isOpen.measurableSet
  refine ⟨Real.exp α, 1 / Z, witnessSet.indicator (fun _ => 1 / Z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.indicator hSm
  · intro z
    exact Set.indicator_nonneg (fun _ _ => by positivity) z
  · intro z
    unfold Set.indicator
    split_ifs <;> simp [hZ.le]
  · intro z hz
    apply Set.indicator_of_notMem
    intro hzS
    apply hz
    refine ⟨smallBox_subset_cell G hzS.1.1, Set.mem_univ _⟩
  · have hpt : ∀ z : Phase, ENNReal.ofReal (witnessSet.indicator (fun _ => 1 / Z) z)
        = witnessSet.indicator (fun _ => ENNReal.ofReal (1 / Z)) z := by
      intro z
      unfold Set.indicator
      split_ifs <;> simp
    simp only [hpt]
    rw [lintegral_indicator_const hSm, ← hZfin, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hZ.ne', ENNReal.ofReal_one]
  · have hpt : ∀ z : Phase, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) *
        witnessSet.indicator (fun _ => 1 / Z) z)
        ≤ witnessSet.indicator (fun _ => ENNReal.ofReal (Real.exp α * (1 / Z))) z := by
      intro z
      unfold Set.indicator
      split_ifs with hzS
      · apply ENNReal.ofReal_le_ofReal
        have hv : ‖z.2‖ < 1 := mem_ball_zero_iff.mp hzS.2
        have hv0 : 0 ≤ ‖z.2‖ := norm_nonneg _
        have h1 : ‖z.2‖ ^ 2 ≤ 1 := by nlinarith
        have h2 : Real.exp (α * ‖z.2‖ ^ 2) ≤ Real.exp α :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h3 : (0 : ℝ) ≤ 1 / Z := by positivity
        exact mul_le_mul_of_nonneg_right h2 h3
      · simp
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * witnessSet.indicator (fun _ => 1 / Z) z)
        ≤ ∫⁻ z, witnessSet.indicator (fun _ => ENNReal.ofReal (Real.exp α * (1 / Z))) z :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp α * (1 / Z)) * volume witnessSet :=
          lintegral_indicator_const hSm _
      _ = ENNReal.ofReal (Real.exp α) := by
          rw [← hZfin, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp

end VPFPChaos
