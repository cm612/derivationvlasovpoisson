module

public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.Measures
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Explicit bump/test family for the tube lower bound (`lem:tubes`)

This module is the geometric support layer of `lem:tubes`
(`Coulomb-subcritical-rev1.tex`, lines 2325–2358). It constructs the
explicit grid bump family described in the proof (lines 2337–2348):
an interior smooth bump rescaled by `m^3` and placed on every cube of
side `1/m` in a fixed grid box in the six-dimensional phase space
`Phase = ℝ³ × ℝ³`.

Declarations:

* `bumpBeta` : a fixed one-dimensional `C^∞` bump on `[-1/2, 1/2]`;
* `bumpShape` : the six-fold product shape on `Fin 6 → ℝ`;
* `phaseCoordCLM`, `phaseLinear` : the six phase-space coordinate
  functionals;
* `tubeBump` : the unscaled bump `m^3 * bumpShape (m * coord - k)` on
  the cube indexed by `k : Fin 6 → ℤ`;
* `GridIndex R m` and `gridBump` : the finite grid family of cubes inside
  the fixed box `[-R/m, R/m]^6` (a grid box of side `2R`), with cardinality
  `(2 R m + 1)^6 = O_R(m^6)`;
* `centredTubeBump` : the `μ`-mean-zero version of a bump against a
  probability measure `μ` (in the application `μ = f_0 dz`);
* `cbSeminorm`, `cbNorm` : total `C_b^j` seminorm/norm and the scaling
  bound `C_j m^{3+j}` for `tubeBump` and `centredTubeBump`.

All definitions are total. The quantitative derivative bounds are stated for
every `m : ℕ` and every integer cube index `k`; positivity on the interior of
the cube requires `1 ≤ m`. The module does not state `lem:tubes`, the
Gram-matrix inverse square root, the threshold `m_0`, or the Schatten
absorption; those belong to `RieszChaos/Loss/Tubes.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ContDiff BigOperators

namespace RieszChaos

/-! ## A fixed one-dimensional smooth bump -/

/-- The fixed one-dimensional `C^∞` bump `β(t) = smoothTransition (1 - 4 t^2)`.
It equals `1` at `t = 0`, is zero for `|t| ≥ 1/2`, and takes values in `[0, 1]`.
(TeX 2337–2342: "a fixed smooth non-negative non-zero interior bump".) -/
noncomputable def bumpBeta (t : ℝ) : ℝ := Real.smoothTransition (1 - 4 * t ^ 2)

lemma bumpBeta_zero : bumpBeta 0 = 1 := by
  unfold bumpBeta
  norm_num

lemma bumpBeta_nonneg (t : ℝ) : 0 ≤ bumpBeta t := Real.smoothTransition.nonneg _

lemma bumpBeta_le_one (t : ℝ) : bumpBeta t ≤ 1 := Real.smoothTransition.le_one _

lemma bumpBeta_pos_of_lt_half (t : ℝ) (h : |t| < 1/2) : 0 < bumpBeta t := by
  unfold bumpBeta
  apply Real.smoothTransition.pos_of_pos
  have h2 : t ^ 2 < 1/4 := by
    nlinarith [sq_abs t, sq_nonneg (1/2 - |t|), abs_nonneg t]
  nlinarith

lemma bumpBeta_eq_zero_of_half_le_abs (t : ℝ) (h : (1/2 : ℝ) ≤ |t|) : bumpBeta t = 0 := by
  unfold bumpBeta
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : (1/4 : ℝ) ≤ t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1/2)]
  nlinarith

lemma contDiff_bumpBeta : ContDiff ℝ ∞ bumpBeta := by
  unfold bumpBeta
  fun_prop

lemma hasCompactSupport_bumpBeta : HasCompactSupport bumpBeta := by
  have hIcc : IsCompact (Set.Icc (-1/2 : ℝ) (1/2)) := isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact hIcc
  intro t ht
  simp only [Function.mem_support, Set.mem_Icc] at ht ⊢
  constructor
  · by_contra h
    have h' : (1/2 : ℝ) ≤ |t| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact ht (bumpBeta_eq_zero_of_half_le_abs t h')
  · by_contra h
    have h' : (1/2 : ℝ) ≤ |t| := by
      rw [abs_of_pos (by linarith)]
      linarith
    exact ht (bumpBeta_eq_zero_of_half_le_abs t h')

lemma hasCompactSupport_iteratedDeriv_bumpBeta (j : ℕ) :
    HasCompactSupport (iteratedDeriv j bumpBeta) := by
  induction j with
  | zero => simpa using hasCompactSupport_bumpBeta
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-! ## The six-dimensional product bump shape -/

/-- The product bump shape on `Fin 6 → ℝ`:
`bumpShape u = ∏_{i=1}^6 β(u_i)`. Its support is contained in
`[-1/2, 1/2]^6`, where it is bounded by `1` and equals `1` at the origin. -/
noncomputable def bumpShape (u : Fin 6 → ℝ) : ℝ := ∏ i : Fin 6, bumpBeta (u i)

lemma bumpShape_apply (u : Fin 6 → ℝ) :
    bumpShape u = ∏ i : Fin 6, bumpBeta (u i) := rfl

lemma bumpShape_zero_apply : bumpShape (0 : Fin 6 → ℝ) = 1 := by
  simp [bumpShape, bumpBeta_zero]

lemma bumpShape_nonneg (u : Fin 6 → ℝ) : 0 ≤ bumpShape u :=
  Finset.prod_nonneg fun i _ => bumpBeta_nonneg (u i)

lemma bumpShape_le_one (u : Fin 6 → ℝ) : bumpShape u ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => bumpBeta_nonneg (u i)) (fun i _ => bumpBeta_le_one (u i))

lemma bumpShape_pos_of_forall_lt_half (u : Fin 6 → ℝ)
    (hu : ∀ i, |u i| < 1/2) : 0 < bumpShape u :=
  Finset.prod_pos fun i _ => bumpBeta_pos_of_lt_half (u i) (hu i)

lemma bumpShape_eq_zero_of_coord_half_le (u : Fin 6 → ℝ) (i : Fin 6)
    (hi : (1/2 : ℝ) ≤ |u i|) : bumpShape u = 0 := by
  classical
  exact Finset.prod_eq_zero (Finset.mem_univ i) (bumpBeta_eq_zero_of_half_le_abs (u i) hi)

lemma contDiff_bumpShape : ContDiff ℝ ∞ bumpShape := by
  unfold bumpShape
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
      ContDiff ℝ ∞ (fun u : Fin 6 → ℝ => bumpBeta (u i)) := by
    intro i _
    exact contDiff_bumpBeta.comp (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) i)
  exact contDiff_prod h

lemma hasCompactSupport_bumpShape : HasCompactSupport bumpShape := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (-1/2 : ℝ) (1/2))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro u hu
  simp only [Function.mem_support] at hu
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro i
  constructor
  · by_contra h
    have h' : (1/2 : ℝ) ≤ |u i| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact hu (bumpShape_eq_zero_of_coord_half_le u i h')
  · by_contra h
    have h' : (1/2 : ℝ) ≤ |u i| := by
      rw [abs_of_pos (by linarith)]
      linarith
    exact hu (bumpShape_eq_zero_of_coord_half_le u i h')



/-! ## Phase-space coordinates and the tube bump -/

/-- The six phase-space coordinate functionals `z ↦ (x_i)` (`i < 3`) and
`z ↦ (v_{i-3})` (`i ≥ 3`), where `z = (x, v) ∈ Phase = ℝ³ × ℝ³`. -/
noncomputable def phaseCoordCLM : Fin 6 → (Phase →L[ℝ] ℝ) :=
  ![ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Pos Pos),
     (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Pos Pos),
     (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ Pos Pos),
     (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos),
     (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos),
     (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ Pos Pos) ]

lemma phaseCoordCLM_apply (i : Fin 6) (z : Phase) :
    phaseCoordCLM i z =
      if h : i.1 < 3 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1 - 3, by omega⟩ := by
  fin_cases i <;> simp [phaseCoordCLM]

/-- The bundled coordinate map `Phase →L[ℝ] (Fin 6 → ℝ)`,
`z ↦ (x_0, x_1, x_2, v_0, v_1, v_2)`. Its operator norm is finite and
depends only on the fixed coordinate system. -/
noncomputable def phaseLinear : Phase →L[ℝ] (Fin 6 → ℝ) :=
  ContinuousLinearMap.pi phaseCoordCLM

@[simp]
lemma phaseLinear_apply (z : Phase) (i : Fin 6) :
    phaseLinear z i = phaseCoordCLM i z := rfl

lemma norm_phaseLinear_le :
    ‖phaseLinear‖ ≤ ∑ i : Fin 6, ‖phaseCoordCLM i‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro z
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg z))]
  intro i
  calc ‖phaseLinear z i‖ = ‖phaseCoordCLM i z‖ := by rw [phaseLinear_apply]
    _ ≤ ‖phaseCoordCLM i‖ * ‖z‖ := (phaseCoordCLM i).le_opNorm z
    _ ≤ (∑ j : Fin 6, ‖phaseCoordCLM j‖) * ‖z‖ := by
        gcongr
        exact Finset.single_le_sum (fun j _ => norm_nonneg (phaseCoordCLM j)) (Finset.mem_univ i)

/-- The constant `K₀ = ∑_{i<6} ‖phaseCoordCLM i‖`, measuring the fixed
phase-space coordinate system. It enters only through absolute constants. -/
noncomputable def phaseCoordConst : ℝ := ∑ i : Fin 6, ‖phaseCoordCLM i‖

lemma phaseCoordConst_nonneg : 0 ≤ phaseCoordConst :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_phaseLinear_le_phaseCoordConst : ‖phaseLinear‖ ≤ phaseCoordConst :=
  norm_phaseLinear_le

/-- The unscaled grid bump on the cube indexed by `k : Fin 6 → ℤ` at
resolution `m`:
`tubeBump m k z = m^3 * ∏_i β(m * (coord_i z) - k_i)`.
Its support is the open cube `|m * coord_i z - k_i| < 1/2`, of side `1/m`
in each of the six coordinates. (TeX 2337–2342.) -/
noncomputable def tubeBump (m : ℕ) (k : Fin 6 → ℤ) (z : Phase) : ℝ :=
  (m : ℝ) ^ 3 *
    bumpShape ((m : ℝ) • phaseLinear z - fun i : Fin 6 => (k i : ℝ))

lemma tubeBump_apply (m : ℕ) (k : Fin 6 → ℤ) (z : Phase) :
    tubeBump m k z =
      (m : ℝ) ^ 3 * bumpShape (fun i : Fin 6 =>
        (m : ℝ) * phaseCoordCLM i z - (k i : ℝ)) := by
  rfl

lemma tubeBump_nonneg (m : ℕ) (k : Fin 6 → ℤ) (z : Phase) :
    0 ≤ tubeBump m k z := by
  rw [tubeBump_apply]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (bumpShape_nonneg _)

lemma tubeBump_le_amp (m : ℕ) (k : Fin 6 → ℤ) (z : Phase) :
    tubeBump m k z ≤ (m : ℝ) ^ 3 := by
  rw [tubeBump_apply]
  have h0 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg m) 3
  nlinarith [bumpShape_nonneg (fun i : Fin 6 => (m : ℝ) * phaseCoordCLM i z - (k i : ℝ)),
    bumpShape_le_one (fun i : Fin 6 => (m : ℝ) * phaseCoordCLM i z - (k i : ℝ))]

/-- The open cube supporting the bump indexed by `k` at resolution `m`. -/
def inOpenCube (m : ℕ) (k : Fin 6 → ℤ) (z : Phase) : Prop :=
  ∀ i : Fin 6, |(m : ℝ) * phaseCoordCLM i z - (k i : ℝ)| < 1/2

lemma tubeBump_eq_zero_of_not_inOpenCube (m : ℕ) (k : Fin 6 → ℤ) (z : Phase)
    (h : ¬ inOpenCube m k z) : tubeBump m k z = 0 := by
  rw [tubeBump_apply]
  have h' : ∃ i : Fin 6, (1/2 : ℝ) ≤ |(m : ℝ) * phaseCoordCLM i z - (k i : ℝ)| := by
    simpa [inOpenCube, not_forall, not_lt] using h
  obtain ⟨i, hi⟩ := h'
  rw [bumpShape_eq_zero_of_coord_half_le _ i hi, mul_zero]

lemma tubeBump_ne_zero_imp_inOpenCube (m : ℕ) (k : Fin 6 → ℤ) (z : Phase)
    (h : tubeBump m k z ≠ 0) : inOpenCube m k z := by
  by_contra hc
  exact h (tubeBump_eq_zero_of_not_inOpenCube m k z hc)

lemma tubeBump_pos_of_inOpenCube {m : ℕ} (hm : 0 < m) (k : Fin 6 → ℤ) (z : Phase)
    (h : inOpenCube m k z) : 0 < tubeBump m k z := by
  rw [tubeBump_apply]
  have hm3 : (0 : ℝ) < (m : ℝ) ^ 3 := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  exact mul_pos hm3 (bumpShape_pos_of_forall_lt_half _ h)

lemma contDiff_tubeBump (m : ℕ) (k : Fin 6 → ℤ) :
    ContDiff ℝ ∞ (tubeBump m k) := by
  have h1 : ContDiff ℝ ∞ (fun z : Phase => (m : ℝ) • phaseLinear z) :=
    (contDiff_const_smul (n := ∞) (𝕜 := ℝ) (F := Fin 6 → ℝ) (m : ℝ)).comp
      (ContinuousLinearMap.contDiff phaseLinear)
  have hlin : ContDiff ℝ ∞ (fun z : Phase =>
      (m : ℝ) • phaseLinear z - fun i : Fin 6 => (k i : ℝ)) :=
    h1.sub contDiff_const
  have h := contDiff_bumpShape.comp hlin
  change ContDiff ℝ ∞ (fun z : Phase =>
    (m : ℝ) ^ 3 * bumpShape ((m : ℝ) • phaseLinear z - fun i : Fin 6 => (k i : ℝ)))
  exact contDiff_const.mul h



/-! ## The finite grid family and its cardinality -/

/-- The finite index set of grid cubes of side `1/m` inside the box
`[-R, R]^6` in the six phase-space coordinates. Each coordinate index is an
integer in `[-R m, R m]`, encoded as an element of `Fin (2 R m + 1)`.
(TeX 2337–2338: "a fixed grid box ... on each cube of side `1/m`".) -/
abbrev GridIndex (R m : ℕ) : Type := Fin 6 → Fin (2 * R * m + 1)

/-- The integer coordinate of the grid cube indexed by `j : GridIndex R m`:
the cube is `|m * coord_i z - gridOffset j i| < 1/2`, centred at
`gridOffset j i / m` in coordinate `i`. -/
def gridOffset {R m : ℕ} (j : GridIndex R m) (i : Fin 6) : ℤ :=
  ((j i : ℕ) : ℤ) - ((R * m : ℕ) : ℤ)

lemma gridOffset_mem {R m : ℕ} (j : GridIndex R m) (i : Fin 6) :
    -((R * m : ℕ) : ℤ) ≤ gridOffset j i ∧ gridOffset j i ≤ (R * m : ℕ) := by
  unfold gridOffset
  have hle : (j i : ℕ) ≤ 2 * (R * m) := by
    have := (j i).isLt
    have h2 : 2 * R * m = 2 * (R * m) := by ring
    omega
  have hleZ : ((j i : ℕ) : ℤ) ≤ 2 * ((R * m : ℕ) : ℤ) := by
    have h1 : ((j i : ℕ) : ℤ) ≤ ((2 * (R * m) : ℕ) : ℤ) := by exact_mod_cast hle
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  have h0 : (0 : ℤ) ≤ ((j i : ℕ) : ℤ) := by positivity
  constructor <;> omega

/-- The grid bump on the cube indexed by `j : GridIndex R m`. -/
noncomputable def gridBump (R m : ℕ) (j : GridIndex R m) : Phase → ℝ :=
  tubeBump m (gridOffset j)

theorem card_gridIndex (R m : ℕ) :
    Fintype.card (GridIndex R m) = (2 * R * m + 1) ^ 6 := by
  simp [GridIndex, Fintype.card_pi, Fintype.card_fin]

theorem card_gridIndex_le (R m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (GridIndex R m) ≤ (2 * R + 1) ^ 6 * m ^ 6 := by
  rw [card_gridIndex]
  have h : 2 * R * m + 1 ≤ (2 * R + 1) * m := by
    have hm1 : m = 1 + (m - 1) := by omega
    nlinarith
  have hp := pow_le_pow_left₀ (Nat.zero_le (2 * R * m + 1)) h 6
  simpa [mul_pow] using hp

/-! ## Disjoint supports of distinct grid bumps -/

lemma one_le_abs_int_cast_sub {a b : ℤ} (h : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  have hz : a - b ≠ 0 := sub_ne_zero.mpr h
  have h1 : (1 : ℤ) ≤ |a - b| := Int.one_le_abs hz
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|a - b| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs, Int.cast_sub] using h2

/-- Distinct grid bumps have pointwise zero product: their open cube supports
are disjoint because integer cube offsets differ by at least one. -/
theorem tubeBump_mul_eq_zero_of_ne (m : ℕ) (k k' : Fin 6 → ℤ) (hk : k ≠ k') (z : Phase) :
    tubeBump m k z * tubeBump m k' z = 0 := by
  by_contra hprod
  have hboth := mul_ne_zero_iff.mp hprod
  have hk1 := tubeBump_ne_zero_imp_inOpenCube m k z hboth.1
  have hk2 := tubeBump_ne_zero_imp_inOpenCube m k' z hboth.2
  have hne : ∃ i : Fin 6, k i ≠ k' i := by
    by_contra hcon
    apply hk
    funext i
    by_contra hi
    exact hcon ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hne
  have h1 : |(m : ℝ) * phaseCoordCLM i z - (k i : ℝ)| < 1/2 := hk1 i
  have h2 : |(m : ℝ) * phaseCoordCLM i z - (k' i : ℝ)| < 1/2 := hk2 i
  have htri : |(k i : ℝ) - (k' i : ℝ)| ≤
      |(m : ℝ) * phaseCoordCLM i z - (k i : ℝ)| +
        |(m : ℝ) * phaseCoordCLM i z - (k' i : ℝ)| := by
    calc |(k i : ℝ) - (k' i : ℝ)|
        = |((k i : ℝ) - (m : ℝ) * phaseCoordCLM i z) -
            ((k' i : ℝ) - (m : ℝ) * phaseCoordCLM i z)| := by ring_nf
      _ ≤ |(k i : ℝ) - (m : ℝ) * phaseCoordCLM i z| +
            |(k' i : ℝ) - (m : ℝ) * phaseCoordCLM i z| := abs_sub _ _
      _ = |(m : ℝ) * phaseCoordCLM i z - (k i : ℝ)| +
            |(m : ℝ) * phaseCoordCLM i z - (k' i : ℝ)| := by
          rw [abs_sub_comm (k i : ℝ), abs_sub_comm (k' i : ℝ)]
  have hge := one_le_abs_int_cast_sub hi
  linarith

theorem gridBump_mul_eq_zero_of_ne {R m : ℕ} (j j' : GridIndex R m) (hj : j ≠ j') (z : Phase) :
    gridBump R m j z * gridBump R m j' z = 0 := by
  classical
  have hk : gridOffset j ≠ gridOffset j' := by
    intro h
    apply hj
    funext i
    have hi := congrFun h i
    unfold gridOffset at hi
    -- `hi` says ((j i : ℕ) : ℤ) - Rm = ((j' i : ℕ) : ℤ) - Rm
    apply Fin.ext
    omega
  exact tubeBump_mul_eq_zero_of_ne m _ _ hk z

/-- Distinct (unscaled) tube bumps are orthogonal with respect to any measure:
their pointwise product vanishes. -/
lemma integral_tubeBump_mul_eq_zero (μ : Measure Phase) (m : ℕ) {k k' : Fin 6 → ℤ}
    (hk : k ≠ k') : ∫ z, tubeBump m k z * tubeBump m k' z ∂μ = 0 := by
  have hzero : (fun z : Phase => tubeBump m k z * tubeBump m k' z) = fun _ => (0 : ℝ) :=
    funext (tubeBump_mul_eq_zero_of_ne m k k' hk)
  rw [hzero]
  simp

/-- Distinct grid bumps are orthogonal with respect to any measure. -/
lemma integral_gridBump_mul_eq_zero (μ : Measure Phase) {R m : ℕ}
    {j j' : GridIndex R m} (hj : j ≠ j') :
    ∫ z, gridBump R m j z * gridBump R m j' z ∂μ = 0 := by
  have hzero : (fun z : Phase => gridBump R m j z * gridBump R m j' z) = fun _ => (0 : ℝ) :=
    funext (gridBump_mul_eq_zero_of_ne j j' hj)
  rw [hzero]
  simp



/-! ## Quantitative derivative bounds (`C_b^j = O_j(m^{3+j})`) -/

/-- Uniform bounds on the iterated derivatives of the fixed shape `bumpShape`. -/
lemma exists_bumpShape_derivBound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ u : Fin 6 → ℝ,
      ‖iteratedFDeriv ℝ i bumpShape u‖ ≤ C :=
  hasCompactSupport_bumpShape.exists_bound_iteratedFDeriv contDiff_bumpShape j

/-- `C_b^j` scaling bound for the tube bump: for every `j` there is `C_j ≥ 0`
(depending only on the fixed bump shape and the fixed phase coordinates) such
that for all resolutions `m`, all integer cube indices `k`, and all `z`,
`‖iteratedFDeriv ℝ j (tubeBump m k) z‖ ≤ C_j * m ^ (3 + j)`.
This is the `‖φ_a‖_{C_b^j} ≲_j m^{3+j}` bound of TeX 2330–2333, before
centring and Gram orthonormalisation. -/
theorem exists_tubeBump_derivBound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (k : Fin 6 → ℤ) (z : Phase),
      ‖iteratedFDeriv ℝ j (tubeBump m k) z‖ ≤ C * (m : ℝ) ^ (3 + j) := by
  obtain ⟨C, hC0, hC⟩ := exists_bumpShape_derivBound j
  refine ⟨C * phaseCoordConst ^ j, mul_nonneg hC0 (pow_nonneg phaseCoordConst_nonneg j), ?_⟩
  intro m k z
  let kv : Fin 6 → ℝ := fun i => (k i : ℝ)
  let G : (Fin 6 → ℝ) → ℝ := fun u => bumpShape (u - kv)
  let g : Phase →L[ℝ] (Fin 6 → ℝ) := (m : ℝ) • phaseLinear
  let L : ℝ →L[ℝ] ℝ := ((m : ℝ) ^ 3) • ContinuousLinearMap.id ℝ ℝ
  have hGcont : ContDiff ℝ ∞ G := by
    have hsub : ContDiff ℝ ∞ (fun u : Fin 6 → ℝ => u - kv) :=
      contDiff_id.sub contDiff_const
    exact contDiff_bumpShape.comp hsub
  have hGbound : ∀ i ≤ j, ∀ u : Fin 6 → ℝ, ‖iteratedFDeriv ℝ i G u‖ ≤ C := by
    intro i hi u
    have hsub : iteratedFDeriv ℝ i G u = iteratedFDeriv ℝ i bumpShape (u - kv) := by
      have := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := bumpShape) i kv u
      simpa [G] using this
    rw [hsub]
    exact hC i hi (u - kv)
  have hfun : tubeBump m k = L ∘ (G ∘ g) := by
    funext w
    simp [L, G, g, kv, tubeBump]
  have hcompEq : iteratedFDeriv ℝ j (G ∘ g) z =
      (iteratedFDeriv ℝ j G (g z)).compContinuousLinearMap (fun _ : Fin j => g) :=
    g.iteratedFDeriv_comp_right (f := G) hGcont z (by simp : ((j : ℕ∞ω) ≤ ∞))
  have hgBound : ‖g‖ ≤ (m : ℝ) * phaseCoordConst := by
    dsimp [g]
    rw [norm_smul]
    have hmnorm : ‖(m : ℝ)‖ = (m : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hmnorm]
    exact mul_le_mul_of_nonneg_left norm_phaseLinear_le_phaseCoordConst (Nat.cast_nonneg m)
  have hcompBound : ‖iteratedFDeriv ℝ j (G ∘ g) z‖ ≤
      C * ((m : ℝ) * phaseCoordConst) ^ j := by
    rw [hcompEq]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ‖iteratedFDeriv ℝ j G (g z)‖ ≤ C := hGbound j le_rfl (g z)
    have h2 : ‖g‖ ^ j ≤ ((m : ℝ) * phaseCoordConst) ^ j :=
      pow_le_pow_left₀ (norm_nonneg g) hgBound j
    simpa [mul_assoc] using mul_le_mul h1 h2 (pow_nonneg (norm_nonneg g) j) hC0
  have hLbound : ‖L‖ ≤ (m : ℝ) ^ 3 := by
    dsimp [L]
    rw [norm_smul]
    have hid : ‖(ContinuousLinearMap.id ℝ ℝ)‖ = 1 := by simp
    rw [hid, mul_one, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3))
  have hLcomp : ‖iteratedFDeriv ℝ j (tubeBump m k) z‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ j (G ∘ g) z‖ := by
    rw [hfun]
    exact L.norm_iteratedFDeriv_comp_left (f := G ∘ g)
      ((hGcont.comp (ContinuousLinearMap.contDiff g)).contDiffAt)
      (by simp : ((j : ℕ∞ω) ≤ ∞))
  calc ‖iteratedFDeriv ℝ j (tubeBump m k) z‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (G ∘ g) z‖ := hLcomp
    _ ≤ (m : ℝ) ^ 3 * (C * ((m : ℝ) * phaseCoordConst) ^ j) := by
        exact mul_le_mul hLbound hcompBound (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg m) 3)
    _ = C * phaseCoordConst ^ j * (m : ℝ) ^ (3 + j) := by
        rw [mul_pow, pow_add]
        ring



/-! ## `C_b^j` seminorm and norm -/

/-- The `C^j` seminorm of the `j`-th derivative of `f : Phase → ℝ`,
`cbSeminorm j f = sup_z ‖iteratedFDeriv ℝ j f z‖`. This is a total real-valued
definition (`sSup` of an empty or unbounded set takes its junk value); on the
bump family below the range is bounded and the indicated bound is proved. -/
noncomputable def cbSeminorm (j : ℕ) (f : Phase → ℝ) : ℝ :=
  sSup (Set.range fun z : Phase => ‖iteratedFDeriv ℝ j f z‖)

/-- The `C_b^j` norm, defined as the sum of the `C^k` seminorms for `k ≤ j`.
It is total; the scaling bound `C_j m^{3+j}` is proved below. -/
noncomputable def cbNorm (j : ℕ) (f : Phase → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), cbSeminorm k f

lemma cbSeminorm_le_of_bound {k : ℕ} {f : Phase → ℝ} {B : ℝ}
    (hB : ∀ z : Phase, ‖iteratedFDeriv ℝ k f z‖ ≤ B) :
    cbSeminorm k f ≤ B := by
  unfold cbSeminorm
  exact csSup_le (Set.range_nonempty _) (by rintro b ⟨z, rfl⟩; exact hB z)

lemma cbNorm_le_sum {j : ℕ} {f : Phase → ℝ} {B : ℕ → ℝ}
    (hB : ∀ k ≤ j, cbSeminorm k f ≤ B k) :
    cbNorm j f ≤ ∑ k ∈ Finset.range (j + 1), B k := by
  unfold cbNorm
  refine Finset.sum_le_sum fun k hk => hB k ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

/-- `C_b^j` scaling bound for the tube bump: for every `j` there is a
constant `C_j` (depending only on `j` and the fixed bump shape) with
`cbNorm j (tubeBump m k) ≤ C_j * m ^ (3 + j)` for all `m ≥ 1` and all integer
cube indices `k`. This quantifies the `‖φ_a‖_{C_b^j} ≲_j m^{3+j}` assertion
of TeX 2330–2333 at the level of the unscaled bumps. -/
theorem exists_cbNorm_tubeBump_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (k : Fin 6 → ℤ),
      1 ≤ m → cbNorm j (tubeBump m k) ≤ C * (m : ℝ) ^ (3 + j) := by
  classical
  choose C hC0 hC using fun i : ℕ => exists_tubeBump_derivBound i
  refine ⟨∑ i ∈ Finset.range (j + 1), C i, Finset.sum_nonneg fun i _ => hC0 i, ?_⟩
  intro m k hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine (cbNorm_le_sum (B := fun i => C i * (m : ℝ) ^ (3 + j)) ?_).trans_eq ?_
  · intro i hi
    have hbound : ∀ z : Phase, ‖iteratedFDeriv ℝ i (tubeBump m k) z‖ ≤
        C i * (m : ℝ) ^ (3 + j) := by
      intro z
      refine (hC i m k z).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmR (by omega)) (hC0 i)
    exact cbSeminorm_le_of_bound hbound
  · rw [← Finset.sum_mul]

/-! ## Centring against a probability measure (`f_0 dz` in the application) -/

/-- The `μ`-centred bump: subtract the `μ`-mean of `tubeBump m k` so that the
result has `μ`-integral zero. For `μ = f_0 dz` this is the centring against
`f_0` of TeX 2352–2354. The definition is total for every measure `μ`. -/
noncomputable def centredTubeBump (μ : Measure Phase) (m : ℕ) (k : Fin 6 → ℤ) :
    Phase → ℝ :=
  fun z => tubeBump m k z - ∫ w, tubeBump m k w ∂μ

lemma integrable_tubeBump (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ) (k : Fin 6 → ℤ) : Integrable (tubeBump m k) μ := by
  refine Integrable.of_bound (contDiff_tubeBump m k).continuous.aestronglyMeasurable
    ((m : ℝ) ^ 3) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (tubeBump_nonneg m k z)]
  exact tubeBump_le_amp m k z

lemma integral_centredTubeBump {μ : Measure Phase} [IsProbabilityMeasure μ]
    (m : ℕ) (k : Fin 6 → ℤ) :
    ∫ z, centredTubeBump μ m k z ∂μ = 0 := by
  have hint := integrable_tubeBump μ m k
  have hconst : Integrable (fun _ : Phase => ∫ w, tubeBump m k w ∂μ) μ :=
    integrable_const _
  unfold centredTubeBump
  rw [integral_sub hint hconst]
  have hprob : μ.real Set.univ = 1 := by simp
  simp [integral_const, hprob]

/-- Derivative bound for the centred bump. For `j ≥ 1` centring does not change
the `j`-th derivative; for `j = 0` the probability-measure mean is bounded by
`sup |tubeBump| ≤ m^3`. Thus the `C_b^j` scaling order `m^{3+j}` is preserved. -/
theorem exists_centredTubeBump_derivBound {μ : Measure Phase} [IsProbabilityMeasure μ]
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (k : Fin 6 → ℤ) (z : Phase),
      ‖iteratedFDeriv ℝ j (centredTubeBump μ m k) z‖ ≤ C * (m : ℝ) ^ (3 + j) := by
  obtain ⟨C, hC0, hC⟩ := exists_tubeBump_derivBound j
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    refine ⟨2, by norm_num, ?_⟩
    intro m k z
    have hint : Integrable (tubeBump m k) μ := integrable_tubeBump μ m k
    have habs_int : Integrable (fun w : Phase => |tubeBump m k w|) μ := hint.abs
    have hbound : ∀ w : Phase, |tubeBump m k w| ≤ (m : ℝ) ^ 3 := by
      intro w
      rw [abs_of_nonneg (tubeBump_nonneg m k w)]
      exact tubeBump_le_amp m k w
    have hmean : |∫ w, tubeBump m k w ∂μ| ≤ (m : ℝ) ^ 3 := by
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ w, |tubeBump m k w| ∂μ ≤ ∫ _ : Phase, (m : ℝ) ^ 3 ∂μ :=
            integral_mono habs_int (integrable_const _) hbound
        _ = (m : ℝ) ^ 3 := by
            have hprob : μ.real Set.univ = 1 := by simp
            simp [integral_const, hprob]
    have hz : ‖iteratedFDeriv ℝ 0 (centredTubeBump μ m k) z‖ ≤ 2 * (m : ℝ) ^ 3 := by
      rw [norm_iteratedFDeriv_zero]
      have h1 : tubeBump m k z ≤ (m : ℝ) ^ 3 := tubeBump_le_amp m k z
      have h2 : 0 ≤ tubeBump m k z := tubeBump_nonneg m k z
      have h3 : |tubeBump m k z| ≤ (m : ℝ) ^ 3 := by
        rw [abs_of_nonneg h2]; exact h1
      unfold centredTubeBump
      have h4 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg m) 3
      have : |tubeBump m k z - ∫ w, tubeBump m k w ∂μ| ≤
          |tubeBump m k z| + |∫ w, tubeBump m k w ∂μ| := abs_sub _ _
      rw [Real.norm_eq_abs]
      linarith
    simpa using hz
  · refine ⟨C, hC0, ?_⟩
    intro m k z
    have hderiv : iteratedFDeriv ℝ j (centredTubeBump μ m k) z =
        iteratedFDeriv ℝ j (tubeBump m k) z := by
      unfold centredTubeBump
      exact congrFun (iteratedFDeriv_sub_const (𝕜 := ℝ) (i := j) (by omega)
        (f := tubeBump m k) (∫ w, tubeBump m k w ∂μ)) z
    rw [hderiv]
    exact hC m k z



/-! ## Degenerate-resolution and non-vacuity checks -/

/-- At resolution `m = 0` the bump family is identically zero (total definition). -/
@[simp]
lemma tubeBump_zero_m (k : Fin 6 → ℤ) : tubeBump 0 k = 0 := by
  funext z
  simp [tubeBump]

/-- The bump at cube index `k = 0` evaluated at the phase-space origin is
exactly `m^3`; in particular the family is non-zero for every `m ≥ 1`. -/
lemma tubeBump_zero_index_eval (m : ℕ) :
    tubeBump m (fun _ : Fin 6 => (0 : ℤ)) 0 = (m : ℝ) ^ 3 := by
  simp [tubeBump, bumpShape, bumpBeta]

/-- The `C^k` seminorm of the zero function is zero. -/
lemma cbSeminorm_zero (k : ℕ) : cbSeminorm k (0 : Phase → ℝ) = 0 := by
  unfold cbSeminorm
  have h : (Set.range fun z : Phase => ‖iteratedFDeriv ℝ k (0 : Phase → ℝ) z‖) = {0} := by
    ext b
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      simp
    · intro hb
      subst hb
      exact ⟨0, by simp⟩
  rw [h]
  simp

/-- The `C_b^j` norm of the zero function is zero. -/
lemma cbNorm_zero (j : ℕ) : cbNorm j (0 : Phase → ℝ) = 0 := by
  unfold cbNorm
  simp [cbSeminorm_zero]

/-- The grid index set is non-empty for every box radius `R` and resolution `m`,
including `R = 0` and `m = 0`. -/
theorem card_gridIndex_pos (R m : ℕ) : 0 < Fintype.card (GridIndex R m) := by
  rw [card_gridIndex]
  positivity

/-- The centred grid bump indexed by `j : GridIndex R m` against a probability
measure `μ`. -/
noncomputable def centredGridBump (μ : Measure Phase) (R m : ℕ) (j : GridIndex R m) :
    Phase → ℝ :=
  centredTubeBump μ m (gridOffset j)

lemma integral_centredGridBump {μ : Measure Phase} [IsProbabilityMeasure μ]
    (R m : ℕ) (j : GridIndex R m) :
    ∫ z, centredGridBump μ R m j z ∂μ = 0 :=
  integral_centredTubeBump m (gridOffset j)

theorem exists_centredGridBump_derivBound {μ : Measure Phase} [IsProbabilityMeasure μ]
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R m : ℕ) (i : GridIndex R m) (z : Phase),
      ‖iteratedFDeriv ℝ j (centredGridBump μ R m i) z‖ ≤ C * (m : ℝ) ^ (3 + j) := by
  obtain ⟨C, hC0, hC⟩ := exists_centredTubeBump_derivBound (μ := μ) j
  exact ⟨C, hC0, fun R m i z => hC m (gridOffset i) z⟩

end RieszChaos
