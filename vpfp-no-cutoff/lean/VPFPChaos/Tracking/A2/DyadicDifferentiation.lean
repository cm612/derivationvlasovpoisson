module

public import VPFPChaos.Tracking.A2.DyadicCubes
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A2: the dyadic cube containing a point and the dyadic differentiation theorem

We define the unique dyadic cube of the box `[-M, M)^3` containing a point `x` of the box,
and transfer the Lebesgue differentiation theorem to averages over these cubes.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Integer index of the level-`n` cube containing a point of the box. -/
noncomputable def trkA2_cubeIndex (M n : ℕ) (hM : 0 < M) (x : Pos)
    (hx : x ∈ trkA2_box M) : Fin 3 → Fin (2 ^ n) :=
  fun i =>
    have hspos : 0 < trkA2_cubeSide M n := trkA2_cubeSide_pos hM n
    have hxlo : 0 ≤ x i + (M : ℝ) := by linarith [(hx i).1]
    have hratio_nn : 0 ≤ (x i + (M : ℝ)) / trkA2_cubeSide M n :=
      div_nonneg hxlo hspos.le
    ⟨Nat.floor ((x i + (M : ℝ)) / trkA2_cubeSide M n), by
      rw [Nat.floor_lt hratio_nn]
      rw [div_lt_iff₀ hspos]
      have hside : ((2 ^ n : ℕ) : ℝ) * trkA2_cubeSide M n = 2 * (M : ℝ) := by
        unfold trkA2_cubeSide
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
        rw [hcast]
        field_simp [h2]
      rw [hside]
      have := (hx i).2
      linarith⟩

/-- The level-`n` dyadic cube containing `x` (with a default outside the box). -/
noncomputable def trkA2_cubeAt (M n : ℕ) (hM : 0 < M) (x : Pos) : Fin 3 → Fin (2 ^ n) := by
  classical
  exact if hx : x ∈ trkA2_box M then trkA2_cubeIndex M n hM x hx
    else fun _ => ⟨0, by have : 0 < 2 ^ n := pow_pos (by norm_num) n; omega⟩

/-- The cube `trkA2_cubeAt` of a point of the box contains that point. -/
lemma trkA2_mem_cubeAt {M : ℕ} (hM : 0 < M) (n : ℕ) {x : Pos}
    (hx : x ∈ trkA2_box M) :
    x ∈ trkA2_dyadicCube M n (trkA2_cubeAt M n hM x) := by
  classical
  rw [trkA2_cubeAt]
  simp only [dif_pos hx]
  intro i
  have hspos : 0 < trkA2_cubeSide M n := trkA2_cubeSide_pos hM n
  have hxlo : 0 ≤ x i + (M : ℝ) := by linarith [(hx i).1]
  have hratio_nn : 0 ≤ (x i + (M : ℝ)) / trkA2_cubeSide M n :=
    div_nonneg hxlo hspos.le
  have hfloor_le := Nat.floor_le hratio_nn
  have hlt_floor := Nat.lt_floor_add_one ((x i + (M : ℝ)) / trkA2_cubeSide M n)
  constructor
  · have hmul : ((Nat.floor ((x i + (M : ℝ)) / trkA2_cubeSide M n) : ℝ)) *
        trkA2_cubeSide M n ≤ x i + (M : ℝ) := by
      have := mul_le_mul_of_nonneg_right hfloor_le hspos.le
      rwa [div_mul_cancel₀ _ hspos.ne'] at this
    have hfi : ((trkA2_cubeIndex M n hM x hx i : ℕ) : ℝ) =
        (Nat.floor ((x i + (M : ℝ)) / trkA2_cubeSide M n) : ℝ) := rfl
    rw [hfi]
    linarith
  · have hmul : x i + (M : ℝ) <
        (((Nat.floor ((x i + (M : ℝ)) / trkA2_cubeSide M n)) : ℝ) + 1) *
          trkA2_cubeSide M n := by
      have h2 := mul_lt_mul_of_pos_right hlt_floor hspos
      rwa [div_mul_cancel₀ _ hspos.ne'] at h2
    have hfi : ((trkA2_cubeIndex M n hM x hx i : ℕ) : ℝ) =
        (Nat.floor ((x i + (M : ℝ)) / trkA2_cubeSide M n) : ℝ) := rfl
    rw [hfi]
    linarith

/-- The cube containing `x` lies in the closed ball of radius `2 * side M n` around `x`. -/
lemma trkA2_cube_subset_closedBall {M : ℕ} (hM : 0 < M) (n : ℕ) {x : Pos}
    (hx : x ∈ trkA2_box M) :
    trkA2_dyadicCube M n (trkA2_cubeAt M n hM x) ⊆
      closedBall x (2 * trkA2_cubeSide M n) := by
  intro y hy
  have hxmem := trkA2_mem_cubeAt hM n hx
  have hspos : 0 < trkA2_cubeSide M n := trkA2_cubeSide_pos hM n
  set s := trkA2_cubeSide M n with hsdef
  have hcoord : ∀ i : Fin 3, |y i - x i| ≤ s := by
    intro i
    have hyi := hy i
    have hxi := hxmem i
    have hlow : -((M : ℝ)) + ((trkA2_cubeAt M n hM x i : ℕ) : ℝ) * s ≤
        -((M : ℝ)) + ((trkA2_cubeAt M n hM x i : ℕ) : ℝ) * s := le_rfl
    have hylow : -((M : ℝ)) + ((trkA2_cubeAt M n hM x i : ℕ) : ℝ) * s ≤ y i := hyi.1
    have hxlow : -((M : ℝ)) + ((trkA2_cubeAt M n hM x i : ℕ) : ℝ) * s ≤ x i := hxi.1
    have hyup : y i < -((M : ℝ)) + (((trkA2_cubeAt M n hM x i : ℕ) : ℝ) + 1) * s := hyi.2
    have hxup : x i < -((M : ℝ)) + (((trkA2_cubeAt M n hM x i : ℕ) : ℝ) + 1) * s := hxi.2
    rw [abs_sub_comm, abs_le]
    constructor <;> linarith
  have hsq : ∑ i : Fin 3, ‖(y - x) i‖ ^ 2 ≤ 4 * s ^ 2 := by
    have h1 : ∀ i : Fin 3, ‖(y - x) i‖ ^ 2 ≤ s ^ 2 := by
      intro i
      have hi : |y i - x i| ≤ s := hcoord i
      have hsub : (y - x) i = y i - x i := rfl
      rw [hsub, Real.norm_eq_abs]
      have := sq_le_sq' (by linarith [abs_nonneg (y i - x i), hi]) hi
      nlinarith
    calc ∑ i : Fin 3, ‖(y - x) i‖ ^ 2
        ≤ ∑ _i : Fin 3, s ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * s ^ 2 := by simp
      _ ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg s]
  have hnorm : ‖y - x‖ = Real.sqrt (∑ i : Fin 3, ‖(y - x) i‖ ^ 2) :=
    PiLp.norm_eq_of_L2 (y - x)
  rw [mem_closedBall, dist_eq_norm, hnorm]
  calc Real.sqrt (∑ i : Fin 3, ‖(y - x) i‖ ^ 2)
      ≤ Real.sqrt (4 * s ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * s := by
        rw [show (4 : ℝ) * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Real volume of a closed ball in `ℝ³`. -/
lemma trkA2_real_closedBall_volume (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall x r)).toReal = r ^ 3 * (4 * Real.pi / 3) := by
  rw [EuclideanSpace.volume_closedBall_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Comparison of the dyadic cube average with a fixed ball average. -/
lemma trkA2_setAverage_cube_le_ball {M : ℕ} (hM : 0 < M) (n : ℕ)
    {Q : Pos → Pos} (hQ : Integrable Q (volume : Measure Pos)) {x : Pos}
    (hx : x ∈ trkA2_box M) :
    (⨍ y in trkA2_dyadicCube M n (trkA2_cubeAt M n hM x), ‖Q y - Q x‖ ∂(volume : Measure Pos)) ≤
      64 * (⨍ y in closedBall x (2 * trkA2_cubeSide M n),
        ‖Q y - Q x‖ ∂(volume : Measure Pos)) := by
  set s := trkA2_cubeSide M n with hsdef
  have hspos : 0 < s := trkA2_cubeSide_pos hM n
  let C : Set Pos := trkA2_dyadicCube M n (trkA2_cubeAt M n hM x)
  let B : Set Pos := closedBall x (2 * s)
  have hCtop : (volume C) ≠ ⊤ := by
    rw [trkA2_dyadicCube_volume hM n _]
    exact ENNReal.ofReal_ne_top
  have hCvol : (volume C).toReal = s ^ 3 := trkA2_dyadicCube_volume_toReal hM n _
  have hBvol : (volume B).toReal = (2 * s) ^ 3 * (4 * Real.pi / 3) :=
    trkA2_real_closedBall_volume x (by positivity)
  have hBtop : (volume B) ≠ ⊤ := by
    dsimp only [B]
    rw [EuclideanSpace.volume_closedBall_fin_three]
    finiteness
  have hCne : (volume C) ≠ 0 := by
    intro h0
    have hto : (volume C).toReal = 0 := by rw [h0]; simp
    rw [hCvol] at hto
    exact (pow_ne_zero 3 hspos.ne') hto
  have hBne : (volume B) ≠ 0 := by
    intro h0
    have hto : (volume B).toReal = 0 := by rw [h0]; simp
    rw [hBvol] at hto
    have hpos : 0 < (2 * s) ^ 3 * (4 * Real.pi / 3) := by positivity
    exact hpos.ne' hto
  have hCint : IntegrableOn (fun y : Pos => ‖Q y - Q x‖) C (volume : Measure Pos) := by
    have h1 : IntegrableOn Q C (volume : Measure Pos) := hQ.integrableOn
    have h2 : IntegrableOn (fun _ : Pos => Q x) C (volume : Measure Pos) :=
      integrableOn_const hCtop (by simp)
    exact (h1.sub h2).norm
  have hBint : IntegrableOn (fun y : Pos => ‖Q y - Q x‖) B (volume : Measure Pos) := by
    have h1 : IntegrableOn Q B (volume : Measure Pos) := hQ.integrableOn
    have h2 : IntegrableOn (fun _ : Pos => Q x) B (volume : Measure Pos) :=
      integrableOn_const hBtop (by simp)
    exact (h1.sub h2).norm
  have hsub : C ⊆ B := trkA2_cube_subset_closedBall hM n hx
  have hmono : ∫ y in C, ‖Q y - Q x‖ ∂(volume : Measure Pos) ≤
      ∫ y in B, ‖Q y - Q x‖ ∂(volume : Measure Pos) :=
    setIntegral_mono_set hBint (Filter.Eventually.of_forall fun y => norm_nonneg _)
      (Filter.Eventually.of_forall fun y hy => hsub hy)
  have hratio : (volume.real B) / (volume.real C) ≤ 64 := by
    rw [Measure.real_def, Measure.real_def, hBvol, hCvol]
    have hspow : 0 < s ^ 3 := by positivity
    rw [show (2 * s) ^ 3 * (4 * Real.pi / 3) = (32 * Real.pi / 3) * s ^ 3 by ring]
    rw [mul_div_cancel_right₀ _ hspow.ne']
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    linarith
  rw [setAverage_eq, setAverage_eq]
  simp only [smul_eq_mul]
  have hCreal_ne : volume.real C ≠ 0 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hCne, hCtop⟩
  have hBreal_ne : volume.real B ≠ 0 := by
    rw [Measure.real_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hBne, hBtop⟩
  have hratio_nonneg : 0 ≤ volume.real B / volume.real C := by
    rw [Measure.real_def, Measure.real_def]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  calc (volume.real C)⁻¹ * ∫ y in C, ‖Q y - Q x‖ ∂(volume : Measure Pos)
      ≤ (volume.real C)⁻¹ * ∫ y in B, ‖Q y - Q x‖ ∂(volume : Measure Pos) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = (volume.real B / volume.real C) *
          ((volume.real B)⁻¹ * ∫ y in B, ‖Q y - Q x‖ ∂(volume : Measure Pos)) := by
        field_simp [hCreal_ne, hBreal_ne]
    _ ≤ 64 * ((volume.real B)⁻¹ * ∫ y in B, ‖Q y - Q x‖ ∂(volume : Measure Pos)) := by
        exact mul_le_mul_of_nonneg_right hratio
          (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun y => norm_nonneg _))

/-- Dyadic differentiation: the average of `‖Q y - Q x‖` over the dyadic cube containing
`x` tends to zero for almost every `x` of the box. -/
lemma trkA2_ae_dyadic_average_norm_tendsto {M : ℕ} (hM : 0 < M) {Q : Pos → Pos}
    (hQ : Integrable Q (volume : Measure Pos)) :
    ∀ᵐ x ∂(volume : Measure Pos), x ∈ trkA2_box M →
      Tendsto (fun n : ℕ =>
        ⨍ y in trkA2_dyadicCube M n (trkA2_cubeAt M n hM x),
          ‖Q y - Q x‖ ∂(volume : Measure Pos)) atTop (𝓝 0) := by
  have hloc : LocallyIntegrable Q (volume : Measure Pos) := hQ.locallyIntegrable
  have hae := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure Pos)) hloc (0 : ℝ)
  have hδ_tend : Tendsto (fun n : ℕ => 2 * trkA2_cubeSide M n) atTop
      (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => by
      show (0 : ℝ) < 2 * trkA2_cubeSide M n
      exact mul_pos (by norm_num) (trkA2_cubeSide_pos hM n)⟩
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hdiv : Tendsto (fun n : ℕ => (2 * (M : ℝ)) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      hpow.const_div_atTop (2 * (M : ℝ))
    have hside_tend : Tendsto (fun n : ℕ => trkA2_cubeSide M n) atTop (𝓝 0) := hdiv
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul hside_tend
    simpa using this
  filter_upwards [hae] with x hx hxbox
  have hball := hx (fun _ : ℕ => x) (fun n : ℕ => 2 * trkA2_cubeSide M n) hδ_tend
    (Filter.Eventually.of_forall fun n => by
      rw [zero_mul]
      exact mem_closedBall_self le_rfl)
  have hscaled : Tendsto (fun n : ℕ =>
      64 * (⨍ y in closedBall x (2 * trkA2_cubeSide M n),
        ‖Q y - Q x‖ ∂(volume : Measure Pos))) atTop (𝓝 0) := by
    have := hball.const_mul (64 : ℝ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled ?_ ?_
  · intro n
    change (0 : ℝ) ≤ ⨍ y in trkA2_dyadicCube M n (trkA2_cubeAt M n hM x),
      ‖Q y - Q x‖ ∂(volume : Measure Pos)
    rw [setAverage_eq]
    simp only [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun y => norm_nonneg _)
  · intro n
    exact trkA2_setAverage_cube_le_ball hM n hQ hxbox

end VPFPChaos.Tracking.A2
