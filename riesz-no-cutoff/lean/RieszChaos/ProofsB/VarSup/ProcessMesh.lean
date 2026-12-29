module

public import RieszChaos.ProofsB.VarSup.ProcessGrid
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set
open scoped BigOperators Topology

/-- The equally spaced mesh, clamped to the time interval. -/
noncomputable def varSupProcessTimeMesh {T : ℝ} (hT : 0 < T) (n i : ℕ) : Icc (0 : ℝ) T :=
  ⟨min T ((i : ℝ) * T / (n : ℝ)), le_min hT.le (by positivity), min_le_left _ _⟩

/-- The sum of squared increments on the uniform mesh, multiplied by its size. -/
noncomputable def varSupMeshEnergy {T : ℝ} (hT : 0 < T) (n : ℕ)
    (x : Icc (0 : ℝ) T → ℝ) : ℝ :=
  (n : ℝ) * ∑ i ∈ Finset.range n, (x (varSupProcessTimeMesh hT n (i + 1)) - x (varSupProcessTimeMesh hT n i)) ^ 2

private theorem varSup_mesh_coe {T : ℝ} (hT : 0 < T) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (varSupProcessTimeMesh hT n i : ℝ) = (i : ℝ) * T / (n : ℝ) := by
  refine min_eq_right ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hT.le

/-- Consecutive mesh points are exactly one mesh step apart. -/
theorem varSup_mesh_step {T : ℝ} (hT : 0 < T) (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    dist (varSupProcessTimeMesh hT n (i + 1)) (varSupProcessTimeMesh hT n i) = T / (n : ℝ) := by
  change dist (varSupProcessTimeMesh hT n (i + 1) : ℝ) _ = _
  rw [Real.dist_eq, varSup_mesh_coe hT hn hi, varSup_mesh_coe hT hn hi.le,
    ← sub_div, Nat.cast_succ]
  rw [show ((i : ℝ) + 1) * T - (i : ℝ) * T = T by ring, abs_of_nonneg (by positivity)]

/-- A continuous path with an increment exceeding `ε` in a time window shorter
than `r T` eventually has uniform-mesh energy at least `ε² / r`. -/
theorem varSup_mesh_energy {T : ℝ} (hT : 0 < T) {x : Icc (0 : ℝ) T → ℝ}
    (hx : Continuous x) {s t : Icc (0 : ℝ) T} (hst : s ≤ t)
    {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) (hd : dist s t < r * T)
    (h : ε < |x t - x s|) :
    ∀ᶠ n : ℕ in atTop, ε ^ 2 / r ≤ varSupMeshEnergy hT n x := by
  let index (u : Icc (0 : ℝ) T) (n : ℕ) : ℕ := ⌊(n : ℝ) * (u : ℝ) / T⌋₊
  have hindex (u : Icc (0 : ℝ) T) (n : ℕ) : index u n ≤ n := by
    apply Nat.floor_le_of_le
    exact (div_le_iff₀ hT).mpr (mul_le_mul_of_nonneg_left u.property.2 (by positivity))
  have hidx (n : ℕ) : index s n ≤ index t n := by
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (by positivity)) hT.le)
  have hmesh (u : Icc (0 : ℝ) T) : Tendsto (fun n => varSupProcessTimeMesh hT n (index u n)) atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat T)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle := Nat.floor_le (show 0 ≤ (n : ℝ) * (u : ℝ) / T from
      div_nonneg (mul_nonneg (by positivity) u.property.1) hT.le)
    have hlt := Nat.lt_floor_add_one ((n : ℝ) * (u : ℝ) / T)
    change (index u n : ℝ) ≤ (n : ℝ) * (u : ℝ) / T at hle
    change (n : ℝ) * (u : ℝ) / T < (index u n : ℝ) + 1 at hlt
    change dist (varSupProcessTimeMesh hT n (index u n) : ℝ) (u : ℝ) ≤ _
    rw [varSup_mesh_coe hT hn (hindex u n), Real.dist_eq]
    have hleft : (index u n : ℝ) * T / (n : ℝ) ≤ (u : ℝ) := by
      exact (div_le_iff₀ hn').mpr (by rw [mul_comm (u : ℝ)]; exact (le_div_iff₀ hT).mp hle)
    rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
    apply (le_div_iff₀ hn').mpr
    rw [neg_sub, sub_mul, div_mul_cancel₀ _ hn'.ne']
    have hright := (div_lt_iff₀ hT).mp hlt
    linarith [hright]
  have hdist := (hmesh t).dist (hmesh s)
  have hclose : ∀ᶠ n : ℕ in atTop,
      dist (varSupProcessTimeMesh hT n (index t n)) (varSupProcessTimeMesh hT n (index s n)) < r * T :=
    hdist.eventually_lt_const (by simpa only [dist_comm] using hd)
  have hamp := ((hx.continuousAt.tendsto.comp (hmesh t)).sub
    (hx.continuousAt.tendsto.comp (hmesh s))).abs.eventually_const_lt h
  filter_upwards [eventually_ge_atTop (1 : ℕ), hclose, hamp] with n hn hnclose hnamp
  let a := index s n
  let b := index t n
  let f (i : ℕ) := x (varSupProcessTimeMesh hT n i)
  let Δ (i : ℕ) := f (i + 1) - f i
  have hab : a ≤ b := hidx n
  have hbn : b ≤ n := hindex t n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlen : ((b - a : ℕ) : ℝ) ≤ r * (n : ℝ) := by
    change dist (varSupProcessTimeMesh hT n b : ℝ) (varSupProcessTimeMesh hT n a : ℝ) < r * T at hnclose
    rw [varSup_mesh_coe hT hn hbn, varSup_mesh_coe hT hn (hab.trans hbn), Real.dist_eq,
      ← sub_div, ← sub_mul] at hnclose
    rw [← Nat.cast_sub hab, abs_of_nonneg (by positivity)] at hnclose
    have hlt := (div_lt_iff₀ hn').mp hnclose
    apply le_of_lt
    apply lt_of_mul_lt_mul_right _ hT.le
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hlt
  have htel : (∑ i ∈ Finset.Ico a b, Δ i) = f b - f a := by
    rw [Finset.sum_Ico_eq_sub _ hab]
    simp only [Δ, Finset.sum_range_sub]
    ring
  have hC := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a b) (f := Δ)
  rw [htel, Nat.card_Ico] at hC
  have hE : (∑ i ∈ Finset.Ico a b, Δ i ^ 2) ≤ ∑ i ∈ Finset.range n, Δ i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hbn))
      (fun i _ _ => sq_nonneg (Δ i))
  have hsq : ε ^ 2 ≤ (f b - f a) ^ 2 := by
    have hsq' := pow_le_pow_left₀ he.le hnamp.le 2
    simpa only [sq_abs, Function.comp_apply, f, a, b] using hsq'
  apply (div_le_iff₀ hr).mpr
  calc
    ε ^ 2 ≤ (f b - f a) ^ 2 := hsq
    _ ≤ ((b - a : ℕ) : ℝ) * ∑ i ∈ Finset.Ico a b, Δ i ^ 2 := hC
    _ ≤ (r * (n : ℝ)) * ∑ i ∈ Finset.Ico a b, Δ i ^ 2 :=
      mul_le_mul_of_nonneg_right hlen (Finset.sum_nonneg fun i _ => sq_nonneg (Δ i))
    _ ≤ (r * (n : ℝ)) * ∑ i ∈ Finset.range n, Δ i ^ 2 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = varSupMeshEnergy hT n x * r := by unfold varSupMeshEnergy Δ f; ring

end RieszChaos.ProofsB
