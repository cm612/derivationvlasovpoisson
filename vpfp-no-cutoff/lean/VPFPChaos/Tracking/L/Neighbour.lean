module

public import VPFPChaos.Tracking.L.PartitionPair
public import VPFPChaos.Tracking.L.TailCube
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Block L: the close-pair bound from a grid cover of a cube

This file proves two deterministic facts about the position marginal of a datum:
the pair probability `μ × μ {|x-y| ≤ r}` is bounded above by `C r³` (from the
density bound) and below by `c r³` on a fixed cube of mass at least `1/2` (from a
finite grid cover of that cube and Cauchy--Schwarz, using
`trkL_pair_lower_of_cover`).

Main declarations: `trkL_kC_norm_all`, `trkL_gridCube`, `trkL_pair_close_lower`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The Coulomb kernel has norm `|x|⁻²` everywhere, including the origin where both sides are `0`. -/
theorem trkL_kC_norm_all (x : Pos) : ‖kC x‖ = (‖x‖ ^ 2)⁻¹ := by
  unfold kC
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_nonneg (norm_nonneg x)]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp [hx]

/-- The first coordinate bin `[-R + s k, -R + s (k+1)]` of a grid on `[-R,R]`,
where `s = 2R/n`. -/
noncomputable def trkL_binSet (R : ℝ) (n : ℕ) (k : Fin n) : Set ℝ :=
  Set.Icc (-R + (2 * R / (n : ℝ)) * (k : ℝ))
    (-R + (2 * R / (n : ℝ)) * ((k : ℝ) + 1))

/-- A grid cube in `Pos = ℝ³`, the product of the coordinate bins. -/
def trkL_gridCube (R : ℝ) (n : ℕ) (a : Fin 3 → Fin n) : Set Pos :=
  {x : Pos | ∀ i : Fin 3, x i ∈ trkL_binSet R n (a i)}

/-- A point of `[-R,R]` lies in some bin of a grid with `n` bins. -/
lemma trkL_bin_exists {R : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc (-R) R) :
    ∃ k : Fin n, t ∈ trkL_binSet R n k := by
  set s : ℝ := 2 * R / (n : ℝ) with hsdef
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := by positivity
  have hq0 : 0 ≤ (t + R) / s := by
    apply div_nonneg _ hs.le
    linarith [ht.1]
  have hq_le : (t + R) / s ≤ (n : ℝ) := by
    rw [div_le_iff₀ hs]
    have : (n : ℝ) * s = 2 * R := by
      rw [hsdef]
      field_simp [hnpos.ne']
    linarith [ht.2]
  set m : ℕ := ⌊(t + R) / s⌋₊ with hmdef
  have hm_le_q : (m : ℝ) ≤ (t + R) / s := Nat.floor_le hq0
  have hq_lt_succ : (t + R) / s < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_n : m ≤ n := by
    have h1 : (m : ℝ) ≤ (n : ℝ) := hm_le_q.trans hq_le
    exact_mod_cast h1
  have hsm_eq : (n : ℝ) * s = 2 * R := by
    rw [hsdef]
    field_simp [hnpos.ne']
  by_cases hmn : m < n
  · refine ⟨⟨m, hmn⟩, ?_⟩
    have h1 : s * (m : ℝ) ≤ t + R := by
      have := mul_le_mul_of_nonneg_left hm_le_q hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    have h2 : t + R < s * ((m : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hq_lt_succ hs
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    refine ⟨?_, ?_⟩
    · show -R + (2 * R / (n : ℝ)) * (m : ℝ) ≤ t
      rw [← hsdef]
      linarith
    · show t ≤ -R + (2 * R / (n : ℝ)) * ((m : ℝ) + 1)
      rw [← hsdef]
      linarith
  · have hmn' : m = n := le_antisymm hm_le_n (not_lt.mp hmn)
    have hq_eq : (t + R) / s = (n : ℝ) := by
      have h1 : (n : ℝ) ≤ (t + R) / s := by rw [← hmn']; exact hm_le_q
      exact le_antisymm hq_le h1
    have htR : t + R = (n : ℝ) * s := by
      rw [← hq_eq, div_mul_cancel₀ _ hs.ne']
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast (Nat.sub_add_cancel this)
    refine ⟨?_, ?_⟩
    · show -R + (2 * R / (n : ℝ)) * ((n - 1 : ℕ) : ℝ) ≤ t
      rw [← hsdef]
      have hle : (n : ℝ) * s - s ≤ (n : ℝ) * s := by linarith
      have hsal : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
      have : s * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * s - s := by
        rw [hsal]
        ring
      linarith
    · show t ≤ -R + (2 * R / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) + 1)
      rw [← hsdef, hcast]
      have : t = -R + s * (n : ℝ) := by linarith [htR, mul_comm (n : ℝ) s]
      linarith

/-- A grid cube is measurable. -/
lemma trkL_gridCube_measurable (R : ℝ) (n : ℕ) (a : Fin 3 → Fin n) :
    MeasurableSet (trkL_gridCube R n a) := by
  have heq : trkL_gridCube R n a =
      ⋂ i : Fin 3, (fun x : Pos => x i) ⁻¹' trkL_binSet R n (a i) := by
    ext x
    simp [trkL_gridCube]
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  have hcont : Continuous fun x : Pos => x i := by fun_prop
  exact measurableSet_Icc.preimage hcont.measurable

/-- A grid cube is contained in the cube `trkL_cube R`. -/
lemma trkL_gridCube_subset_cube {R : ℝ} {n : ℕ} (hR : 0 < R) (hn : 0 < n) (a : Fin 3 → Fin n) :
    trkL_gridCube R n a ⊆ trkL_cube R := by
  intro x hx i
  have hi := hx i
  have hklt : ((a i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
    have := (a i).isLt
    exact_mod_cast (show (a i : ℕ) + 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : -R + (2 * R / (n : ℝ)) * (a i : ℝ) ≥ -R := by
    have hnn : 0 ≤ 2 * R / (n : ℝ) := by positivity
    have hm := mul_nonneg hnn (Nat.cast_nonneg (a i : ℕ))
    linarith
  have h2 : -R + (2 * R / (n : ℝ)) * ((a i : ℝ) + 1) ≤ R := by
    have hmul : (2 * R / (n : ℝ)) * ((a i : ℝ) + 1) ≤ 2 * R := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]
      calc 2 * R * ((a i : ℝ) + 1) = 2 * R * ((a i : ℝ) + 1) := rfl
        _ ≤ 2 * R * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_left hklt (by positivity)
    linarith
  show |x i| ≤ R
  rw [abs_le]
  exact ⟨by linarith [hi.1, h1], by linarith [hi.2, h2]⟩

/-- Two points in the same grid cube are at distance at most `r` when `4R/r ≤ n`. -/
lemma trkL_gridCube_diam {R r : ℝ} {n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hnr : 4 * R / r ≤ (n : ℝ)) {a : Fin 3 → Fin n} {x y : Pos}
    (hx : x ∈ trkL_gridCube R n a) (hy : y ∈ trkL_gridCube R n a) :
    ‖x - y‖ ≤ r := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : 2 * R / (n : ℝ) ≤ r / 2 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    have h1 : 4 * R ≤ (n : ℝ) * r := by
      have := (div_le_iff₀ hr).mp hnr
      linarith
    linarith
  have hcoord : ∀ i : Fin 3, |x i - y i| ≤ r / 2 := by
    intro i
    have hxi := hx i
    have hyi := hy i
    have hwidth : -R + (2 * R / (n : ℝ)) * ((a i : ℝ) + 1)
        - (-R + (2 * R / (n : ℝ)) * (a i : ℝ)) = 2 * R / (n : ℝ) := by ring
    have hle1 : x i - y i ≤ 2 * R / (n : ℝ) := by linarith [hxi.2, hyi.1, hwidth]
    have hle2 : y i - x i ≤ 2 * R / (n : ℝ) := by linarith [hyi.2, hxi.1, hwidth]
    rw [abs_le]
    constructor <;> linarith
  have hsq : ‖x - y‖ ^ 2 = ∑ i : Fin 3, (x i - y i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hsum : ∑ i : Fin 3, (x i - y i) ^ 2 ≤ ∑ i : Fin 3, (r / 2) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hcoord i
    rw [abs_le] at this
    nlinarith [this.1, this.2]
  have h3 : ∑ i : Fin 3, (r / 2) ^ 2 = 3 * (r / 2) ^ 2 := by
    simp
  have hsqle : ‖x - y‖ ^ 2 ≤ r ^ 2 := by
    rw [hsq]
    calc ∑ i : Fin 3, (x i - y i) ^ 2 ≤ ∑ i : Fin 3, (r / 2) ^ 2 := hsum
      _ = 3 * (r / 2) ^ 2 := h3
      _ ≤ r ^ 2 := by nlinarith
  have habs : |‖x - y‖| ≤ |r| := by
    rwa [← sq_le_sq]
  simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr.le] using habs

/-- **Close-pair lower bound on a cube of mass `1/2`.** If `μ` is a probability measure
on `Pos` giving mass at least `1/2` to `trkL_cube R` (`R ≥ 1`), then for every
`0 < r ≤ 1` the product measure of pairs at distance at most `r` inside the cube is at
least `c R^{-3} r³` with the explicit constant `c = 1/500`. -/
theorem trkL_pair_close_lower {μ : Measure Pos} [IsProbabilityMeasure μ] {R r : ℝ}
    (hR : 1 ≤ R) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hQ : ENNReal.ofReal (1 / 2) ≤ μ (trkL_cube R)) :
    ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3) ≤
      (μ.prod μ) {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧ ‖p.1 - p.2‖ ≤ r} := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set n : ℕ := ⌈4 * R / r⌉₊ with hndef
  have hfracpos : 0 < 4 * R / r := by positivity
  have hnpos : 0 < n := Nat.ceil_pos.mpr hfracpos
  have hnr : 4 * R / r ≤ (n : ℝ) := Nat.le_ceil _
  have hnlt : (n : ℝ) < 5 * R / r := by
    have hceil : (n : ℝ) < 4 * R / r + 1 := Nat.ceil_lt_add_one hfracpos.le
    have hratio : 1 ≤ R / r := by
      rw [le_div_iff₀ hr0]
      linarith
    calc (n : ℝ) < 4 * R / r + 1 := hceil
      _ ≤ 4 * R / r + R / r := by linarith
      _ = 5 * R / r := by
          field_simp [hr0.ne']
          ring
  have hnle : (n : ℝ) ≤ 5 * R / r := hnlt.le
  -- the finite grid cover
  let ι := Fin 3 → Fin n
  let C : ι → Set Pos := fun a => trkL_gridCube R n a
  have hCmeas : ∀ a, MeasurableSet (C a) := fun a => trkL_gridCube_measurable R n a
  have hCsub : ∀ a, C a ⊆ trkL_cube R := fun a => trkL_gridCube_subset_cube hRpos hnpos a
  have hcover : trkL_cube R ⊆ ⋃ a, C a := by
    intro x hx
    have hxcoord : ∀ i : Fin 3, x i ∈ Set.Icc (-R) R := by
      intro i
      have hxi : |x i| ≤ R := hx i
      rw [abs_le] at hxi
      exact hxi
    choose a ha using fun i : Fin 3 => trkL_bin_exists hRpos hnpos (hxcoord i)
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    intro i
    exact ha i
  have hdiam : ∀ a, ∀ x ∈ C a, ∀ y ∈ C a, ‖x - y‖ ≤ r := by
    intro a x hx y hy
    exact trkL_gridCube_diam hr0 hnpos hnr hx hy
  -- reindex the cover by `Fin (Fintype.card ι)`
  set m : ℕ := Fintype.card ι with hmdef
  have hmpos : 0 < m := by
    rw [hmdef]
    exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hnpos⟩⟩
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let C' : Fin m → Set Pos := fun k => C (e.symm k)
  have hC'meas : ∀ k, MeasurableSet (C' k) := fun k => hCmeas _
  have hC'sub : ∀ k, C' k ⊆ trkL_cube R := fun k => hCsub _
  have hcover' : trkL_cube R ⊆ ⋃ k, C' k := by
    intro x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hcover hx)
    refine Set.mem_iUnion.2 ⟨e a, ?_⟩
    have hk : e.symm (e a) = a := e.symm_apply_apply a
    simpa [C', hk] using ha
  have hdiam' : ∀ k, ∀ x ∈ C' k, ∀ y ∈ C' k, ‖x - y‖ ≤ r := by
    intro k x hx y hy
    exact hdiam _ x hx y hy
  have hcover_ineq := trkL_pair_lower_of_cover (μ := μ) hmpos C' hC'meas hC'sub hcover' hdiam'
  have hset : {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧ ‖p.1 - p.2‖ ≤ r} =
      {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧ ‖p.1 - p.2‖ ≤ r} := rfl
  -- lower bound `(μ Q)^2 / m`
  have hQ2 : (ENNReal.ofReal (1 / 2)) ^ 2 ≤ (μ (trkL_cube R)) ^ 2 :=
    pow_le_pow_left hQ 2
  have h12 : (ENNReal.ofReal (1 / 2)) ^ 2 = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1 / 2)]
    norm_num
  have hQ2' : ENNReal.ofReal (1 / 4) ≤ (μ (trkL_cube R)) ^ 2 := by
    rw [← h12]
    exact hQ2
  have hdiv : ENNReal.ofReal (1 / 4) / (m : ℝ≥0∞) ≤
      (μ (trkL_cube R)) ^ 2 / (m : ℝ≥0∞) := by
    exact ENNReal.div_le_div_right hQ2' _
  -- `1/4 / m ≥ r³/(500 R³)`
  have hm_le : (m : ℝ) ≤ 125 * R ^ 3 / r ^ 3 := by
    have hmcard : (m : ℝ) = (n : ℝ) ^ 3 := by
      rw [hmdef]
      have hcard : Fintype.card ι = n ^ 3 := by
        change Fintype.card (Fin 3 → Fin n) = n ^ 3
        rw [Fintype.card_pi_const]
        norm_num
      rw [hcard]
      push_cast
      ring
    rw [hmcard]
    calc (n : ℝ) ^ 3 ≤ (5 * R / r) ^ 3 := by
          exact pow_le_pow_left₀ (by positivity) hnle 3
      _ = 125 * R ^ 3 / r ^ 3 := by
          field_simp [hr0.ne']
          ring
  have hmrealpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hreal_ineq : (1 / (500 * R ^ 3)) * r ^ 3 ≤ (1 / 4) / (m : ℝ) := by
    have h1 : (1 : ℝ) / (4 * (125 * R ^ 3 / r ^ 3)) ≤ 1 / (4 * (m : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0:ℝ) ≤ 4)
      linarith
    have h2 : (1 : ℝ) / (4 * (125 * R ^ 3 / r ^ 3)) = (1 / (500 * R ^ 3)) * r ^ 3 := by
      field_simp [hr0.ne', hRpos.ne']
      ring
    calc (1 / (500 * R ^ 3)) * r ^ 3 = 1 / (4 * (125 * R ^ 3 / r ^ 3)) := h2.symm
      _ ≤ 1 / (4 * (m : ℝ)) := h1
      _ = (1 / 4) / (m : ℝ) := by ring
  have hENN : ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3) ≤
      ENNReal.ofReal (1 / 4) / (m : ℝ≥0∞) := by
    have hmne : ((m : ℝ≥0∞)) = ENNReal.ofReal (m : ℝ) := (ENNReal.ofReal_natCast m).symm
    rw [hmne, ← ENNReal.ofReal_div_of_pos hmrealpos]
    exact ENNReal.ofReal_le_ofReal hreal_ineq
  calc ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3)
      ≤ ENNReal.ofReal (1 / 4) / (m : ℝ≥0∞) := hENN
    _ ≤ (μ (trkL_cube R)) ^ 2 / (m : ℝ≥0∞) := hdiv
    _ ≤ (μ.prod μ) {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧ ‖p.1 - p.2‖ ≤ r} := hcover_ineq

end VPFPChaos.Tracking
