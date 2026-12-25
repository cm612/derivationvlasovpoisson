module

public import RieszChaos.ProofsB.N2.N2Defs
public import RieszChaos.ProofsB.N2.N2Visit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# N2: dyadic shell decomposition of the annular kernel

The annulus `c < |Y| < 2B` is decomposed into the shells
`2B · 2^{-(j+1)} < |Y| ≤ 2B · 2^{-j}`, `0 ≤ j < J`, where `J` is the first
integer with `2B · 2^{-J} ≤ c`.  The number `J` is controlled by the power
lower bound on `c` and the bound `B ≤ 1`; all sums below are bounded crudely
by `J` times the largest term, which loses only a logarithmic factor.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.ProofsB

/-! ## The dyadic radii -/

/-- The dyadic shell radius `a_j = 2B · 2^{-j}`. -/
noncomputable def shellA (B : ℝ) (j : ℕ) : ℝ :=
  2 * B * (1 / 2 : ℝ) ^ j

/-- The shell amplitude `M_j = (a_j / 2)^{-(2-d)}`. -/
noncomputable def shellM (B d : ℝ) (j : ℕ) : ℝ :=
  (shellA B j / 2) ^ (-(2 - d))

lemma shellA_zero (B : ℝ) : shellA B 0 = 2 * B := by
  simp [shellA]

lemma shellA_succ (B : ℝ) (j : ℕ) : shellA B (j + 1) = shellA B j / 2 := by
  unfold shellA
  rw [pow_succ]
  ring

lemma shellA_pos {B : ℝ} (hB : 0 < B) (j : ℕ) : 0 < shellA B j := by
  unfold shellA
  positivity

lemma shellA_le_twoB {B : ℝ} (hB : 0 < B) (j : ℕ) : shellA B j ≤ 2 * B := by
  unfold shellA
  have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [hB, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j]

lemma shellA_decreasing {B : ℝ} (hB : 0 < B) {j k : ℕ} (hjk : j ≤ k) :
    shellA B k ≤ shellA B j := by
  unfold shellA
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  nlinarith [hB, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

lemma shellM_pos {B : ℝ} (hB : 0 < B) (d : ℝ) (j : ℕ) : 0 < shellM B d j := by
  unfold shellM
  exact Real.rpow_pos_of_pos (by have := shellA_pos hB j; positivity) _

lemma shellM_nonneg {B : ℝ} (hB : 0 < B) (d : ℝ) (j : ℕ) : 0 ≤ shellM B d j :=
  (shellM_pos hB d j).le

/-- There is a first dyadic radius below `c`: `2B · 2^{-J} ≤ c`. -/
lemma exists_shellJ {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ J : ℕ, shellA B J ≤ c := by
  have h0 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h1 : Tendsto (fun j : ℕ => shellA B j) atTop (𝓝 0) := by
    have hm := h0.const_mul (2 * B)
    simpa [shellA] using hm
  have hev : ∀ᶠ j : ℕ in atTop, shellA B j < c :=
    h1.eventually (gt_mem_nhds hc)
  obtain ⟨J, hJ⟩ := hev.exists
  exact ⟨J, le_of_lt hJ⟩

/-- The minimal index `J` with `shellA B J ≤ c`. -/
noncomputable def shellJ (B c : ℝ) : ℕ := by
  classical
  exact if h : ∃ J : ℕ, shellA B J ≤ c then Nat.find h else 0

lemma shellJ_spec {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    shellA B (shellJ B c) ≤ c := by
  classical
  have h := exists_shellJ hB hc
  rw [shellJ]
  simp only [dif_pos h]
  exact Nat.find_spec h

lemma shellJ_min {B c : ℝ} (hB : 0 < B) (hc : 0 < c) {j : ℕ}
    (hj : j < shellJ B c) : c < shellA B j := by
  classical
  have h := exists_shellJ hB hc
  rw [shellJ] at hj
  simp only [dif_pos h] at hj
  exact not_le.mp (Nat.find_min h hj)

/-- Shell membership: a radius `r` with `c < r < 2B` lies in one dyadic shell. -/
lemma mem_shell_of_lt {B c r : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hJ : shellA B (shellJ B c) ≤ c) (hcr : c < r) (hr2B : r ≤ 2 * B) :
    ∃ j < shellJ B c, shellA B (j + 1) < r ∧ r ≤ shellA B j := by
  classical
  let P : ℕ → Prop := fun j => ¬ r ≤ shellA B j
  have hPJ : P (shellJ B c) := by
    change ¬ r ≤ shellA B (shellJ B c)
    linarith
  have hex : ∃ j, P j := ⟨shellJ B c, hPJ⟩
  let j0 := Nat.find hex
  have hj0P : P j0 := Nat.find_spec hex
  have hj0le : j0 ≤ shellJ B c := Nat.find_min' hex hPJ
  have hpos : 0 < j0 := by
    by_contra h0
    have hzero : j0 = 0 := by omega
    have hP0 : P 0 := by simpa [hzero] using hj0P
    change ¬ r ≤ shellA B 0 at hP0
    rw [shellA_zero] at hP0
    exact hP0 hr2B
  refine ⟨j0 - 1, by omega, ?_, ?_⟩
  · dsimp only [P] at hj0P
    have hlt : shellA B j0 < r := not_le.mp hj0P
    simpa [Nat.sub_add_cancel hpos] using hlt
  · have h1 : ¬ P (j0 - 1) := Nat.find_min hex (by omega)
    dsimp only [P] at h1
    exact not_not.mp h1

/-! ## Pointwise shell bound of the raw kernel -/

/-- The raw annular kernel is bounded by the dyadic shell sum. -/
lemma norm_rawKernel_le_shellSum {α d : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (hd : α ≤ 2 - d) (hα : 0 < α) (h2B : 2 * B ≤ 1)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) :
    ‖rawKernel α χ B c nu Φ r s z z'‖ ≤
      ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j *
          Set.indicator
            {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ shellA B j}
            (fun _ => (1 : ℝ)) (z, z') := by
  set Y : Pos := relPos Φ r s z z' with hYdef
  by_cases hle : ‖Y‖ ≤ c
  · have hzero : rawKernel α χ B c nu Φ r s z z' = 0 := by
      unfold rawKernel
      rw [cutFactor_eq_zero_of_le_c hχ hB hc hcB hle]
      simp
    rw [hzero, norm_zero]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (shellM_nonneg hB d j)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  · by_cases hge : 2 * B ≤ ‖Y‖
    · have hzero : rawKernel α χ B c nu Φ r s z z' = 0 :=
        rawKernel_eq_zero_of_twoB_le hχ hB hc hnu hcB Φ r s z z' hge
      rw [hzero, norm_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (shellM_nonneg hB d j)
        (Set.indicator_nonneg (fun _ _ => by norm_num) _)
    · have hcr : c < ‖Y‖ := lt_of_not_ge hle
      have hr2B : ‖Y‖ ≤ 2 * B := le_of_not_ge hge
      obtain ⟨j, hjJ, hjlow, hjup⟩ :=
        mem_shell_of_lt hB hc (shellJ_spec hB hc) hcr hr2B
      have hYle1 : ‖Y‖ ≤ 1 := by linarith [h2B]
      have hpos : 0 < ‖Y‖ := lt_trans hc hcr
      have hnorm := norm_rawKernel_le hχ hB hc hnu hcB hd Φ r s z z' hYle1
      rw [if_pos hcr] at hnorm
      have hbound : ‖rawKernel α χ B c nu Φ r s z z'‖ ≤ shellM B d j := by
        calc ‖rawKernel α χ B c nu Φ r s z z'‖ ≤ ‖Y‖ ^ (-(2 - d)) := hnorm
          _ ≤ (shellA B j / 2) ^ (-(2 - d)) := by
              -- `|Y| > a_{j+1} = a_j / 2`
              have hhalf : shellA B j / 2 = shellA B (j + 1) := (shellA_succ B j).symm
              rw [hhalf]
              have hbasele : 0 < shellA B (j + 1) := shellA_pos hB _
              have hle' : shellA B (j + 1) ≤ ‖Y‖ := le_of_lt hjlow
              rcases lt_or_eq_of_le hle' with hlt | heq
              · exact le_of_lt (Real.rpow_lt_rpow_of_neg hbasele hlt (by linarith))
              · rw [heq]
          _ = shellM B d j := rfl
      have hmem : (z, z') ∈ {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ shellA B j} := by
        simpa [hYdef] using hjup
      have hterm : shellM B d j *
          Set.indicator {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ shellA B j}
            (fun _ => (1 : ℝ)) (z, z') = shellM B d j := by
        rw [Set.indicator_of_mem hmem]; simp
      have hle := Finset.single_le_sum (f := fun k =>
          shellM B d k * Set.indicator {p : Phase × Phase | ‖relPos Φ r s p.1 p.2‖ ≤ shellA B k}
            (fun _ => (1 : ℝ)) (z, z'))
        (fun k _ => mul_nonneg (shellM_nonneg hB d k)
          (Set.indicator_nonneg (fun _ _ => by norm_num) _))
        (Finset.mem_range.mpr hjJ)
      exact hbound.trans (hterm.symm.le.trans hle)


/-! ## Summation bounds -/

lemma shellM_eq {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    shellM B d j = (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (-(2 - d)) := by
  unfold shellM
  have hA : 0 < shellA B j := shellA_pos hB j
  have h : shellA B j / 2 = shellA B j * (1 / 2) := by ring
  rw [h, Real.mul_rpow hA.le (by norm_num)]
  have h2 : (1 / 2 : ℝ) ^ (-(2 - d)) = (2 : ℝ) ^ (2 - d) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    rw [Real.inv_rpow (x := (2 : ℝ)) (by norm_num) (-(2 - d))]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (2 - d)]
    simp
  rw [h2]
  ring

lemma shellM_mul_cube_eq {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    shellM B d j * (shellA B j) ^ (3 : ℕ) =
      (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (1 + d) := by
  set A := shellA B j with hAdef
  have hA : 0 < A := shellA_pos hB j
  rw [shellM_eq hB j]
  calc ((2 : ℝ) ^ (2 - d) * A ^ (-(2 - d))) * A ^ (3 : ℕ)
      = (2 : ℝ) ^ (2 - d) * (A ^ (-(2 - d)) * A ^ (3 : ℝ)) := by
        rw [← Real.rpow_natCast A 3]; ring
    _ = (2 : ℝ) ^ (2 - d) * A ^ (-(2 - d) + 3) := by rw [Real.rpow_add hA]
    _ = (2 : ℝ) ^ (2 - d) * A ^ (1 + d) := by
        have hEq : -(2 - d) + 3 = 1 + d := by ring
        rw [hEq]

lemma sum_shellM_cube_le {B d : ℝ} (hB : 0 < B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ (3 : ℕ) ≤
      16 * (J : ℝ) * B ^ (1 + d) := by
  have hpow2d : (2 : ℝ) ^ (2 - d) ≤ 4 := by
    have h1 : (2 - d : ℝ) ≤ 2 := by linarith
    have h2 : (2 : ℝ) ^ (2 - d) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4] at h2
  have hterm : ∀ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ (3 : ℕ) ≤
      16 * B ^ (1 + d) := by
    intro j _
    rw [shellM_mul_cube_eq hB j]
    have hA0 : 0 ≤ shellA B j := (shellA_pos hB j).le
    have hAle : shellA B j ≤ 2 * B := shellA_le_twoB hB j
    have hexp : 0 ≤ 1 + d := by linarith
    have h1 : (shellA B j) ^ (1 + d) ≤ (2 * B) ^ (1 + d) :=
      Real.rpow_le_rpow hA0 hAle hexp
    have h2 : (2 * B) ^ (1 + d) = (2 : ℝ) ^ (1 + d) * B ^ (1 + d) :=
      Real.mul_rpow (by norm_num) (le_of_lt hB)
    have h3 : (2 : ℝ) ^ (1 + d) ≤ 4 := by
      have hle : (1 + d : ℝ) ≤ 2 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rwa [h4] at h
    calc (2 : ℝ) ^ (2 - d) * (shellA B j) ^ (1 + d)
        ≤ 4 * (shellA B j) ^ (1 + d) :=
          mul_le_mul_of_nonneg_right hpow2d (Real.rpow_nonneg hA0 _)
      _ ≤ 4 * (2 * B) ^ (1 + d) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * ((2 : ℝ) ^ (1 + d) * B ^ (1 + d)) := by rw [h2]
      _ = (4 * (2 : ℝ) ^ (1 + d)) * B ^ (1 + d) := by ring
      _ ≤ (4 * 4) * B ^ (1 + d) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hB) _)
          linarith
      _ = 16 * B ^ (1 + d) := by norm_num
  calc ∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ (3 : ℕ)
      ≤ ∑ _j ∈ Finset.range J, (16 * B ^ (1 + d)) := Finset.sum_le_sum hterm
    _ = (J : ℝ) * (16 * B ^ (1 + d)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 16 * (J : ℝ) * B ^ (1 + d) := by ring

lemma shellM_sq_mul_four_eq {B d : ℝ} (hB : 0 < B) (j : ℕ) :
    (shellM B d j) ^ 2 * (shellA B j) ^ (4 : ℕ) =
      ((2 : ℝ) ^ (2 - d)) ^ 2 * (shellA B j) ^ (2 * d) := by
  set A := shellA B j with hAdef
  have hA : 0 < A := shellA_pos hB j
  rw [shellM_eq hB j]
  have hneg : (A ^ (-(2 - d))) ^ 2 = A ^ (-2 * (2 - d)) := by
    rw [← Real.rpow_natCast (A ^ (-(2 - d))) 2]
    rw [← Real.rpow_mul hA.le]
    congr 1
    ring
  calc ((2 : ℝ) ^ (2 - d) * A ^ (-(2 - d))) ^ 2 * A ^ (4 : ℕ)
      = ((2 : ℝ) ^ (2 - d)) ^ 2 * (A ^ (-(2 - d))) ^ 2 * A ^ (4 : ℕ) := by ring
    _ = ((2 : ℝ) ^ (2 - d)) ^ 2 * A ^ (-2 * (2 - d)) * A ^ (4 : ℕ) := by rw [hneg]
    _ = ((2 : ℝ) ^ (2 - d)) ^ 2 * (A ^ (4 : ℝ) * A ^ (-2 * (2 - d))) := by
          have h4 : (A ^ (4 : ℕ)) = A ^ (4 : ℝ) := (Real.rpow_natCast A 4).symm
          rw [h4]
          ring
    _ = ((2 : ℝ) ^ (2 - d)) ^ 2 * A ^ ((4 : ℝ) + -2 * (2 - d)) := by
          rw [Real.rpow_add hA]
    _ = ((2 : ℝ) ^ (2 - d)) ^ 2 * A ^ (2 * d) := by
          have hEq : (4 : ℝ) + -2 * (2 - d) = 2 * d := by ring
          rw [hEq]

lemma sum_shellM_sq_four_le {B d : ℝ} (hB : 0 < B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, (shellM B d j) ^ 2 * (shellA B j) ^ (4 : ℕ) ≤
      32 * (J : ℝ) * B ^ (2 * d) := by
  have hpow : ((2 : ℝ) ^ (2 - d)) ^ 2 ≤ 16 := by
    have h1 : (2 : ℝ) ^ (2 - d) ≤ 4 := by
      have hle : (2 - d : ℝ) ≤ 2 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rwa [h4] at h
    have hpos : 0 ≤ (2 : ℝ) ^ (2 - d) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  have hterm : ∀ j ∈ Finset.range J, (shellM B d j) ^ 2 * (shellA B j) ^ (4 : ℕ) ≤
      32 * B ^ (2 * d) := by
    intro j _
    rw [shellM_sq_mul_four_eq hB j]
    have hA0 : 0 ≤ shellA B j := (shellA_pos hB j).le
    have hAle : shellA B j ≤ 2 * B := shellA_le_twoB hB j
    have hexp : 0 ≤ 2 * d := by linarith
    have h1 : (shellA B j) ^ (2 * d) ≤ (2 * B) ^ (2 * d) :=
      Real.rpow_le_rpow hA0 hAle hexp
    have h2 : (2 * B) ^ (2 * d) = (2 : ℝ) ^ (2 * d) * B ^ (2 * d) :=
      Real.mul_rpow (by norm_num) (le_of_lt hB)
    have h3 : (2 : ℝ) ^ (2 * d) ≤ 2 := by
      have hle : (2 * d : ℝ) ≤ 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      simpa using h
    calc ((2 : ℝ) ^ (2 - d)) ^ 2 * (shellA B j) ^ (2 * d)
        ≤ 16 * (shellA B j) ^ (2 * d) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hA0 _)
      _ ≤ 16 * (2 * B) ^ (2 * d) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 16 * ((2 : ℝ) ^ (2 * d) * B ^ (2 * d)) := by rw [h2]
      _ = (16 * (2 : ℝ) ^ (2 * d)) * B ^ (2 * d) := by ring
      _ ≤ (16 * 2) * B ^ (2 * d) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hB) _)
          linarith
      _ = 32 * B ^ (2 * d) := by norm_num
  calc ∑ j ∈ Finset.range J, (shellM B d j) ^ 2 * (shellA B j) ^ (4 : ℕ)
      ≤ ∑ _j ∈ Finset.range J, (32 * B ^ (2 * d)) := Finset.sum_le_sum hterm
    _ = (J : ℝ) * (32 * B ^ (2 * d)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 32 * (J : ℝ) * B ^ (2 * d) := by ring


/-! ## Growth bound for the number of shells -/

/-- If `c N ≥ N^{-p}` with `p ≥ 0` and `B N ≤ 1` eventually then the first
dyadic index below `c N` is at most `C_η N^η` for every `η > 0`. -/
lemma shellJ_le_of_lower_bound {B c : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hpos : ∀ᶠ N : ℕ in atTop, 0 < B N ∧ 0 < c N)
    (hB1 : ∀ᶠ N : ℕ in atTop, B N ≤ 1)
    (hlower : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-p) ≤ c N)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (shellJ (B N) (c N) : ℝ) ≤ (2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hpos, hB1, hlower, eventually_ge_atTop 1] with N hposN hB1N hlowN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set J := shellJ (B N) (c N) with hJdef
  by_cases hJ0 : J = 0
  · rw [hJ0]
    have hNpow : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
    have hC0 : 0 ≤ 2 + p / (Real.log 2 * η) := by positivity
    have := mul_nonneg hC0 hNpow
    simpa using this
  · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
    have hmin := shellJ_min hposN.1 hposN.2 (j := J - 1) (by omega)
    set K := J - 1 with hK
    have hKJ : J = K + 1 := by omega
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) _
    have hhalf : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    have hshell : shellA (B N) K = 2 * B N * ((2 : ℝ) ^ K)⁻¹ := by
      unfold shellA
      rw [hhalf]
    rw [hshell] at hmin
    have hmul : c N * (2 : ℝ) ^ K < 2 * B N := by
      have h := mul_lt_mul_of_pos_right hmin hpowpos
      calc c N * (2 : ℝ) ^ K < (2 * B N * ((2 : ℝ) ^ K)⁻¹) * (2 : ℝ) ^ K := h
        _ = 2 * B N := by
            field_simp [ne_of_gt hpowpos]
    have hmul2 : c N * (2 : ℝ) ^ K < 2 := by
      have hBle : B N ≤ 1 := hB1N
      linarith
    have hpowJ : (2 : ℝ) ^ K * 2 = (2 : ℝ) ^ J := by
      rw [hKJ, pow_succ]
    have hcJ : c N * (2 : ℝ) ^ J < 4 := by
      rw [← hpowJ]
      have hcpos : 0 ≤ c N := hposN.2.le
      nlinarith [hmul2, hpowpos]
    have hlowJ : (N : ℝ) ^ (-p) * (2 : ℝ) ^ J ≤ 4 := by
      have hpowJpos : 0 ≤ (2 : ℝ) ^ J := (pow_pos (by norm_num) J).le
      have h1 := mul_le_mul_of_nonneg_right hlowN hpowJpos
      have hcpos : 0 ≤ c N := hposN.2.le
      have h2 := mul_le_mul_of_nonneg_right (le_of_lt hcJ) hcpos
      linarith
    have hNpow_mul : (N : ℝ) ^ (-p) * (N : ℝ) ^ p = 1 := by
      rw [← Real.rpow_add hNpos, show -p + p = 0 by ring, Real.rpow_zero]
    have hJle : (2 : ℝ) ^ J ≤ 4 * (N : ℝ) ^ p := by
      have hNp : 0 ≤ (N : ℝ) ^ p := Real.rpow_nonneg hNpos.le p
      have h1 := mul_le_mul_of_nonneg_right hlowJ hNp
      have hEq : ((N : ℝ) ^ (-p) * (2 : ℝ) ^ J) * (N : ℝ) ^ p = (2 : ℝ) ^ J := by
        calc ((N : ℝ) ^ (-p) * (2 : ℝ) ^ J) * (N : ℝ) ^ p
            = ((N : ℝ) ^ (-p) * (N : ℝ) ^ p) * (2 : ℝ) ^ J := by ring
          _ = (2 : ℝ) ^ J := by rw [hNpow_mul, one_mul]
      rwa [hEq] at h1
    have hlog := Real.log_le_log (pow_pos (by norm_num) J) hJle
    have hlog2 : Real.log ((2 : ℝ) ^ J) = (J : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    rw [hlog2, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      (ne_of_gt (Real.rpow_pos_of_pos hNpos p)), Real.log_rpow hNpos p] at hlog
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at hlog
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ η / η := Real.log_le_rpow_div hNpos.le hη
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ η := by
      have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      exact Real.one_le_rpow hN1r hη.le
    have hlogNpos : 0 ≤ Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      exact Real.log_nonneg this
    have hfinal : (J : ℝ) * Real.log 2 ≤
        (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := by
      have h1 : p * Real.log (N : ℝ) ≤ p * ((N : ℝ) ^ η / η) :=
        mul_le_mul_of_nonneg_left hlogN hp
      have h2 : 2 * Real.log 2 ≤ 2 * Real.log 2 * (N : ℝ) ^ η := by
        nlinarith [hl2, hNpow1]
      have h3 : 2 * Real.log 2 * (N : ℝ) ^ η + p * ((N : ℝ) ^ η / η) =
          (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := by
        field_simp [hl2.ne', hη.ne']
      linarith
    have hfinal2 : (J : ℝ) * Real.log 2 ≤
        ((2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η) * Real.log 2 := by
      calc (J : ℝ) * Real.log 2
          ≤ (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := hfinal
        _ = ((2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η) * Real.log 2 := by ring
    exact (mul_le_mul_iff_of_pos_right hl2).mp hfinal2

end RieszChaos.N2
