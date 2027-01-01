module

public import VPFPChaos.Tracking.Interface.X2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# X2: velocity-gradient bounds for the two square-root functionals

This file computes the velocity gradients of `sqrt(trkX2_H N J)` and
`sqrt(1 + trkX2_energyR N)` and proves the carré-du-champ bounds
`∑ |∂_{v_i} sqrt(H_J)|² ≤ 1` and `∑ |∂_{v_i} sqrt(1+E)|² ≤ 1/N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- Pairing a gradient with a direction is the directional derivative. -/
lemma trkX2_inner_gradient_eq (f : Pos → ℝ) (x c : Pos) :
    inner ℝ c (gradient f x) = fderiv ℝ f x c := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The gradient norm is the derivative norm. -/
lemma trkX2_norm_gradient_eq (f : Pos → ℝ) (x : Pos) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

/-- `1 ≤ H_J`: the energy functional `trkX2_H` is always at least one. -/
lemma trkX2_one_le_H (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    1 ≤ trkX2_H N J z := by
  unfold trkX2_H
  have hvel : 0 ≤ ∑ i ∈ J, ‖(z i).2‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpot : 0 ≤ (2 / (N : ℝ)) * ∑ i ∈ J,
      ∑ j ∈ J.filter (fun j => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact inv_nonneg.mpr (norm_nonneg _)
  linarith

/-- Updating the velocity slot `i` changes `H_J` only by the kinetic term of `i` when `i ∈ J`. -/
lemma trkX2_H_update_self (N : ℕ) (J : Finset (Fin N)) (z : Config N) (i : Fin N) (v : Pos) :
    trkX2_H N J (Function.update z i ((z i).1, v))
      = trkX2_H N J z + (if i ∈ J then ‖v‖ ^ 2 - ‖(z i).2‖ ^ 2 else 0) := by
  have hpos : ∀ k, (Function.update z i ((z i).1, v) k).1 = (z k).1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update, hk]
  have hvel : ∀ k, (Function.update z i ((z i).1, v) k).2 =
      if k = i then v else (z k).2 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update, hk]
  have hpot : (∑ k ∈ J, ∑ j ∈ J.filter (fun j => k < j),
      (‖(Function.update z i ((z i).1, v) k).1 -
        (Function.update z i ((z i).1, v) j).1‖)⁻¹)
      = ∑ k ∈ J, ∑ j ∈ J.filter (fun j => k < j), (‖(z k).1 - (z j).1‖)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpos k, hpos j]
  unfold trkX2_H
  rw [hpot]
  have hsum : (∑ k ∈ J, ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
      = (∑ k ∈ J, ‖(z k).2‖ ^ 2) + (if i ∈ J then ‖v‖ ^ 2 - ‖(z i).2‖ ^ 2 else 0) := by
    by_cases hi : i ∈ J
    · rw [if_pos hi]
      rw [← Finset.insert_erase hi]
      rw [Finset.sum_insert ((by simp : i ∉ J.erase i)), Finset.sum_insert ((by simp : i ∉ J.erase i))]
      have herase : (∑ k ∈ J.erase i, ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
          = ∑ k ∈ J.erase i, ‖(z k).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        rw [hvel k, if_neg hki]
      rw [herase, hvel i, if_pos rfl]
      ring
    · rw [if_neg hi]
      have hsum0 : (∑ k ∈ J, ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
          = ∑ k ∈ J, ‖(z k).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        rw [hvel k, if_neg hki]
      rw [hsum0, add_zero]
  rw [hsum]
  ring


/-- Derivative of the velocity slice of `H_J`. -/
lemma trkX2_slice_H_hasFDerivAt (N : ℕ) (J : Finset (Fin N)) (z : Config N) (i : Fin N) :
    HasFDerivAt (fun v : Pos => trkX2_H N J (Function.update z i ((z i).1, v)))
      (if i ∈ J then (2 : ℕ) • innerSL ℝ (z i).2 else 0) (z i).2 := by
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    have hfun : (fun v : Pos => trkX2_H N J (Function.update z i ((z i).1, v))) =
        fun v : Pos => (trkX2_H N J z - ‖(z i).2‖ ^ 2) + ‖v‖ ^ 2 := by
      funext v
      rw [trkX2_H_update_self]
      rw [ite_eq_left hi]
      ring
    rw [hfun]
    have h := (hasStrictFDerivAt_norm_sq (z i).2).hasFDerivAt.const_add
      (trkX2_H N J z - ‖(z i).2‖ ^ 2)
    simpa using h
  · rw [ite_eq_right hi]
    have hfun : (fun v : Pos => trkX2_H N J (Function.update z i ((z i).1, v))) =
        fun _ => trkX2_H N J z := by
      funext v
      rw [trkX2_H_update_self, ite_eq_right hi, add_zero]
    rw [hfun]
    exact hasFDerivAt_const _ _

/-- Derivative of the square-root slice of `H_J`. -/
lemma trkX2_sqrt_slice_H_hasFDerivAt (N : ℕ) (J : Finset (Fin N)) (z : Config N) (i : Fin N) :
    HasFDerivAt
      (fun v : Pos => Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v))))
      (if i ∈ J then (1 / Real.sqrt (trkX2_H N J z)) • innerSL ℝ (z i).2 else 0) (z i).2 := by
  have hg := trkX2_slice_H_hasFDerivAt N J z i
  have hdiff :
      (if i ∈ J then (2 : ℕ) • innerSL ℝ (z i).2 else 0)
        = (if i ∈ J then (2 : ℝ) • innerSL ℝ (z i).2 else 0) := by
    by_cases hi : i ∈ J
    · simp only [hi, ite_true]
      ext c
      simp [two_smul]
    · simp [hi]
  rw [hdiff] at hg
  have hgval : trkX2_H N J (Function.update z i ((z i).1, (z i).2)) = trkX2_H N J z := by
    rw [Function.update_eq_self]
  have hHpos : 0 < trkX2_H N J z := lt_of_lt_of_le zero_lt_one (trkX2_one_le_H N J z)
  have hne : trkX2_H N J (Function.update z i ((z i).1, (z i).2)) ≠ 0 := by
    rw [hgval]; exact ne_of_gt hHpos
  have hsqrt := hg.sqrt hne
  have hderiv_eq :
      (1 / (2 * Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, (z i).2))))) •
          (if i ∈ J then (2 : ℝ) • innerSL ℝ (z i).2 else 0)
        = (if i ∈ J then (1 / Real.sqrt (trkX2_H N J z)) • innerSL ℝ (z i).2 else 0) := by
    rw [hgval]
    by_cases hi : i ∈ J
    · simp only [hi, ite_true, smul_smul]
      congr 1
      have hs : Real.sqrt (trkX2_H N J z) ≠ 0 := Real.sqrt_ne_zero'.mpr hHpos
      field_simp [hs]
    · simp only [hi, ite_false, smul_zero]
  rw [← hderiv_eq]
  exact hsqrt

/-- Identification of the velocity gradient of the square-root of `H_J`. -/
lemma trkX2_slice_H_gradient (N : ℕ) (J : Finset (Fin N)) (z : Config N) (i : Fin N) :
    gradient (fun v : Pos => Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v))))
        (z i).2
      = if i ∈ J then (1 / Real.sqrt (trkX2_H N J z)) • (z i).2 else 0 := by
  have hd := trkX2_sqrt_slice_H_hasFDerivAt N J z i
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, hd.fderiv]
  by_cases hi : i ∈ J
  · simp only [hi, ite_true]
    change (1 / Real.sqrt (trkX2_H N J z)) * inner ℝ (z i).2 c =
      inner ℝ c ((1 / Real.sqrt (trkX2_H N J z)) • (z i).2)
    rw [real_inner_smul_right, real_inner_comm c ((z i).2)]
  · simp [hi]

/-- Squared norm of the velocity gradient of `sqrt(H_J)`. -/
lemma trkX2_slice_H_gradient_norm_sq (N : ℕ) (J : Finset (Fin N)) (z : Config N) (i : Fin N) :
    ‖gradient (fun v : Pos => Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v))))
        (z i).2‖ ^ 2
      = if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0 := by
  rw [trkX2_slice_H_gradient]
  by_cases hi : i ∈ J
  · simp only [hi, ite_true]
    have hHpos : 0 < trkX2_H N J z := lt_of_lt_of_le zero_lt_one (trkX2_one_le_H N J z)
    have hs : 0 ≤ 1 / Real.sqrt (trkX2_H N J z) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hs, mul_pow]
    have hsq : (Real.sqrt (trkX2_H N J z)) ^ 2 = trkX2_H N J z :=
      Real.sq_sqrt hHpos.le
    field_simp [Real.sqrt_ne_zero'.mpr hHpos]
    rw [hsq]
    ring
  · simp [hi]


/-- The kinetic sum over `J` is bounded by `H_J`. -/
lemma trkX2_H_vel_sum_le (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    ∑ i ∈ J, ‖(z i).2‖ ^ 2 ≤ trkX2_H N J z := by
  unfold trkX2_H
  have hpot : 0 ≤ (2 / (N : ℝ)) * ∑ i ∈ J,
      ∑ j ∈ J.filter (fun j => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact inv_nonneg.mpr (norm_nonneg _)
  linarith

/-- The sum of squared velocity gradients of `sqrt(H_J)` is at most one. -/
lemma trkX2_carreDuChamp_H_le (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    ∑ i : Fin N,
        ‖gradient (fun v : Pos =>
          Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 ≤ 1 := by
  have hHpos : 0 < trkX2_H N J z := lt_of_lt_of_le zero_lt_one (trkX2_one_le_H N J z)
  have hstep1 : (∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = ∑ i : Fin N, if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact trkX2_slice_H_gradient_norm_sq N J z i
  rw [hstep1]
  have hsum_ite : (∑ i : Fin N, if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0)
      = ∑ i ∈ J, ‖(z i).2‖ ^ 2 / trkX2_H N J z := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hsum_ite, ← Finset.sum_div]
  have hle := trkX2_H_vel_sum_le N J z
  calc (∑ i ∈ J, ‖(z i).2‖ ^ 2) / trkX2_H N J z
      ≤ trkX2_H N J z / trkX2_H N J z := by
        exact div_le_div_of_nonneg_right hle hHpos.le
    _ = 1 := div_self (ne_of_gt hHpos)

/-- Updating one velocity slot changes the energy only by its kinetic term. -/
lemma trkX2_energyR_update_self (N : ℕ) (z : Config N) (i : Fin N) (v : Pos) :
    trkX2_energyR N (Function.update z i ((z i).1, v))
      = trkX2_energyR N z + (N : ℝ)⁻¹ * (‖v‖ ^ 2 - ‖(z i).2‖ ^ 2) := by
  have hpos : ∀ k, (Function.update z i ((z i).1, v) k).1 = (z k).1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update, hk]
  have hvel : ∀ k, (Function.update z i ((z i).1, v) k).2 =
      if k = i then v else (z k).2 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update, hk]
  have hpot : (∑ k : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => k < j),
      (‖(Function.update z i ((z i).1, v) k).1 -
        (Function.update z i ((z i).1, v) j).1‖)⁻¹)
      = ∑ k : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => k < j),
          (‖(z k).1 - (z j).1‖)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpos k, hpos j]
  unfold trkX2_energyR
  rw [hpot]
  have hsum : (∑ k : Fin N, ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
      = (∑ k : Fin N, ‖(z k).2‖ ^ 2) + (‖v‖ ^ 2 - ‖(z i).2‖ ^ 2) := by
    rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have herase : (∑ k ∈ (Finset.univ : Finset (Fin N)).erase i,
        ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
        = ∑ k ∈ (Finset.univ : Finset (Fin N)).erase i, ‖(z k).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [hvel k, ite_eq_right hki]
    rw [herase, hvel i, ite_eq_left rfl]
    ring
  rw [hsum]
  ring

/-- The energy `trkX2_energyR` is nonnegative. -/
lemma trkX2_energyR_nonneg (N : ℕ) (z : Config N) : 0 ≤ trkX2_energyR N z := by
  unfold trkX2_energyR
  have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2 : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    exact inv_nonneg.mpr (norm_nonneg _)
  linarith

/-- Derivative of the velocity slice of the energy. -/
lemma trkX2_slice_energy_hasFDerivAt (N : ℕ) (z : Config N) (i : Fin N) :
    HasFDerivAt (fun v : Pos => trkX2_energyR N (Function.update z i ((z i).1, v)))
      ((N : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ (z i).2)) (z i).2 := by
  have hfun : (fun v : Pos => trkX2_energyR N (Function.update z i ((z i).1, v))) =
      fun v : Pos => (trkX2_energyR N z - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) +
        (N : ℝ)⁻¹ * ‖v‖ ^ 2 := by
    funext v
    rw [trkX2_energyR_update_self]
    ring
  rw [hfun]
  have hnormsq : HasFDerivAt (fun v : Pos => ‖v‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (z i).2) (z i).2 :=
    (hasStrictFDerivAt_norm_sq (z i).2).hasFDerivAt
  have hmul := hnormsq.const_mul ((N : ℝ)⁻¹)
  exact hmul.const_add (trkX2_energyR N z - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2)

/-- Derivative of the square-root slice of `1 + E`. -/
lemma trkX2_sqrt_slice_energy_hasFDerivAt (N : ℕ) (z : Config N) (i : Fin N) :
    HasFDerivAt
      (fun v : Pos => Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v))))
      ((1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z))) • innerSL ℝ (z i).2)
      (z i).2 := by
  have hg := (trkX2_slice_energy_hasFDerivAt N z i).const_add 1
  have hgval : 1 + trkX2_energyR N (Function.update z i ((z i).1, (z i).2))
      = 1 + trkX2_energyR N z := by rw [Function.update_eq_self]
  have hEpos : 0 < 1 + trkX2_energyR N z := by
    have hE0 : 0 ≤ trkX2_energyR N z := by
      unfold trkX2_energyR
      have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have h2 : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => ?_)
        exact inv_nonneg.mpr (norm_nonneg _)
      linarith
    linarith
  have hne : 1 + trkX2_energyR N (Function.update z i ((z i).1, (z i).2)) ≠ 0 := by
    rw [hgval]; exact ne_of_gt hEpos
  have hsqrt := hg.sqrt hne
  have hdiff : ((N : ℝ)⁻¹ • ((2 : ℕ) • innerSL ℝ (z i).2))
      = (2 / (N : ℝ)) • innerSL ℝ (z i).2 := by
    rw [div_eq_mul_inv, mul_comm (2 : ℝ) ((N : ℝ)⁻¹)]
    have htwo : ((2 : ℕ) • innerSL ℝ (z i).2) = (2 : ℝ) • innerSL ℝ (z i).2 := by
      ext c
      simp [two_smul]
    rw [htwo, smul_smul]
  rw [hdiff] at hsqrt
  have hderiv_eq :
      (1 / (2 * Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, (z i).2))))) •
          ((2 / (N : ℝ)) • innerSL ℝ (z i).2)
        = (1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z))) • innerSL ℝ (z i).2 := by
    rw [hgval]
    simp only [smul_smul]
    congr 1
    have hs : Real.sqrt (1 + trkX2_energyR N z) ≠ 0 := Real.sqrt_ne_zero'.mpr hEpos
    by_cases hN : (N : ℝ) = 0
    · simp [hN]
    · field_simp [hs, hN]
  rw [← hderiv_eq]
  exact hsqrt


/-- Identification of the velocity gradient of `sqrt(1 + E)`. -/
lemma trkX2_slice_energy_gradient (N : ℕ) (z : Config N) (i : Fin N) :
    gradient (fun v : Pos =>
        Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2
      = (1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z))) • (z i).2 := by
  have hd := trkX2_sqrt_slice_energy_hasFDerivAt N z i
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, hd.fderiv]
  change (1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z))) * inner ℝ (z i).2 c =
    inner ℝ c ((1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z))) • (z i).2)
  rw [real_inner_smul_right, real_inner_comm c ((z i).2)]

/-- Squared norm of the velocity gradient of `sqrt(1 + E)`. -/
lemma trkX2_slice_energy_gradient_norm_sq {N : ℕ} (hN : 0 < N) (z : Config N) (i : Fin N) :
    ‖gradient (fun v : Pos =>
        Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
      = ‖(z i).2‖ ^ 2 / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
  rw [trkX2_slice_energy_gradient]
  have hEpos : 0 < 1 + trkX2_energyR N z := by
    have hE0 : 0 ≤ trkX2_energyR N z := by
      unfold trkX2_energyR
      have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have h2 : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => ?_)
        exact inv_nonneg.mpr (norm_nonneg _)
      linarith
    linarith
  have hden : 0 ≤ 1 / ((N : ℝ) * Real.sqrt (1 + trkX2_energyR N z)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : 0 < Real.sqrt (1 + trkX2_energyR N z) := Real.sqrt_pos.2 hEpos
    positivity
  rw [norm_smul, Real.norm_of_nonneg hden, mul_pow]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Real.sqrt (1 + trkX2_energyR N z) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hEpos
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [div_pow]
  have hsq : (Real.sqrt (1 + trkX2_energyR N z)) ^ 2 = 1 + trkX2_energyR N z :=
    Real.sq_sqrt hEpos.le
  field_simp [hs, hNne]
  rw [hsq]

/-- The kinetic sum is controlled by the energy. -/
lemma trkX2_kinetic_sum_le_energyR {N : ℕ} (hN : 0 < N) (z : Config N) :
    (∑ i : Fin N, ‖(z i).2‖ ^ 2) ≤ (N : ℝ) * trkX2_energyR N z := by
  unfold trkX2_energyR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpot : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    exact inv_nonneg.mpr (norm_nonneg _)
  have hE0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 +
      2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
    have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  calc (∑ i : Fin N, ‖(z i).2‖ ^ 2)
      = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2) := by
        field_simp [ne_of_gt hNpos]
    _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 +
        2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hNpos.le

/-- The sum of squared velocity gradients of `sqrt(1 + E)` is at most `1/N`. -/
lemma trkX2_carreDuChamp_energy_le {N : ℕ} (hN : 0 < N) (z : Config N) :
    ∑ i : Fin N,
        ‖gradient (fun v : Pos =>
          Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
      ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hEpos : 0 < 1 + trkX2_energyR N z := by
    have hE0 : 0 ≤ trkX2_energyR N z := by
      unfold trkX2_energyR
      have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(z i).2‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have h2 : 0 ≤ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (‖(z i).1 - (z j).1‖)⁻¹ := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => ?_)
        exact inv_nonneg.mpr (norm_nonneg _)
      linarith
    linarith
  have hstep1 : (∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = ∑ i : Fin N, ‖(z i).2‖ ^ 2 / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact trkX2_slice_energy_gradient_norm_sq hN z i
  rw [hstep1, ← Finset.sum_div]
  have hkin := trkX2_kinetic_sum_le_energyR hN z
  have hden : 0 < (N : ℝ) ^ 2 * (1 + trkX2_energyR N z) := by positivity
  calc (∑ i : Fin N, ‖(z i).2‖ ^ 2) / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z))
      ≤ ((N : ℝ) * trkX2_energyR N z) / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
        exact div_le_div_of_nonneg_right hkin hden.le
    _ = (trkX2_energyR N z / (1 + trkX2_energyR N z)) / (N : ℝ) := by
        field_simp [ne_of_gt hNpos, ne_of_gt hEpos]
    _ ≤ 1 / (N : ℝ) := by
        have hE0 : 0 ≤ trkX2_energyR N z := trkX2_energyR_nonneg N z
        have hfrac : trkX2_energyR N z / (1 + trkX2_energyR N z) ≤ 1 := by
          rw [div_le_one hEpos]
          exact le_add_of_nonneg_left zero_le_one
        exact div_le_div_of_nonneg_right hfrac hNpos.le

end VPFPChaos.Tracking.X2
