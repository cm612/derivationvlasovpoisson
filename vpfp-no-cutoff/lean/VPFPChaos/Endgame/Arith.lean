module

public import VPFPChaos.Hierarchy.Defs
public import VPFPChaos.Hierarchy.Comparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Integral Gronwall with a nonnegative source and the powers of the
particle number in the VPFP endgame. -/

@[expose] public section

namespace VPFPChaos

open MeasureTheory Set
open VPFPChaos.Hierarchy (Dd)

/-- The inner force cutoff radius. -/
noncomputable def bR (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))

/-- The dimension exponent after Hölder with (p=256). -/
noncomputable def d0 : ℝ := 3 * (1 - 1 / 256)

/-- A nonnegative source of total integral at most `R` contributes at
most `C1 * R * exp (C1 * T)` to the Gronwall estimate. -/
theorem gronwall_source {T : ℝ} (hT : 0 ≤ T) {u a r : ℝ → ℝ} {C1 R : ℝ} (hC1 : 0 ≤ C1)
    (hu : ∀ t ∈ Icc 0 T, u t = ∫ s in (0 : ℝ)..t, a s) (hai : IntervalIntegrable a volume 0 T)
    (hr : IntervalIntegrable r volume 0 T) (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hrR : ∫ s in (0 : ℝ)..T, r s ≤ R) (ha : ∀ t ∈ Icc 0 T, a t ≤ C1 * (u t + r t)) :
    u T ≤ C1 * R * Real.exp (C1 * T) := by
  let p : ℝ → ℝ := fun t => max 0 (min t T)
  have hp t : p t ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hp' {t : ℝ} (ht : t ∈ Icc 0 T) : p t = t := by simp [p, min_eq_left ht.2, max_eq_right ht.1]
  have hpc : Continuous p := by fun_prop
  let U := fun t : ℝ => ∫ s in (0 : ℝ)..p t, a s
  have hzero : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hUc : Continuous U :=
    (intervalIntegral.continuousOn_primitive_interval' hai hzero).comp_continuous hpc
      (fun t => by simpa only [uIcc_of_le hT] using hp t)
  have hU {t : ℝ} (ht : t ∈ Icc 0 T) : U t = u t := by simp only [U, hp' ht, hu t ht]
  let B := C1 * R
  let V := fun t : ℝ => B + ∫ s in (0 : ℝ)..p t, C1 * U s
  have hC : Continuous (fun s => C1 * U s) := continuous_const.mul hUc
  have hVc : Continuous V := continuous_const.add
    ((intervalIntegral.continuousOn_primitive_interval' (hC.intervalIntegrable 0 T) hzero).comp_continuous hpc
      (fun t => by simpa only [uIcc_of_le hT] using hp t))
  have hV0 : V 0 = B := by simp [V, hp' (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)]
  have huv (t : ℝ) (ht : t ∈ Icc 0 T) : u t ≤ V t := by
    have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have ha' := hai.mono_set hs
    have hr' := hr.mono_set hs
    have hrt := (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun s hs => hr0 s ⟨hs.1.le,hs.2⟩))) hr).trans hrR
    rw [hu t ht]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, (C1 * U s + C1 * r s) := by
        apply intervalIntegral.integral_mono_on ht.1 ha'
          ((hC.intervalIntegrable _ _).add (hr'.const_mul C1))
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [hU hs', ← mul_add]
        exact ha s hs'
      _ ≤ V t := by
        change _ ≤ B + ∫ s in (0 : ℝ)..p t, C1 * U s
        rw [intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hr'.const_mul C1), hp' ht]
        simp only [intervalIntegral.integral_const_mul, B]
        linarith only [mul_le_mul_of_nonneg_left hrt hC1]
  have hVeq (t : ℝ) : V t = V (p t) := by simp only [V, hp' (hp t)]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc.continuousOn
  have hbd (t : ℝ) : |V t| ≤ M := by
    rw [hVeq t, ← Real.norm_eq_abs]
    exact hM _ (hp t)
  have hineq (t : ℝ) (ht : t ∈ Icc 0 T) : V t ≤ V 0 + ∫ s in (0 : ℝ)..t, C1 * V s := by
    change B + (∫ s in (0 : ℝ)..p t, C1 * U s) ≤ V 0 + ∫ s in (0 : ℝ)..t, C1 * V s
    rw [hV0, hp' ht]
    refine add_le_add le_rfl ?_
    apply intervalIntegral.integral_mono_on ht.1 (hC.intervalIntegrable _ _)
      ((continuous_const.mul hVc).intervalIntegrable _ _)
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hU hs']
    exact mul_le_mul_of_nonneg_left (huv s hs') hC1
  have ht : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  simpa only [hV0, B] using (huv T ht).trans
    (VPFPChaos.Hierarchy.gronwall_int C1 hC1 hVc.measurable hbd hineq T ht)

/-- Power identities and comparisons used to bound the energy and the
cost of switching a marked particle at the cutoff. -/
theorem exponents (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * bR N ^ (d0 - 1) = (N : ℝ) ^ (259 / 384 : ℝ) ∧ bR N ^ (d0 - 4) = (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (Dd N)⁻¹ ≤ (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (N : ℝ) ^ (1 + 1 / 256 : ℝ) * Dd N ^ (2 * (d0 - 2)) ≤ (N : ℝ) ^ (259 / 384 : ℝ) ∧
    (N : ℝ) ^ (259 / 384 : ℝ) ≤ (N : ℝ) ^ (17 / 25 : ℝ) ∧
    (N : ℝ) * bR N ^ (d0 - 1) = (N : ℝ) ^ (-(125 / 384 : ℝ)) := by
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := zero_lt_one.trans_le h1
  have hpow : ∀ {x y : ℝ}, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le h1 h
  refine ⟨?_,?_,?_,?_,hpow (by norm_num),?_⟩
  · rw [bR, ← Real.rpow_mul hpos.le, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hpos]
    congr 1
    norm_num [d0]
  · rw [bR, ← Real.rpow_mul hpos.le]
    congr 1
    norm_num [d0]
  · rw [Dd, ← Real.rpow_neg hpos.le]
    apply hpow
    norm_num
  · rw [Dd, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    apply hpow
    norm_num [d0]
  · conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [bR, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1
    norm_num [d0]

end VPFPChaos
