module

public import RieszChaos.ProofsB.SoftReverse.SdeLogD

/-! # Item (3): the log-likelihood expansion `sde_loglik` (prefix `sde_`)

`pathLogRatio S g (g 0) t Z = ∫_0^t (-pairKernelAverage (sdyB s) (sdeξ s Z)
  + N⁻¹ ∑_i ⟪velocityScore g s (S s Z i), E_s(x_i(s))⟫) ds`, for `2 ≤ N`, `t ∈ [0,T]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The combinatorial identity behind the symmetrisation of the pair statistic. -/
lemma sde_pair_sum {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, (if i < j then f i j + f j i else 0) = ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  have hsw : ∑ i, ∑ j, (if i < j then f j i else 0) = ∑ i, ∑ j, (if j < i then f i j else 0) := by
    rw [Finset.sum_comm]
  have h1 : ∑ i, ∑ j, (if i < j then f i j + f j i else 0)
      = ∑ i, ∑ j, (if i < j then f i j else 0) + ∑ i, ∑ j, (if j < i then f i j else 0) := by
    rw [← hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le, ne_of_gt hij]
  · simp
  · simp [hji, not_lt.mpr hji.le, ne_of_lt hji]

/-- The kernel `sdyW` is the inner product of the velocity score with the force factor. -/
lemma sde_sdyW_eq (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z z' : Phase) :
    sdyW χ d g Φ s z z' = ⟪velocityScore g s (Φ s 0 z),
      regularisedKernel 2 χ d (position (Φ s 0 z) - position (Φ s 0 z'))
        - regularisedRieszField 2 χ d g s (position (Φ s 0 z))⟫_ℝ := rfl

/-- The pointwise identity of the integrand of `sde_loglik`. -/
lemma sde_pointwise {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (Z : Config N)
    {s : ℝ} (hs : s ∈ softTimeInterval T) (hN1 : 1 ≤ N) :
    -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
        + (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ
      = -∑ i : Fin N, ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hR : ∀ y : Phase, Φ s 0 (Φ 0 s y) = y := fun y => hD.frame.sun_inverse_right h0 hs y
  set sc : Fin N → Pos := fun i => velocityScore g s (S s Z i) with hsc
  set E : Fin N → Pos := fun i => regularisedRieszField 2 χ d g s (position (S s Z i)) with hE
  set acc : Fin N → Pos := fun i => regularisedAcceleration χ d (S s Z) i with hacc
  set f : Fin N → Fin N → ℝ := fun i j =>
    ⟪sc i, regularisedKernel 2 χ d (position (S s Z i) - position (S s Z j)) - E i⟫_ℝ with hf
  have hB : ∀ i j, sdyB χ d g Φ s (sdeξ Φ S s Z i) (sdeξ Φ S s Z j) = f i j + f j i := by
    intro i j
    unfold sdyB
    rw [sde_sdyW_eq, sde_sdyW_eq]
    simp only [sdeξ, hR]
    rfl
  have hpKA : pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
      = (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
    unfold pairKernelAverage
    congr 1
    simp only [hB]
    exact sde_pair_sum f
  have hN : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hrow : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j
      = (N : ℝ) * ⟪velocityScore g s (S s Z i), regularisedAcceleration χ d (S s Z) i⟫_ℝ
        - ((N : ℝ) - 1) * ⟪velocityScore g s (S s Z i),
            regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
    intro i
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hN1, Nat.cast_one]
    have hacc_i : regularisedAcceleration χ d (S s Z) i
        = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
            regularisedKernel 2 χ d (position (S s Z i) - position (S s Z j)) := by
      unfold regularisedAcceleration
      simp only [configPosition]
    have hsum1 : ∑ j ∈ Finset.univ.erase i, f i j
        = ⟪velocityScore g s (S s Z i), ∑ j ∈ Finset.univ.erase i,
            regularisedKernel 2 χ d (position (S s Z i) - position (S s Z j))⟫_ℝ
          - ((Finset.univ.erase i).card : ℝ)
            * ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
      simp only [hf, hE, hsc, inner_sub_right, Finset.sum_sub_distrib, inner_sum, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsum1, hcard, hacc_i, real_inner_smul_right]
    field_simp
  rw [hpKA]
  simp only [hrow, inner_sub_right, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

/-- **Item (3).** The path log-likelihood ratio expanded along the regularised particle flow. -/
theorem sde_loglik {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (hN : 2 ≤ N)
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    pathLogRatio S g (g 0) t Z
      = ∫ s in (0 : ℝ)..t, (-pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
          + (N : ℝ)⁻¹ * ∑ i : Fin N,
            ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have hsub : ∀ r ∈ Icc 0 t, r ∈ softTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans htT⟩
  have hcontS : Continuous (fun τ : ℝ => S τ Z) :=
    continuous_iff_continuousAt.2 (fun τ => (hS.deriv τ Z).continuousAt)
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  -- the per-particle fundamental theorem of calculus
  have hF : ∀ i : Fin N,
      ∫ s in (0 : ℝ)..t, ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ
        = Real.log (g t (S t Z i)) - Real.log (g 0 (S 0 Z i)) := by
    intro i
    refine sde_ftc_of_hasDeriv (F := fun τ : ℝ => Real.log (g τ (S τ Z i)))
      (M := C * (C * (1 / d ^ 2) * N + C)) ht0 ?_ ?_ ?_
    · have hgc : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (softTimeInterval T ×ˢ univ) :=
        hD.regularity.joint_contDiff.continuousOn
      have hmap : ContinuousOn (fun τ : ℝ => (τ, S τ Z i)) (Icc 0 t) :=
        (continuous_id.prodMk ((continuous_apply i).comp hcontS)).continuousOn
      have hcomp : ContinuousOn (fun τ : ℝ => g τ (S τ Z i)) (Icc 0 t) :=
        hgc.comp hmap (fun τ hτ => ⟨hsub τ hτ, mem_univ _⟩)
      exact hcomp.log (fun τ hτ => (hD.pos τ (hsub τ hτ) _).ne')
    · intro r hr
      exact sde_log_deriv hD hS Z ⟨hr.1, lt_of_lt_of_le hr.2 htT⟩ i
    · intro r hr
      have hr' : r ∈ softTimeInterval T := ⟨hr.1.le, (lt_of_lt_of_le hr.2 htT).le⟩
      calc |⟪velocityScore g r (S r Z i), regularisedAcceleration χ d (S r Z) i
            - regularisedRieszField 2 χ d g r (position (S r Z i))⟫_ℝ|
          ≤ ‖velocityScore g r (S r Z i)‖ * ‖regularisedAcceleration χ d (S r Z) i
            - regularisedRieszField 2 χ d g r (position (S r Z i))‖ := abs_real_inner_le_norm _ _
        _ ≤ C * (‖regularisedAcceleration χ d (S r Z) i‖
            + ‖regularisedRieszField 2 χ d g r (position (S r Z i))‖) :=
          mul_le_mul (hD.score r hr' _) (norm_sub_le _ _) (norm_nonneg _) hC0
        _ ≤ C * (C * (1 / d ^ 2) * N + C) :=
          mul_le_mul_of_nonneg_left (add_le_add (sde_acc_bound hD hN1 (S r Z) i)
            (hD.field r hr' _)) hC0
  -- the integrands agree with the pointwise identity
  have hint : ∀ i : Fin N, IntervalIntegrable (fun s => ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ) volume 0 t := by
    intro i
    refine sde_intervalIntegrable_of_hasDeriv (M := C * (C * (1 / d ^ 2) * N + C)) ht0
      (fun r hr => sde_log_deriv hD hS Z ⟨hr.1, lt_of_lt_of_le hr.2 htT⟩ i) ?_
    intro r hr
    have hr' : r ∈ softTimeInterval T := ⟨hr.1.le, (lt_of_lt_of_le hr.2 htT).le⟩
    calc |⟪velocityScore g r (S r Z i), regularisedAcceleration χ d (S r Z) i
            - regularisedRieszField 2 χ d g r (position (S r Z i))⟫_ℝ|
          ≤ ‖velocityScore g r (S r Z i)‖ * ‖regularisedAcceleration χ d (S r Z) i
            - regularisedRieszField 2 χ d g r (position (S r Z i))‖ := abs_real_inner_le_norm _ _
        _ ≤ C * (‖regularisedAcceleration χ d (S r Z) i‖
            + ‖regularisedRieszField 2 χ d g r (position (S r Z i))‖) :=
          mul_le_mul (hD.score r hr' _) (norm_sub_le _ _) (norm_nonneg _) hC0
        _ ≤ C * (C * (1 / d ^ 2) * N + C) :=
          mul_le_mul_of_nonneg_left (add_le_add (sde_acc_bound hD hN1 (S r Z) i)
            (hD.field r hr' _)) hC0
  have hcongr : ∫ s in (0 : ℝ)..t, (-pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
          + (N : ℝ)⁻¹ * ∑ i : Fin N,
            ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      = ∫ s in (0 : ℝ)..t, -∑ i : Fin N, ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht0] at hs
    exact sde_pointwise hD Z (hsub s hs) hN1
  rw [hcongr, intervalIntegral.integral_neg]
  have hsumint : ∫ s in (0 : ℝ)..t, ∑ i : Fin N, ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ
      = ∑ i : Fin N, ∫ s in (0 : ℝ)..t, ⟪velocityScore g s (S s Z i),
          regularisedAcceleration χ d (S s Z) i
            - regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ :=
    intervalIntegral.integral_finsetSum (fun i _ => hint i)
  rw [hsumint]
  simp only [hF]
  unfold pathLogRatio
  rw [hS.zero Z, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end RieszChaos.ProofsB
