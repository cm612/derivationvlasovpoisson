module

public import RieszChaos.ProofsB.BackwardFlowChain
public import RieszChaos.ProofsB.RowBound
public import RieszChaos.ProofsB.KernelBridge

/-!
# Deterministic pair/single-particle decomposition of the field derivative

Starting from `derivWithin_pulledBackEmpiricalField_eq_sum`, this file rewrites
the transport derivative of the pulled-back empirical field as

* an ordered off-diagonal pair sum `N^{-3/2} ∑_{i≠j} H_s(Z_i,Z_j)` with
  `H_s(z,z') = B_s(z,z') + C_s(z')`,
  `B_s(z,z') = D_z(a_s∘Φ_{0,s})(z)(0, K(x-x') - E_s(x))`,
  `C_s(w) = (T_s^* a_s)(Φ_{0,s} w)`;
* a single-particle remainder `N^{-3/2} ∑_i R_s(Z_i)`, where
  `R_s(z) = C_s(z) - D_z(a_s∘Φ_{0,s})(z)(0,E_s(x))`.

This is the exact deterministic algebraic interface for the centered pair
kernel `H_s` used in the paper.  We also record the uniform pointwise `C_b^1`
bounds on `C_s`, `R_s` and `H_s` in terms of `IsCbOneBound (a s) A`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos.ProofsB
open RieszChaos

/-- The physical-time test `g_s(z) = a_s(Φ_{0,s} z)`. -/
noncomputable def plcPhysicalTest (a : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → ℝ :=
  fun z : Phase => a s (Φ 0 s z)

/-- The adjoint-action value `C_s(w) = (T_s^* a_s)(Φ_{0,s} w)` appearing in
the expansion of the empirical field derivative. -/
noncomputable def plcAdjointAt (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (a : ℝ → Phase → ℝ)
    (w : Phase) : ℝ :=
  ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s w) z' * a s z'
    ∂(vlasovMeasure f 0)

/-- The gradient term `B_s(z,z')` of the centered pair kernel. -/
noncomputable def plcPairB (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (a : ℝ → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  fderiv ℝ (plcPhysicalTest a Φ s) z (0, linearisedForceKernel 2 f s z z')

/-- The centered pair kernel `H_s(z,z') = B_s(z,z') + C_s(z')`. -/
noncomputable def plcPairH (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (a : ℝ → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  plcPairB f Φ s a z z' + plcAdjointAt f Φ s a z'

/-- The single-particle remainder `R_s(z) = C_s(z) - D g_s(z)(0,E_s(x))`. -/
noncomputable def plcSingleR (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (a : ℝ → Phase → ℝ)
    (z : Phase) : ℝ :=
  plcAdjointAt f Φ s a z -
    fderiv ℝ (plcPhysicalTest a Φ s) z (0, rieszField 2 f s (position z))

private lemma fin_sum_erase_eq_ite {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F i j else 0 := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  calc
    (∑ j ∈ Finset.univ.erase i, F i j)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j), F i j := by
          congr 1
          ext j
          simp [Finset.mem_erase, ne_comm]
    _ = ∑ j : Fin N, if i ≠ j then F i j else 0 := by
          rw [Finset.sum_filter]

private lemma fin_sum_erase_const {N : ℕ} (C : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, C j) =
      ((N : ℝ) - 1) * ∑ j : Fin N, C j := by
  have h : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i, C j) =
      (∑ j : Fin N, C j) - C i := by
    intro i
    exact Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ _i : Fin N, ∑ j : Fin N, C j) =
      (N : ℝ) * ∑ j : Fin N, C j := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  rw [hconst]
  ring

/-- Exact deterministic decomposition of the pulled-back empirical-field
derivative into the ordered centered pair sum and the single-particle
remainder. -/
theorem derivWithin_pulledBackEmpiricalField_eq_pair_plus_single {T : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) (ha : IsBackwardTest 2 T f Φ a)
    {N : ℕ} (hN : 1 ≤ N) (S : ℝ → Config N → Config N)
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (Z : Config N) (hZ : IsCollisionFree Z) :
    derivWithin (fun r : ℝ =>
        pulledBackEmpiricalField (backwardCharacteristic Φ) r (a r) (S (r - s) Z))
      (profileTimeInterval T) s =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) *
          (∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then plcPairH f Φ s a (Z i) (Z j) else 0) +
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * (∑ i : Fin N, plcSingleR f Φ s a (Z i)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hpow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h := Real.rpow_add hNpos (-(3 / 2 : ℝ)) (1 : ℝ)
    have harg : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
    rw [harg, Real.rpow_one] at h
    exact h.symm
  rw [derivWithin_pulledBackEmpiricalField_eq_sum hbase hframe a ha S hS hs Z hZ]
  let G : Fin N → ℝ := fun i => plcAdjointAt f Φ s a (Z i)
  let g : Phase → ℝ := plcPhysicalTest a Φ s
  let E : Fin N → Pos := fun i => rieszField 2 f s (position (Z i))
  let B : Fin N → Fin N → ℝ := fun i j => plcPairB f Φ s a (Z i) (Z j)
  let DgE : Fin N → ℝ := fun i => fderiv ℝ g (Z i) (0, E i)
  have hforce : ∀ i : Fin N,
      ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i - E i) =
        (N : ℝ)⁻¹ • (∑ j ∈ Finset.univ.erase i,
          ((0 : Pos), linearisedForceKernel 2 f s (Z i) (Z j))) -
          (N : ℝ)⁻¹ • ((0 : Pos), E i) := by
    intro i
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_sum,
        Finset.sum_const_zero, smul_zero, sub_self]
    · simp only [Prod.snd_sub, Prod.smul_snd,
        Prod.snd_sum, E, position, RieszChaos.rieszAcceleration, linearisedForceKernel, configPosition]
      have hcard : (Finset.univ.erase i).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      have hsum_sub : (∑ j ∈ Finset.univ.erase i,
            (rieszKernel 2 ((Z i).1 - (Z j).1) - rieszField 2 f s (Z i).1)) =
          (∑ j ∈ Finset.univ.erase i, rieszKernel 2 ((Z i).1 - (Z j).1)) -
            (((N : ℝ) - 1) • rieszField 2 f s (Z i).1) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_const, hcard]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN]
          norm_num
        rw [← Nat.cast_smul_eq_nsmul ℝ, hcast]
      rw [hsum_sub]
      rw [smul_sub, smul_smul, sub_sub, ← add_smul]
      have hcoef : (N : ℝ)⁻¹ * ((N : ℝ) - 1) + (N : ℝ)⁻¹ = 1 := by
        field_simp [hNne]
        ring
      rw [hcoef]
      simp

  have hR : ∀ i : Fin N,
      fderiv ℝ g (Z i) ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i - E i) =
        (N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, B i j) - (N : ℝ)⁻¹ * DgE i := by
    intro i
    have h := congrArg (fderiv ℝ g (Z i)) (hforce i)
    simp only [map_sub, map_smul, map_sum, smul_eq_mul, g] at h
    exact h
  have hInv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_one]
  have hpow2 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹ = (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := Real.rpow_add hNpos (-(1 / 2 : ℝ)) (-(1 : ℝ))
    have harg : (-(1 / 2 : ℝ) + -(1 : ℝ)) = -(3 / 2 : ℝ) := by norm_num
    rw [harg, ← hInv] at h
    exact h.symm
  change (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∑ i : Fin N,
      (G i + fderiv ℝ g (Z i) ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i - E i))) =
    (N : ℝ) ^ (-(3 / 2 : ℝ)) *
        (∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then plcPairH f Φ s a (Z i) (Z j) else 0) +
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * (∑ i : Fin N, plcSingleR f Φ s a (Z i))
  have hSum1 :
      (∑ i : Fin N, (G i + ((N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, B i j) -
          (N : ℝ)⁻¹ * DgE i))) =
        (∑ i : Fin N, G i) + (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, B i j) -
          (N : ℝ)⁻¹ * (∑ i : Fin N, DgE i) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin N, (N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, B i j)) =
        (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, B i j) :=
      (Finset.mul_sum Finset.univ (fun i : Fin N => ∑ j ∈ Finset.univ.erase i, B i j)
        (N : ℝ)⁻¹).symm
    have h2 : (∑ i : Fin N, (N : ℝ)⁻¹ * DgE i) =
        (N : ℝ)⁻¹ * (∑ i : Fin N, DgE i) :=
      (Finset.mul_sum Finset.univ (fun i : Fin N => DgE i) (N : ℝ)⁻¹).symm
    rw [h1, h2]
    ring
  have hSumB :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (B i j + G j)) =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, B i j) +
          ((N : ℝ) - 1) * (∑ i : Fin N, G i) := by
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)]
    rw [Finset.sum_add_distrib, fin_sum_erase_const G]
  have hPair :
      (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then plcPairH f Φ s a (Z i) (Z j) else 0) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (B i j + G j) := by
    rw [← fin_sum_erase_eq_ite]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp [plcPairH, B, G]
  have hSingle :
      (∑ i : Fin N, plcSingleR f Φ s a (Z i)) =
        (∑ i : Fin N, G i) - (∑ i : Fin N, DgE i) := by
    have hterm : ∀ i : Fin N, plcSingleR f Φ s a (Z i) = G i - DgE i := by
      intro i
      simp [plcSingleR, G, DgE, E, g]
    simp_rw [hterm]
    exact Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin N))) (f := G) (g := DgE)
  -- replace the summands
  have hStep :
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∑ i : Fin N,
        (G i + fderiv ℝ g (Z i) ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i - E i))) =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (∑ i : Fin N,
        (G i + ((N : ℝ)⁻¹ * (∑ j ∈ Finset.univ.erase i, B i j) -
          (N : ℝ)⁻¹ * DgE i))) := by
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hR i]
  rw [hStep, hSum1]
  rw [hPair, hSumB, hSingle]
  -- final scalar algebra
  set SC : ℝ := ∑ i : Fin N, G i with hSC
  set SB : ℝ := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, B i j with hSB
  set SE : ℝ := ∑ i : Fin N, DgE i with hSE
  have hL : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (SC + (N : ℝ)⁻¹ * SB - (N : ℝ)⁻¹ * SE) =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB + (N : ℝ) ^ (-(1 / 2 : ℝ)) * SC -
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by
    calc
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (SC + (N : ℝ)⁻¹ * SB - (N : ℝ)⁻¹ * SE)
          = (N : ℝ) ^ (-(1 / 2 : ℝ)) * SC +
              ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹) * SB -
              ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)⁻¹) * SE := by ring
      _ = (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB + (N : ℝ) ^ (-(1 / 2 : ℝ)) * SC -
            (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by rw [hpow2]; ring
  have hR : (N : ℝ) ^ (-(3 / 2 : ℝ)) * (SB + ((N : ℝ) - 1) * SC) +
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * (SC - SE) =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB + (N : ℝ) ^ (-(1 / 2 : ℝ)) * SC -
        (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by
    calc
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * (SB + ((N : ℝ) - 1) * SC) +
          (N : ℝ) ^ (-(3 / 2 : ℝ)) * (SC - SE)
          = (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB +
              ((N : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) - 1)) * SC +
              (N : ℝ) ^ (-(3 / 2 : ℝ)) * SC -
              (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by ring
      _ = (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB +
              ((N : ℝ) ^ (-(3 / 2 : ℝ)) * (N : ℝ)) * SC -
              (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by ring
      _ = (N : ℝ) ^ (-(3 / 2 : ℝ)) * SB + (N : ℝ) ^ (-(1 / 2 : ℝ)) * SC -
            (N : ℝ) ^ (-(3 / 2 : ℝ)) * SE := by rw [hpow]
  rw [hL]
  exact hR.symm

/-- Uniform pointwise bound for the adjoint-action term `C_s`. -/
theorem plcAdjointAt_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ w : Phase, |plcAdjointAt f Φ s a w| ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := pl_transposedKernel_action_bound_cbOne hbase hframe
  refine ⟨C, hC0, fun s hs a A hA w => ?_⟩
  exact hC s hs (a s) A hA (Φ 0 s w)

/-- Uniform bound for the derivative of the physical-time test
`g_s = a_s ∘ Φ_{0,s}`. -/
theorem plcPhysicalTest_fderiv_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z : Phase, ‖fderiv ℝ (plcPhysicalTest a Φ s) z‖ ≤ C * A := by
  obtain ⟨M, hM0, hM⟩ := backwardTest_pullback_cbOne_bound hbase hframe
  refine ⟨M + 1, by linarith, fun s hs a A hA z => ?_⟩
  have h := (hM s hs (a s) A hA).2.2 z
  have hfun : (fun y : Phase => a s (Φ 0 s y)) = plcPhysicalTest a Φ s := rfl
  rw [hfun] at h
  have hnn : 0 ≤ |plcPhysicalTest a Φ s z| := abs_nonneg _
  have hle : ‖fderiv ℝ (plcPhysicalTest a Φ s) z‖ ≤ A * (1 + M) := by linarith
  have hcoef : A * (1 + M) = (M + 1) * A := by ring
  linarith

/-- Uniform pointwise bound for the single-particle remainder `R_s`. -/
theorem plcSingleR_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z : Phase, |plcSingleR f Φ s a z| ≤ C * A := by
  obtain ⟨C1, hC10, hC1⟩ := plcAdjointAt_bound hbase hframe
  obtain ⟨C2, hC20, hC2⟩ := plcPhysicalTest_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨C1 + C2 * CE, add_nonneg hC10 (mul_nonneg hC20 hCE0),
    fun s hs a A hA z => ?_⟩
  have hA0 : 0 ≤ A := hA.1
  have hc := hC1 s hs a A hA z
  have hd := hC2 s hs a A hA z
  have hE : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hs (position z)
  have hdg : |fderiv ℝ (plcPhysicalTest a Φ s) z (0, rieszField 2 f s (position z))|
      ≤ (C2 * A) * CE := by
    calc
      |fderiv ℝ (plcPhysicalTest a Φ s) z (0, rieszField 2 f s (position z))|
          = ‖fderiv ℝ (plcPhysicalTest a Φ s) z (0, rieszField 2 f s (position z))‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (plcPhysicalTest a Φ s) z‖ *
            ‖((0 : Pos), rieszField 2 f s (position z))‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C2 * A) * CE := by
            refine mul_le_mul hd ?_ (norm_nonneg _) (mul_nonneg hC20 hA0)
            simpa using hE
  have htri : |plcSingleR f Φ s a z| ≤
      |plcAdjointAt f Φ s a z| +
        |fderiv ℝ (plcPhysicalTest a Φ s) z (0, rieszField 2 f s (position z))| := by
    unfold plcSingleR
    exact abs_sub _ _
  calc
    |plcSingleR f Φ s a z|
        ≤ C1 * A + (C2 * A) * CE := by
          refine htri.trans (add_le_add hc hdg)
    _ = (C1 + C2 * CE) * A := by ring

/-- Uniform pointwise bound for the centered pair kernel `H_s`, showing the
only singularity is the Riesz kernel factor. -/
theorem plcPairH_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z z' : Phase,
          |plcPairH f Φ s a z z'| ≤
            C * A * (1 + ‖rieszKernel 2 (position z - position z')‖) := by
  obtain ⟨C1, hC10, hC1⟩ := plcAdjointAt_bound hbase hframe
  obtain ⟨C2, hC20, hC2⟩ := plcPhysicalTest_fderiv_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  refine ⟨C1 + C2 * CE + C2, by positivity, fun s hs a A hA z z' => ?_⟩
  have hA0 : 0 ≤ A := hA.1
  have hc := hC1 s hs a A hA z'
  have hd := hC2 s hs a A hA z
  have hE : ‖rieszField 2 f s (position z)‖ ≤ CE := hCE s hs (position z)
  have hF : ‖linearisedForceKernel 2 f s z z'‖ ≤
      ‖rieszKernel 2 (position z - position z')‖ + CE := by
    unfold linearisedForceKernel
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hE)
  have hB : |plcPairB f Φ s a z z'| ≤
      C2 * A * (‖rieszKernel 2 (position z - position z')‖ + CE) := by
    calc
      |plcPairB f Φ s a z z'|
          = ‖fderiv ℝ (plcPhysicalTest a Φ s) z (0, linearisedForceKernel 2 f s z z')‖ := by
            unfold plcPairB
            rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (plcPhysicalTest a Φ s) z‖ *
            ‖((0 : Pos), linearisedForceKernel 2 f s z z')‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C2 * A) * (‖rieszKernel 2 (position z - position z')‖ + CE) := by
            refine mul_le_mul hd ?_ (norm_nonneg _) (mul_nonneg hC20 hA0)
            simpa using hF
  have htri : |plcPairH f Φ s a z z'| ≤
      |plcPairB f Φ s a z z'| + |plcAdjointAt f Φ s a z'| := by
    unfold plcPairH
    exact abs_add_le (plcPairB f Φ s a z z') (plcAdjointAt f Φ s a z')
  have hK0 : 0 ≤ ‖rieszKernel 2 (position z - position z')‖ := norm_nonneg _
  have hC0 : 0 ≤ C1 + C2 * CE + C2 := by positivity
  calc
    |plcPairH f Φ s a z z'|
        ≤ C2 * A * (‖rieszKernel 2 (position z - position z')‖ + CE) + C1 * A := by
          refine htri.trans (add_le_add hB hc)
    _ = (C2 * A * CE + C1 * A) + C2 * A * ‖rieszKernel 2 (position z - position z')‖ := by ring
    _ ≤ (C1 + C2 * CE + C2) * A *
          (1 + ‖rieszKernel 2 (position z - position z')‖) := by
          have hnonneg : 0 ≤ C2 * A + C1 * A * ‖rieszKernel 2 (position z - position z')‖ +
              C2 * CE * A * ‖rieszKernel 2 (position z - position z')‖ := by
            have h1 : 0 ≤ C2 * A := mul_nonneg hC20 hA0
            have h2 : 0 ≤ C1 * A * ‖rieszKernel 2 (position z - position z')‖ :=
              mul_nonneg (mul_nonneg hC10 hA0) hK0
            have h3 : 0 ≤ C2 * CE * A * ‖rieszKernel 2 (position z - position z')‖ :=
              mul_nonneg (mul_nonneg (mul_nonneg hC20 hCE0) hA0) hK0
            linarith
          have hdiff : (C1 + C2 * CE + C2) * A *
                (1 + ‖rieszKernel 2 (position z - position z')‖) -
              (C2 * A * CE + C1 * A + C2 * A * ‖rieszKernel 2 (position z - position z')‖) =
              C2 * A + C1 * A * ‖rieszKernel 2 (position z - position z')‖ +
                C2 * CE * A * ‖rieszKernel 2 (position z - position z')‖ := by ring
          linarith

/-- On the separated-minimum-distance event, the pair kernel is uniformly
bounded by `C A (1 + r^{-2})`. -/
theorem plcPairH_bound_of_minSeparation {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ {N : ℕ} {r : ℝ}, 0 < r → ∀ {Z : Config N},
          (∀ i j : Fin N, i ≠ j → r ≤ ‖position (Z i) - position (Z j)‖) →
          ∀ i j : Fin N, i ≠ j →
            |plcPairH f Φ s a (Z i) (Z j)| ≤ C * A * (1 + r ^ (-(2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := plcPairH_bound hbase hframe
  refine ⟨C, hC0, fun s hs a A hA N r hr Z hsep i j hij => ?_⟩
  have hK : ‖rieszKernel 2 (position (Z i) - position (Z j))‖ ≤ r ^ (-(2 : ℝ)) := by
    by_cases hzero : position (Z i) - position (Z j) = 0
    · rw [hzero, rieszKernel_zero, norm_zero]
      exact Real.rpow_nonneg hr.le _
    · rw [norm_rieszKernel 2 hzero]
      exact Real.rpow_le_rpow_of_nonpos hr (hsep i j hij) (by norm_num)
  have hbasele := hC s hs a A hA (Z i) (Z j)
  have hA0 : 0 ≤ A := hA.1
  have hnonneg : 0 ≤ C * A := mul_nonneg hC0 hA0
  have hle : 1 + ‖rieszKernel 2 (position (Z i) - position (Z j))‖ ≤
      1 + r ^ (-(2 : ℝ)) := by linarith
  calc
    |plcPairH f Φ s a (Z i) (Z j)|
        ≤ C * A * (1 + ‖rieszKernel 2 (position (Z i) - position (Z j))‖) := hbasele
    _ ≤ C * A * (1 + r ^ (-(2 : ℝ))) := mul_le_mul_of_nonneg_left hle hnonneg

/-- The minimum-separation event is contained in the collision-free set. -/
lemma isCollisionFree_of_minSeparation {N : ℕ} {r : ℝ} (hr : 0 < r) {Z : Config N}
    (hsep : ∀ i j : Fin N, i ≠ j → r ≤ ‖position (Z i) - position (Z j)‖) :
    IsCollisionFree Z := by
  intro i j hij heq
  have h := hsep i j hij
  rw [heq, sub_self, norm_zero] at h
  linarith


end RieszChaos.ProofsB
