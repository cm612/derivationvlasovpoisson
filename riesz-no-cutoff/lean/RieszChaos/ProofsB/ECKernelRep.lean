module

public import RieszChaos.ProofsB.ECPairing2
public import RieszChaos.ProofsB.ECM1FixedTime
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import RieszChaos.ProofsB.ECM1PValueBound
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs
open RieszChaos.ProofsB.M6

set_option maxHeartbeats 790000 in
/-- The `Pkernel` component of any exact-Coulomb operator record agrees with
the canonical kernel `m6CanonP` on the soft time interval. -/
theorem exactCoulomb_Pkernel_eq_canon
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ∀ z z' : Phase, D.ops.Pkernel N s t z z' = M6.m6CanonP D.base D.frame N s t z z' := by
  have hNpos : 0 < N := by omega
  have hN0 : N ≠ 0 := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure :=
    soft_isOpenPosMeasure_vlasovMeasure_zero hf hT0
  have hΦf : SoftVlasovFrameFields T0 f D.Φ := ec_frameFields D
  let μ0 := vlasovMeasure f 0
  let K : ℝ → Phase → Phase → ℝ := fun r => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r
  -- Step 1: equality of generators on the soft interval.
  have hTdeq : ∀ r ∈ softTimeInterval T0, D.ops.Td N r = M6.m6Td D.base D.frame N r := by
    intro r hr
    exact M6.m4_represents_unique (D.ops.Td_rep N r hr) (M6.m6Td_rep D.base D.frame hN r hr)
  -- Step 2: equality of propagators.
  have hTc : ContinuousOn (D.ops.Td N) (softTimeInterval T0) :=
    ec_Td_continuousOn D hNpos
  have hV : IsLinearisedPropagator (Set.Icc (0 : ℝ) T0) K (D.ops.Td N)
      (fun u v => pr_U (kpExt (D.ops.Td N) 0 T0) u v) :=
    kp_isProp (a := (0 : ℝ)) (b := T0) (K := K) (T := D.ops.Td N)
      (fun r hr => D.ops.Td_rep N r ⟨hr.1, hr.2⟩)
      (by simpa only [softTimeInterval] using hTc) hT0.le
  have hid := IsLinearisedPropagator.unique (D.ops.Ud_prop N) hV
    (by simpa only [softTimeInterval] using hTc)
  have hTXeq : kpExt (D.ops.Td N) 0 T0 = M6.m6TX D.base D.frame N := by
    funext r
    have hr : kpProj 0 T0 r ∈ softTimeInterval T0 := kpProj_mem hT0.le r
    simp only [kpExt, M6.m6TX]
    rw [hTdeq _ hr]
  have hUdeq : ∀ a ∈ softTimeInterval T0, ∀ b ∈ softTimeInterval T0,
      D.ops.Ud N a b = pr_U (M6.m6TX D.base D.frame N) a b := by
    intro a ha b hb
    rw [show D.ops.Ud N a b = pr_U (kpExt (D.ops.Td N) 0 T0) a b from
      hid b hb a ha, hTXeq]
  -- Step 3: both kernels represent the same operator.
  let hK : M6.WKernel (vlasovMeasure f 0)
      (fun r z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ
        (kpProj 0 T0 r) z z') :=
    M6.m6W hf (M6.m6_frameFields D.frame) hT0 hχ hd
  have hTXc : Continuous (M6.m6TX D.base D.frame N) :=
    M6.m6TX_cont D.base D.frame hN
  obtain ⟨M, hM0, hM⟩ := M6.m6TX_exists_bound D.base D.frame hN
  have hTXrep : ∀ r : ℝ, RepresentsIntegralOperator
      (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ
        (kpProj 0 T0 r) z z') (M6.m6TX D.base D.frame N r) :=
    M6.m6TX_rep D.base D.frame hN
  have hcanon : ∀ z z' : Phase, M6.m6CanonP D.base D.frame N s t z z' =
      M6.kp10P hK (M6.m6TX D.base D.frame N) s t z z' := by
    intro z z'
    unfold M6.m6CanonP
    rw [dite_eq_right hN0]
  have hPrep : RepresentsIntegralOperator (D.ops.Pkernel N s t)
      (P_R (D.ops.Ud N) s t) :=
    D.ops.Pkernel_rep N s hs t ht
  have hKrep : RepresentsIntegralOperator
      (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ
        (kpProj 0 T0 s) z z') (M6.m6TX D.base D.frame N s) :=
    hTXrep s
  have hKrep' : RepresentsIntegralOperator
      (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')
      (M6.m6TX D.base D.frame N s) := by
    have hproj : kpProj 0 T0 s = s := kpProj_of_mem ⟨hs.1, hs.2⟩
    simpa only [hproj] using hKrep
  have hKprep : RepresentsIntegralOperator (M6.kp10P hK (M6.m6TX D.base D.frame N) s t)
      (P_R (fun a b => pr_U (M6.m6TX D.base D.frame N) a b) s t) :=
    M6.kp10_represents hK hTXc hM hTXrep s t
  have hop : P_R (fun a b => pr_U (M6.m6TX D.base D.frame N) a b) s t
      = P_R (D.ops.Ud N) s t := by
    unfold P_R
    rw [hUdeq t ht s hs]
  -- Step 4: uniqueness of continuous bounded kernels.
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cc, hCc0, hCc⟩ := M6.m2_canonP_bound_all D.base D.frame
  have hcont_P : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous
  have hcont_C : Continuous (fun p : Phase × Phase =>
      M6.m6CanonP D.base D.frame N s t p.1 p.2) := by
    rw [show (fun p : Phase × Phase => M6.m6CanonP D.base D.frame N s t p.1 p.2) =
        (fun p : Phase × Phase => M6.kp10P hK (M6.m6TX D.base D.frame N) s t p.1 p.2) by
      funext p; exact hcanon p.1 p.2]
    exact (M6.kp11_kp10P_contDiff hK hTXc hM s t).continuous
  have hbound_diff : ∀ z z' : Phase,
      |D.ops.Pkernel N s t z z' - M6.m6CanonP D.base D.frame N s t z z'| ≤
        (Cp + Cc) / softCutoffScale σ N := by
    intro z z'
    have h1 : |D.ops.Pkernel N s t z z'| ≤ Cp / softCutoffScale σ N :=
      hCp N hN s hs t ht z z'
    have h2 : |M6.m6CanonP D.base D.frame N s t z z'| ≤ Cc / softCutoffScale σ N :=
      hCc N hN s hs t ht z z'
    calc |D.ops.Pkernel N s t z z' - M6.m6CanonP D.base D.frame N s t z z'|
        ≤ |D.ops.Pkernel N s t z z'| + |M6.m6CanonP D.base D.frame N s t z z'| :=
          abs_sub _ _
      _ ≤ Cp / softCutoffScale σ N + Cc / softCutoffScale σ N := add_le_add h1 h2
      _ = (Cp + Cc) / softCutoffScale σ N := by ring
  -- integrability of bounded kernel times an L² function
  have hIntKernel : ∀ (Kf : Phase → Phase → ℝ) (C : ℝ), 0 ≤ C →
      (∀ w w', |Kf w w'| ≤ C) →
      Continuous (fun p : Phase × Phase => Kf p.1 p.2) →
      ∀ φ : Lp ℝ 2 μ0, ∀ x : Phase,
        Integrable (fun y : Phase => Kf x y * (φ : Phase → ℝ) y) μ0 := by
    intro Kf C hC0 hCb hKcont φ x
    have hφL2 : MemLp (φ : Phase → ℝ) 2 μ0 := Lp.memLp φ
    have hφint : Integrable (fun y : Phase => |(φ : Phase → ℝ) y|) μ0 :=
      hφL2.integrable one_le_two |>.abs
    have hm : Continuous (fun y : Phase => Kf x y) := by
      have hinner : Continuous (fun y : Phase => (x, y)) := by fun_prop
      exact hKcont.comp hinner
    refine Integrable.mono' (hφint.const_mul C) (hm.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ)) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hCb x y) (abs_nonneg _)
  have hzero_rep : RepresentsIntegralOperator
      (fun z z' => D.ops.Pkernel N s t z z' - M6.m6CanonP D.base D.frame N s t z z')
      (0 : Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0) := by
    intro φ
    filter_upwards [hPrep φ, (hKprep φ),
      Lp.coeFn_zero ℝ 2 μ0] with x h1 h2 h0
    have hPcont : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous
    have hkp_cont : Continuous (fun p : Phase × Phase =>
        M6.kp10P hK (M6.m6TX D.base D.frame N) s t p.1 p.2) :=
      (M6.kp11_kp10P_contDiff hK hTXc hM s t).continuous
    have hbP : ∀ w w', |D.ops.Pkernel N s t w w'| ≤ Cp / softCutoffScale σ N :=
      fun w w' => hCp N hN s hs t ht w w'
    have hbC : ∀ w w', |M6.kp10P hK (M6.m6TX D.base D.frame N) s t w w'| ≤
        Cc / softCutoffScale σ N := by
      intro w w'
      rw [← hcanon w w']
      exact hCc N hN s hs t ht w w'
    have hintP := hIntKernel (D.ops.Pkernel N s t) (Cp / softCutoffScale σ N)
      (div_nonneg hCp0 hd.le) hbP hPcont φ x
    have hintC := hIntKernel (fun a b => M6.kp10P hK (M6.m6TX D.base D.frame N) s t a b)
      (Cc / softCutoffScale σ N) (div_nonneg hCc0 hd.le) hbC hkp_cont φ x
    change ((0 : Lp ℝ 2 μ0) : Phase → ℝ) x = _
    rw [h0]
    rw [show (fun y : Phase => (D.ops.Pkernel N s t x y -
        M6.m6CanonP D.base D.frame N s t x y) * (φ : Phase → ℝ) y) =
        fun y : Phase => D.ops.Pkernel N s t x y * (φ : Phase → ℝ) y -
          M6.kp10P hK (M6.m6TX D.base D.frame N) s t x y * (φ : Phase → ℝ) y by
      funext y; rw [hcanon x y]; ring]
    rw [integral_sub hintP hintC]
    have heq : (∫ y : Phase, D.ops.Pkernel N s t x y * (φ : Phase → ℝ) y ∂μ0) =
        (∫ y : Phase, M6.kp10P hK (M6.m6TX D.base D.frame N) s t x y *
          (φ : Phase → ℝ) y ∂μ0) := by
      rw [← h1, ← h2, hop]
    rw [heq]
    exact sub_self _ |>.symm
  have hcont_diff : Continuous (fun p : Phase × Phase =>
      D.ops.Pkernel N s t p.1 p.2 - M6.m6CanonP D.base D.frame N s t p.1 p.2) :=
    hcont_P.sub hcont_C
  have hzero := continuous_bounded_kernel_eq_zero_of_represents_zero
    (div_nonneg (add_nonneg hCp0 hCc0) hd.le) hcont_diff hbound_diff hzero_rep
  intro z z'
  have hz := hzero z z'
  linarith [sub_eq_zero.mp hz]

end RieszChaos.ProofsB
