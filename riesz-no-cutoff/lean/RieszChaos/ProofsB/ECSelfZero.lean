module

public import RieszChaos.ProofsB.ECPkernelDeriv
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs
open RieszChaos.ProofsB.M6

/-! ## Fundamental theorem of calculus for `Pkernel` in the initial time -/

lemma ecPkernel_sub_eq_integral
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t r : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hr : r ∈ softTimeInterval T0) (z z' : Phase) :
    D.ops.Pkernel N r t z z' - D.ops.Pkernel N s t z z' =
      ∫ u in s..r, ecPkernelDeriv D hN t u z z' := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hTmem : t ∈ softTimeInterval T0 := ht
  have hderiv_contOn : ContinuousOn (fun u : ℝ => ecPkernelDeriv D hN t u z z')
      (softTimeInterval T0) :=
    continuousOn_ecPkernelDeriv_fixed D hN ht z z'
  -- derivative of u ↦ Pkernel N u t z z' at interior points of (0,T0)
  have hderiv_at : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) T0 →
      HasDerivAt (fun u : ℝ => D.ops.Pkernel N u t z z') (ecPkernelDeriv D hN t u z z') u := by
    intro u hu
    have huI : u ∈ softTimeInterval T0 := ⟨hu.1.le, hu.2.le⟩
    have hmem_nhds : softTimeInterval T0 ∈ 𝓝 u :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    exact (ecPkernel_hasDerivWithinAt D hN huI ht z z').hasDerivAt hmem_nhds
  have hcontP : ContinuousOn (fun u : ℝ => D.ops.Pkernel N u t z z')
      (softTimeInterval T0) := by
    have h := D.ops.Pkernel_joint_continuous N
    have hmap : ContinuousOn (fun u : ℝ => (((u, t), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
        (softTimeInterval T0) := by
      refine ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousOn
    refine h.comp hmap ?_
    intro u hu
    exact ⟨⟨hu, ht⟩, mem_univ _⟩
  rcases le_total s r with hsr | hsr
  · have hsub : Set.Icc s r ⊆ softTimeInterval T0 := fun u hu => ⟨le_trans hs.1 hu.1, le_trans hu.2 hr.2⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := s) (b := r) hsr
      (hcontP.mono hsub)
      (fun u hu => hderiv_at u ⟨by linarith [hs.1, hu.1], by linarith [hu.2, hr.2]⟩)
      ((hderiv_contOn.mono hsub).intervalIntegrable_of_Icc hsr)
    rw [hFTC]
  · have hsub : Set.Icc r s ⊆ softTimeInterval T0 := fun u hu => ⟨le_trans hr.1 hu.1, le_trans hu.2 hs.2⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := r) (b := s) hsr
      (hcontP.mono hsub)
      (fun u hu => hderiv_at u ⟨by linarith [hr.1, hu.1], by linarith [hu.2, hs.2]⟩)
      ((hderiv_contOn.mono hsub).intervalIntegrable_of_Icc hsr)
    rw [intervalIntegral.integral_symm, hFTC]
    ring

/-! ## The diagonal value of the initial-time derivative -/

lemma ecPkernelDeriv_diag
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (z z' : Phase) :
    ecPkernelDeriv D hN s s z z' =
      -((fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z') z z' +
        (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z') z' z) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hPdiag : ∀ z z' : Phase, D.ops.Pkernel N s s z z' = 0 :=
    ec_Pkernel_diagonal_zero D hN hs
  unfold ecPkernelDeriv kp10PDerivS
  beta_reduce
  -- Kx at s uses the clamped projection, which equals s
  rw [kpProj_of_mem (a := 0) (b := T0) (by exact ⟨hs.1, hs.2⟩)]
  simp only [intervalIntegral.integral_same, sub_zero]
  -- `kpC` vanishes at equal times
  have hc : ∀ w z0 : Phase,
      M6.kpC (ecWK D hN) (ecTX D N) s s w z0 = 0 := fun w z0 =>
    M6.m2_kpC_self_zero (ecWK D hN) (ecTX_cont D hN) (ecTXM_bound D hN) s w z0
  have hzeroW : (fun w : Phase =>
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s w z *
          M6.kpC (ecWK D hN) (ecTX D N) s s w z' +
        M6.kpC (ecWK D hN) (ecTX D N) s s w z *
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s w z')) = fun _ => 0 := by
    funext w
    rw [hc w z', hc w z]
    ring
  rw [hzeroW]
  simp

/-! ## Derivative along the exact physical kernel at the diagonal -/

lemma hasDerivWithinAt_diag_physical
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (ξ ξ' : Phase) :
    HasDerivWithinAt (fun r : ℝ => exactCoulombPhysicalKernel D N s r ξ ξ')
      (ecPkernelDeriv D hN s s (D.Φ 0 s ξ) (D.Φ 0 s ξ')) (softTimeInterval T) s := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hTT0⟩
  let α : ℝ → Phase × Phase := fun r => (D.Φ 0 r ξ, D.Φ 0 r ξ')
  have hαcontOn : ContinuousOn α (softTimeInterval T0) := by
    have hframe := D.frame.contDiffOn_backward.continuousOn
    have h1 : ContinuousOn (fun r : ℝ => D.Φ 0 r ξ) (softTimeInterval T0) :=
      hframe.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨hr, mem_univ _⟩)
    have h2 : ContinuousOn (fun r : ℝ => D.Φ 0 r ξ') (softTimeInterval T0) :=
      hframe.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨hr, mem_univ _⟩)
    exact h1.prodMk h2
  -- the map (r, u) ↦ (s, u, α r) is continuous at (s,s) and lands in the domain
  let Gp : ℝ × ℝ → (ℝ × ℝ) × (Phase × Phase) := fun p => ((s, p.2), α p.1)
  have hGp : ContinuousWithinAt Gp (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => p.2)
        (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) :=
      continuous_snd.continuousWithinAt
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => α p.1)
        (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
      have hmapα : MapsTo (fun p : ℝ × ℝ => p.1)
          (softTimeInterval T0 ×ˢ softTimeInterval T0) (softTimeInterval T0) :=
        fun p hp => hp.1
      exact (hαcontOn.comp continuous_fst.continuousOn hmapα).continuousWithinAt
        ⟨hsT0, hsT0⟩
    have ha : ContinuousWithinAt (fun p : ℝ × ℝ => (s, p.2))
        (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) :=
      continuousWithinAt_const.prodMk h1
    exact ha.prodMk h2
  have hLcont : ContinuousWithinAt
      (fun p : ℝ × ℝ => ecPkernelDeriv D hN s p.2 (α p.1).1 (α p.1).2)
      (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
    have hjoint := continuousOn_ecPkernelDeriv D hN
    have hmem : ((s, s), α s) ∈ ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := ⟨⟨hsT0, hsT0⟩, mem_univ _⟩
    have hc := hjoint.continuousWithinAt hmem
    have hcomp := ContinuousWithinAt.comp (f := Gp) (x := (s, s)) hc hGp
      (fun p hp => ⟨⟨hsT0, hp.2⟩, mem_univ _⟩)
    have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
        ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
        fun p : ℝ × ℝ => ((s, p.2), α p.1)) =
        fun p : ℝ × ℝ => ecPkernelDeriv D hN s p.2 (α p.1).1 (α p.1).2 := by
      rfl
    rw [hfun] at hcomp
    exact hcomp
  -- integral identity for G
  have hGint : ∀ r ∈ softTimeInterval T0,
      exactCoulombPhysicalKernel D N s r ξ ξ' =
        ∫ u in s..r, ecPkernelDeriv D hN s u (α r).1 (α r).2 := by
    intro r hr
    have hdiag : D.ops.Pkernel N s s (D.Φ 0 r ξ) (D.Φ 0 r ξ') = 0 :=
      ec_Pkernel_diagonal_zero D hN hsT0 _ _
    have hsub := ecPkernel_sub_eq_integral D hN hsT0 hsT0 hr (D.Φ 0 r ξ) (D.Φ 0 r ξ')
    unfold exactCoulombPhysicalKernel
    rw [← hsub, hdiag, sub_zero]
  have hGs : exactCoulombPhysicalKernel D N s s ξ ξ' = 0 := by
    unfold exactCoulombPhysicalKernel
    exact ec_Pkernel_diagonal_zero D hN hsT0 _ _
  -- prove the derivative via a little-o estimate
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  let Ldiag := ecPkernelDeriv D hN s s (D.Φ 0 s ξ) (D.Φ 0 s ξ')
  obtain ⟨δL, hδL, hLbound⟩ := Metric.continuousWithinAt_iff.1 hLcont c hc
  -- it suffices to consider r in ball s δL ∩ softTimeInterval T
  have hmem_nhds : ∃ ε > 0, Metric.ball s ε ∩ softTimeInterval T ⊆
      {r : ℝ | ‖exactCoulombPhysicalKernel D N s r ξ ξ' -
          exactCoulombPhysicalKernel D N s s ξ ξ' - (r - s) • Ldiag‖ ≤
        c * ‖r - s‖} := by
    refine ⟨δL, hδL, ?_⟩
    rintro r ⟨hrball, hrT⟩
    rw [Metric.mem_ball] at hrball
    rw [Real.dist_eq] at hrball
    have hrT0 : r ∈ softTimeInterval T0 := ⟨hrT.1, hrT.2.trans hTT0⟩
    change ‖exactCoulombPhysicalKernel D N s r ξ ξ' -
      exactCoulombPhysicalKernel D N s s ξ ξ' - (r - s) • Ldiag‖ ≤ c * ‖r - s‖
    rw [hGint r hrT0, hGs, sub_zero]
    -- rewrite the integral of Ldiag
    have hconst_int : (r - s) • Ldiag = ∫ u in s..r, Ldiag := by
      rw [intervalIntegral.integral_const]
    rw [hconst_int]
    -- integrability of the two integrands on [s,r]
    have hsub_int : ∀ u ∈ Set.uIoc s r, u ∈ softTimeInterval T0 ∧ |u - s| < δL := by
      intro u hu
      have huIcc : u ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hu
      rcases le_total s r with hsr | hsr
      · rw [Set.uIcc_of_le hsr] at huIcc
        refine ⟨⟨le_trans hsT0.1 huIcc.1, le_trans huIcc.2 hrT0.2⟩, ?_⟩
        have : |u - s| ≤ |r - s| := by
          rw [abs_of_nonneg (by linarith [huIcc.1]), abs_of_nonneg (by linarith)]
          linarith [huIcc.2]
        linarith
      · rw [Set.uIcc_of_ge hsr] at huIcc
        refine ⟨⟨le_trans hrT0.1 huIcc.1, le_trans huIcc.2 hsT0.2⟩, ?_⟩
        have : |u - s| ≤ |r - s| := by
          rw [abs_of_nonpos (by linarith [huIcc.2]), abs_of_nonpos (by linarith)]
          linarith [huIcc.1]
        linarith
    have hLint : IntervalIntegrable (fun u : ℝ => ecPkernelDeriv D hN s u (α r).1 (α r).2)
        volume s r := by
      have hcont : ContinuousOn (fun u : ℝ => ecPkernelDeriv D hN s u (α r).1 (α r).2)
          (Set.uIcc s r) := by
        have hjoint := continuousOn_ecPkernelDeriv D hN
        have hmap : ContinuousOn (fun u : ℝ => (((s, u), α r) : (ℝ × ℝ) × (Phase × Phase)))
            (Set.uIcc s r) := by
          refine ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
        have hcomp := hjoint.comp hmap ?_
        · have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
              ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
              fun u : ℝ => (((s, u), α r) : (ℝ × ℝ) × (Phase × Phase))) =
              fun u : ℝ => ecPkernelDeriv D hN s u (α r).1 (α r).2 := by
            rfl
          rw [hfun] at hcomp
          exact hcomp
        · intro u hu
          rcases le_total s r with hsr | hsr
          · rw [Set.uIcc_of_le hsr] at hu
            exact ⟨⟨hsT0, ⟨le_trans hsT0.1 hu.1, le_trans hu.2 hrT0.2⟩⟩, mem_univ _⟩
          · rw [Set.uIcc_of_ge hsr] at hu
            exact ⟨⟨hsT0, ⟨le_trans hrT0.1 hu.1, le_trans hu.2 hsT0.2⟩⟩, mem_univ _⟩
      exact hcont.intervalIntegrable
    have hcint : IntervalIntegrable (fun _ : ℝ => Ldiag) volume s r := intervalIntegrable_const
    -- bound on the integrand
    have hbound_u : ∀ u ∈ Set.uIoc s r,
        ‖ecPkernelDeriv D hN s u (α r).1 (α r).2 - Ldiag‖ ≤ c := by
      intro u hu
      have hmemu := hsub_int u hu
      have hpS : (r, u) ∈ softTimeInterval T0 ×ˢ softTimeInterval T0 := ⟨hrT0, hmemu.1⟩
      have hdist : dist (r, u) (s, s) < δL := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        rw [max_lt_iff]
        exact ⟨by linarith [abs_lt.1 hrball], by linarith [abs_lt.1 hmemu.2]⟩
      have hclose := hLbound hpS hdist
      rw [Real.dist_eq] at hclose
      exact le_of_lt hclose
    have hbound_int : ‖∫ u in s..r, (ecPkernelDeriv D hN s u (α r).1 (α r).2 - Ldiag)‖ ≤
        c * ‖r - s‖ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
      calc ‖∫ u in s..r, (ecPkernelDeriv D hN s u (α r).1 (α r).2 - Ldiag)‖
          ≤ c * |r - s| := h1
        _ = c * ‖r - s‖ := by rw [Real.norm_eq_abs]
    have heq_int : (∫ u in s..r, ecPkernelDeriv D hN s u (α r).1 (α r).2) - (∫ u in s..r, Ldiag) =
        ∫ u in s..r, (ecPkernelDeriv D hN s u (α r).1 (α r).2 - Ldiag) := by
      rw [intervalIntegral.integral_sub hLint hcint]
    rw [heq_int]
    exact hbound_int
  exact Filter.mem_of_superset (Metric.mem_nhdsWithin_iff.2 hmem_nhds) (fun r hr => hr)



open RieszChaos RieszChaos.Proofs

/-- **Self-zero of the truncated exact-Coulomb backward error**: at equal
initial and terminal times the truncated error vanishes pointwise.  This
discharges the first of the four inputs of the truncated `L²` reduction. -/
theorem exactCoulombTruncatedSelfZero_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombTruncatedSelfZero D T := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT Z
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hT⟩
  have h0T0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hPdiag : ∀ z z' : Phase, D.ops.Pkernel N s s z z' = 0 :=
    ec_Pkernel_diagonal_zero D hN hsT0
  -- the physical kernel at the diagonal is identically zero
  have hPt2 : (fun p : Phase × Phase => exactCoulombPhysicalKernel D N s s p.1 p.2) =
      fun _ => (0 : ℝ) := by
    funext p
    unfold exactCoulombPhysicalKernel
    exact hPdiag _ _
  -- pullback through the frame recovers the physical linearised kernel
  have hid0 : ∀ z : Phase, D.Φ s 0 (D.Φ 0 s z) = z := by
    intro z
    rw [D.frame.composition s hsT0 0 h0T0 s hsT0 z, D.frame.identity s hsT0 z]
  have hconv : ∀ z z' : Phase,
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s (D.Φ 0 s z) (D.Φ 0 s z') =
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z' := by
    intro z z'
    unfold regularisedPulledBackKernel
    rw [hid0 z, hid0 z']
  -- pairing term vanishes
  have hpair0 : kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s s)
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) = 0 := by
    unfold kernelPairing
    have hinner : (fun z : Phase => ∫ z' : Phase,
        D.ops.Pkernel N s s z z' *
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'
        ∂(vlasovMeasure f 0)) = fun _ => 0 := by
      funext z
      have hz : (fun z' : Phase => D.ops.Pkernel N s s z z' *
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z') =
          fun _ => 0 := by
        funext z'
        rw [hPdiag z z']
        ring
      rw [hz]
      simp
    rw [hinner]
    simp
  -- quadratic term vanishes
  have hquad0 : pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s s) Z = 0 := by
    have hQ : ∀ z z' : Phase, exactCoulombBackwardTruncatedQuadraticKernel D N s s z z' = 0 := by
      intro z z'
      unfold exactCoulombBackwardTruncatedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
        kernelComposition
      have h1 : (fun w : Phase =>
          D.ops.Pkernel N s s (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z') = fun _ => 0 := by
        funext w
        rw [hPdiag]
        ring
      have h2 : (fun w : Phase =>
          transposedKernel (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z w *
            (fun w w' => D.ops.Pkernel N s s (D.Φ 0 s w) (D.Φ 0 s w')) w z') = fun _ => 0 := by
        funext w
        unfold transposedKernel
        dsimp only
        rw [hPdiag]
        ring
      rw [h1, h2]
      simp
    unfold pairKernelAverage
    simp [hQ]
  -- derivative of the physical kernel at the diagonal
  have hderiv_val : ∀ z z' : Phase,
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N s r z z') (softTimeInterval T) s =
        -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z' +
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z' z) := by
    intro z z'
    have h1 := (hasDerivWithinAt_diag_physical D hN hTpos hT hsT z z').derivWithin
      ((uniqueDiffOn_Icc hTpos) s hsT)
    rw [h1, ecPkernelDeriv_diag D hN hsT0]
    simp only []
    rw [hconv z z', hconv z' z]
  -- positional derivatives of the zero physical kernel vanish
  have hpos1 : ∀ (z z' : Phase) (w : Pos),
      pairKernelPositionDerivFirst (fun z z' => exactCoulombPhysicalKernel D N s s z z')
        z z' w = 0 := by
    intro z z' w
    unfold pairKernelPositionDerivFirst
    rw [hPt2]
    simp
  have hpos2 : ∀ (z z' : Phase) (w : Pos),
      pairKernelPositionDerivSecond (fun z z' => exactCoulombPhysicalKernel D N s s z z')
        z z' w = 0 := by
    intro z z' w
    unfold pairKernelPositionDerivSecond
    rw [hPt2]
    simp
  have hvel1 : ∀ (z z' : Phase) (w : Pos),
      pairKernelVelocityDerivFirst (fun z z' => exactCoulombPhysicalKernel D N s s z z')
        z z' w = 0 := by
    intro z z' w
    unfold pairKernelVelocityDerivFirst
    rw [hPt2]
    simp
  have hvel2 : ∀ (z z' : Phase) (w : Pos),
      pairKernelVelocityDerivSecond (fun z z' => exactCoulombPhysicalKernel D N s s z z')
        z z' w = 0 := by
    intro z z' w
    unfold pairKernelVelocityDerivSecond
    rw [hPt2]
    simp
  -- the truncated force term vanishes
  have hforce0 : exactCoulombTruncatedForceTerm D N s s Z = 0 := by
    unfold exactCoulombTruncatedForceTerm
    have hzero : ∀ (i j : Fin N),
        (if i < j then
          pairKernelVelocityDerivFirst (fun z z' => exactCoulombPhysicalKernel D N s s z z')
              (Z i) (Z j) (regularisedAcceleration χ (exactTruncationScale N) Z i) +
            pairKernelVelocityDerivSecond (fun z z' => exactCoulombPhysicalKernel D N s s z z')
              (Z i) (Z j) (regularisedAcceleration χ (exactTruncationScale N) Z j)
          else 0) = 0 := by
      intro i j
      rw [hvel1, hvel2]
      split_ifs <;> ring
    simp only [hzero]
    simp
  -- the free transport term cancels the symmetrised regularised pair average
  have hcancel : exactCoulombFreeTransportTerm D T N s s Z +
      pairKernelAverage (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) Z = 0 := by
    have hA : ∀ i j : Fin N,
        derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N s r (Z i) (Z j))
            (softTimeInterval T) s +
          pairKernelPositionDerivFirst (fun z z' => exactCoulombPhysicalKernel D N s s z z')
            (Z i) (Z j) (configVelocity Z i) +
          pairKernelPositionDerivSecond (fun z z' => exactCoulombPhysicalKernel D N s s z z')
            (Z i) (Z j) (configVelocity Z j)
        = -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)) := by
      intro i j
      rw [hderiv_val (Z i) (Z j), hpos1, hpos2]
      ring
    unfold exactCoulombFreeTransportTerm pairKernelAverage bKernel symmetrisedKernel transposedKernel
    simp only [hA]
    -- both sums now have the same summands with opposite signs
    have hsum : ∀ i j : Fin N,
        (if i < j then
          -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i))
          else 0) +
        (if i < j then
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)
          else 0) = 0 := by
      intro i j
      split_ifs <;> ring
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then
            -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
              regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i))
            else 0) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
              regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)
            else 0)
        = (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
            (if i < j then
              -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i))
              else 0) +
          ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then
              regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)
              else 0)) := by ring
      _ = (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
            ((if i < j then
              -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i))
              else 0) +
            (if i < j then
              regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)
              else 0))) := by
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
      _ = 0 := by
            have : ∀ i : Fin N, (∑ j : Fin N,
                ((if i < j then
                  -(regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i))
                  else 0) +
                (if i < j then
                  regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z i) (Z j) +
                    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s (Z j) (Z i)
                  else 0))) = 0 := by
              intro i
              exact Finset.sum_eq_zero fun j _ => hsum i j
            rw [Finset.sum_eq_zero fun i _ => this i]
            simp
  -- assemble
  unfold exactCoulombBackwardErrorTruncated
  rw [show exactCoulombTruncatedTransportOperator D T N s s Z =
      exactCoulombFreeTransportTerm D T N s s Z + exactCoulombTruncatedForceTerm D N s s Z from rfl,
    hforce0, add_zero, hcancel, hpair0, hquad0]
  ring

end RieszChaos.ProofsB
