module
public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.Proofs.TbModel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
namespace RieszChaos.ProofsB
open RieszChaos


/-- Soft-profile version of `f_{t}(z) * ⟪ψ_t(z), w⟫ = fderiv (f_t) z (0,w)`. -/
theorem soft_score_inner {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hpos : 0 < f t z := SoftProfileCoulomb.positive_at hf ht z
  have hne : f t z ≠ 0 := hpos.ne'
  have hC : ContDiff ℝ (⊤ : ℕ∞) (f t) := hf.regularity.slice_contDiff t ht
  have hd : Differentiable ℝ (f t) := hC.differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp


/-- Derivative of `log f_t` along a solution of the exact Newton particle flow
at an interior time. -/
theorem hasDerivAt_log_density_along_particle
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) (i : Fin N) :
    HasDerivAt (fun r : ℝ => Real.log (f r ((D.S N r Z0) i)))
      (inner ℝ (velocityScore f t ((D.S N t Z0) i))
        (rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) t := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have ht_mem : t ∈ softTimeInterval T0 := ⟨ht0.le, htT.le⟩
  have hZt : IsCollisionFree (D.S N t Z0) :=
    (D.flow N).preserves_collisionFree t Z0 hZ
  -- derivative of the particle trajectory `s ↦ (S_s Z0) i`
  have hcoord : HasDerivAt (fun s : ℝ => (D.S N s Z0) i)
      ((rieszParticleField 2 (D.S N t Z0)) i) t := by
    exact hasDerivAt_pi.mp ((D.flow N).deriv t Z0 hZ) i
  -- joint differentiability of `f` at `(t, z)`
  set g : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hgdef
  have hset_mem : (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) ∈
      𝓝 (t, (D.S N t Z0) i) :=
    prod_mem_nhds (Icc_mem_nhds ht0 htT) Filter.univ_mem
  have hcontDiffAt : ContDiffAt ℝ 1 g (t, (D.S N t Z0) i) :=
    hf.classical.contDiffOn.contDiffAt hset_mem
  have hdiffAt : DifferentiableAt ℝ g (t, (D.S N t Z0) i) :=
    hcontDiffAt.differentiableAt (by norm_num)
  have hfd : HasFDerivAt g (fderiv ℝ g (t, (D.S N t Z0) i))
      (t, (D.S N t Z0) i) := hdiffAt.hasFDerivAt
  -- composition with `r ↦ (r, S_r Z0 i)`
  have hcurve : HasDerivAt (fun r : ℝ => (r, (D.S N r Z0) i))
      ((1 : ℝ), (rieszParticleField 2 (D.S N t Z0)) i) t :=
    (hasDerivAt_id t).prodMk hcoord
  have hcomp : HasDerivAt (fun r : ℝ => g (r, (D.S N r Z0) i))
      (fderiv ℝ g (t, (D.S N t Z0) i) ((1 : ℝ), (rieszParticleField 2 (D.S N t Z0)) i)) t := by
    have h' := hfd.comp_hasDerivAt t hcurve
    convert h' using 1
    rfl
  -- evaluate the derivative using the Vlasov equation
  have hEq : fderiv ℝ g (t, (D.S N t Z0) i)
      ((1 : ℝ), (velocity ((D.S N t Z0) i),
        kernelRieszField (rieszKernel 2) f t (position ((D.S N t Z0) i)))) = 0 := by
    have h := hf.classical.equation t ht_mem ((D.S N t Z0) i)
    rw [fderivWithin_of_mem_nhds hset_mem] at h
    exact h
  have htan : ((1 : ℝ), (rieszParticleField 2 (D.S N t Z0)) i) =
      ((1 : ℝ), (velocity ((D.S N t Z0) i),
        kernelRieszField (rieszKernel 2) f t (position ((D.S N t Z0) i)))) +
      ((0 : ℝ), ((0 : Pos),
        rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) := by
    ext <;> simp [rieszParticleField, kernelRieszField, rieszField, configVelocity, velocity, position, sub_eq_add_neg]
  rw [htan, map_add, hEq, zero_add] at hcomp
  -- identify the velocity derivative with the score pairing
  have hslice : fderiv ℝ g (t, (D.S N t Z0) i)
      ((0 : ℝ), ((0 : Pos),
        rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) =
      f t ((D.S N t Z0) i) *
        inner ℝ (velocityScore f t ((D.S N t Z0) i))
          (rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i))) := by
    have hφ : HasFDerivAt (fun u : Phase => (t, u))
        (ContinuousLinearMap.inr ℝ ℝ Phase) ((D.S N t Z0) i) :=
      hasFDerivAt_prodMk_right t ((D.S N t Z0) i)
    have hslice_fd : HasFDerivAt (fun u : Phase => f t u)
        ((fderiv ℝ g (t, (D.S N t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase))
        ((D.S N t Z0) i) := hfd.comp ((D.S N t Z0) i) hφ
    have hslice_eq : fderiv ℝ (f t) ((D.S N t Z0) i) =
        (fderiv ℝ g (t, (D.S N t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
      hslice_fd.fderiv
    have hinner := soft_score_inner hf ht_mem ((D.S N t Z0) i)
      (rieszAcceleration 2 (D.S N t Z0) i -
        rieszField 2 f t (position ((D.S N t Z0) i)))
    have hval := congrArg (fun L : Phase →L[ℝ] ℝ => L ((0 : Pos),
        rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) hslice_eq
    have hrev : (fderiv ℝ g (t, (D.S N t Z0) i))
        ((0 : ℝ), ((0 : Pos),
          rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i)))) =
        fderiv ℝ (f t) ((D.S N t Z0) i) ((0 : Pos),
          rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i))) := by
      rw [hslice_eq]; rfl
    rw [hrev, hinner]
  rw [hslice] at hcomp
  have hpos : 0 < f t ((D.S N t Z0) i) :=
    SoftProfileCoulomb.positive_at hf ht_mem ((D.S N t Z0) i)
  have hlog := hcomp.log hpos.ne'
  have hfuneq : (fun r : ℝ => Real.log (f r ((D.S N r Z0) i))) =
      (fun y : ℝ => Real.log (g (y, (D.S N y Z0) i))) := rfl
  rw [hfuneq]
  refine hlog.congr_deriv ?_
  simp only [g]
  field_simp [hpos.ne']

/-- Symmetrieren eines Doppelsums: `∑_{i<j}(F i j + F j i) = ∑_{i≠j} F i j`. -/
lemma sum_lt_pair_eq_ne {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then F i j + F j i else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F i j else 0 := by
  have hL : ∀ i j : Fin N, (if i < j then F i j + F j i else 0) =
      (if i < j then F i j else 0) + (if i < j then F j i else 0) := by
    intro i j; split_ifs <;> simp
  have hR : ∀ i j : Fin N, (if i ≠ j then F i j else 0) =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  simp only [hL, hR, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- Pair decomposition of the empirical velocity-score acceleration term. -/
theorem score_acceleration_pair_decomposition
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (Z : Config N) :
    - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))) =
      - pairKernelAverage (bKernel (linearisedKernel 2 f) s) Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i))) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  -- rewrite the pair average with `bKernel`
  have hpair_eq : pairKernelAverage (bKernel (linearisedKernel 2 f) s) Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0 := by
    unfold pairKernelAverage
    congr 1
    have hstep : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then bKernel (linearisedKernel 2 f) s (Z i) (Z j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then
          (linearisedKernel 2 f s (Z i) (Z j) +
            linearisedKernel 2 f s (Z j) (Z i)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [h, bKernel, symmetrisedKernel, transposedKernel]
    rw [hstep]
    exact sum_lt_pair_eq_ne (fun i j : Fin N => linearisedKernel 2 f s (Z i) (Z j))
  -- the ordered sum in terms of the acceleration and the field term
  set A : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (rieszAcceleration 2 Z i) with hAdef
  set E : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i))) with hEdef
  have hord : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0) =
      (N : ℝ) * A - ((N : ℝ) - 1) * E := by
    have hterm : ∀ i : Fin N,
        (∑ j : Fin N, if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0) =
          (N : ℝ) * inner ℝ (velocityScore f s (Z i)) (rieszAcceleration 2 Z i) -
            ((N : ℝ) - 1) *
              inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i))) := by
      intro i
      have hsplit : ∀ j : Fin N,
          (if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0) =
            (if i ≠ j then
              inner ℝ (velocityScore f s (Z i))
                (rieszKernel 2 (position (Z i) - position (Z j))) else 0) -
            (if i ≠ j then
              inner ℝ (velocityScore f s (Z i))
                (rieszField 2 f s (position (Z i))) else 0) := by
        intro j
        by_cases h : i ≠ j
        · simp [h, linearisedKernel, linearisedForceKernel, inner_sub_right]
        · simp [h]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_sub_distrib]
      have hKsum : (∑ j : Fin N, if i ≠ j then
            inner ℝ (velocityScore f s (Z i))
              (rieszKernel 2 (position (Z i) - position (Z j))) else 0) =
          inner ℝ (velocityScore f s (Z i))
            (∑ j ∈ Finset.univ.erase i,
              rieszKernel 2 (position (Z i) - position (Z j))) := by
        rw [inner_sum, ← Finset.sum_filter]
        congr 1
        ext j
        simp [Finset.mem_erase, ne_comm]
      have hEsum : (∑ j : Fin N, if i ≠ j then
            inner ℝ (velocityScore f s (Z i))
              (rieszField 2 f s (position (Z i))) else 0) =
          ((N : ℝ) - 1) *
            inner ℝ (velocityScore f s (Z i))
              (rieszField 2 f s (position (Z i))) := by
        have hcard : (Finset.univ.filter (fun j : Fin N => i ≠ j)).card = N - 1 := by
          have hset : Finset.univ.filter (fun j : Fin N => i ≠ j) = Finset.univ.erase i := by
            ext j; simp [Finset.mem_erase, ne_comm]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N)]
          simp
        rw [hcast]
      have hacc : (∑ j ∈ Finset.univ.erase i,
            rieszKernel 2 (position (Z i) - position (Z j))) =
          (N : ℝ) • rieszAcceleration 2 Z i := by
        unfold rieszAcceleration
        simp only [configPosition]
        rw [smul_smul, mul_inv_cancel₀ hNne, one_smul]
      rw [hKsum, hEsum, hacc, inner_smul_right]
    calc (∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0)
        = ∑ i : Fin N, ((N : ℝ) *
              inner ℝ (velocityScore f s (Z i)) (rieszAcceleration 2 Z i) -
            ((N : ℝ) - 1) *
              inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i)))) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (N : ℝ) * A - ((N : ℝ) - 1) * E := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- rewrite the left side
  have hneg : - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))) = -A + E := by
    rw [hAdef, hEdef]
    calc - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
          (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))))
        = ∑ i : Fin N, -inner ℝ (velocityScore f s (Z i))
            (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
          rw [Finset.sum_neg_distrib]
      _ = ∑ i : Fin N, (-inner ℝ (velocityScore f s (Z i)) (rieszAcceleration 2 Z i) +
            inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i)))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_sub_right]
          ring
      _ = - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i)) (rieszAcceleration 2 Z i)) +
            ∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
              (rieszField 2 f s (position (Z i))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hneg, hpair_eq, hord, hEdef]
  field_simp [hNne]
  ring

/-- Joint continuity of `log f` on the soft time strip. -/
lemma soft_log_joint_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ContinuousOn (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
  have hcont : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    hf.regularity.joint_contDiff
  have hpos : ∀ p ∈ softTimeInterval T0 ×ˢ (Set.univ : Set Phase),
      0 < f p.1 p.2 := fun p hp =>
    SoftProfileCoulomb.positive_at hf hp.1 p.2
  have hlog := hcont.log (fun p hp => (hpos p hp).ne')
  exact hlog.continuousOn

/-- Continuity of `s ↦ log f_s(γ_s)` along a continuous phase path. -/
lemma continuousOn_log_density_along_path {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {γ : ℝ → Phase}
    (hγ : ContinuousOn γ (softTimeInterval T0)) :
    ContinuousOn (fun s : ℝ => Real.log (f s (γ s))) (softTimeInterval T0) := by
  have hmap : ContinuousOn (fun s : ℝ => (s, γ s)) (softTimeInterval T0) :=
    continuousOn_id.prodMk hγ
  exact (soft_log_joint_continuousOn hf).comp hmap
    (fun s hs => ⟨hs, Set.mem_univ _⟩)

/-- Continuity of the exact path log-likelihood along the exact particle flow. -/
lemma continuousOn_exactCoulombLambda {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {Z0 : Config N}
    (hZ : IsCollisionFree Z0) :
    ContinuousOn (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
      (softTimeInterval T0) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hpart : ∀ i : Fin N,
      ContinuousOn (fun r : ℝ => Real.log (f r ((D.S N r Z0) i)))
        (softTimeInterval T0) := by
    intro i
    apply continuousOn_log_density_along_path hf
    intro r _
    exact (hasDerivAt_pi.mp ((D.flow N).deriv r Z0 hZ) i).continuousAt.continuousWithinAt
  unfold exactCoulombLambda pathLogRatio
  exact continuousOn_finsetSum (Finset.univ) (t := softTimeInterval T0)
    (f := fun i r => Real.log (f 0 (Z0 i)) - Real.log (f r ((D.S N r Z0) i)))
    (fun i _ => continuousOn_const.sub (hpart i))

/-- Derivative of the exact path log-likelihood along the exact particle flow. -/
theorem hasDerivAt_exactCoulombLambda {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    HasDerivAt (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
      (- pairKernelAverage (bKernel (linearisedKernel 2 f) t) (D.S N t Z0) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore f t ((D.S N t Z0) i))
            (rieszField 2 f t (position ((D.S N t Z0) i)))) t := by
  have hpart : ∀ i : Fin N,
      HasDerivAt (fun r : ℝ => Real.log (f r ((D.S N r Z0) i)))
        (inner ℝ (velocityScore f t ((D.S N t Z0) i))
          (rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i)))) t :=
    fun i => hasDerivAt_log_density_along_particle D N ht0 htT hZ i
  have hsum : HasDerivAt
      (fun r : ℝ => ∑ i : Fin N, Real.log (f r ((D.S N r Z0) i)))
      (∑ i : Fin N, inner ℝ (velocityScore f t ((D.S N t Z0) i))
        (rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) t := by
    refine HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i r => Real.log (f r ((D.S N r Z0) i))) (fun i _ => hpart i)
  have hconst : HasDerivAt
      (fun r : ℝ => ∑ i : Fin N, Real.log (f 0 (Z0 i))) 0 t :=
    hasDerivAt_const t _
  have hLam : HasDerivAt
      (fun r : ℝ => ∑ i : Fin N,
        (Real.log (f 0 (Z0 i)) - Real.log (f r ((D.S N r Z0) i))))
      (0 - ∑ i : Fin N, inner ℝ (velocityScore f t ((D.S N t Z0) i))
        (rieszAcceleration 2 (D.S N t Z0) i -
          rieszField 2 f t (position ((D.S N t Z0) i)))) t := by
    have h := hconst.sub hsum
    have hder : (0 : ℝ) - ∑ i : Fin N,
        inner ℝ (velocityScore f t ((D.S N t Z0) i))
          (rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i))) =
        0 - ∑ i : Fin N,
        inner ℝ (velocityScore f t ((D.S N t Z0) i))
          (rieszAcceleration 2 (D.S N t Z0) i -
            rieszField 2 f t (position ((D.S N t Z0) i))) := rfl
    refine HasDerivAt.congr_deriv ?_ hder
    -- rewrite the function in the form of `h`
    have hfun : (fun r : ℝ => ∑ i : Fin N,
        (Real.log (f 0 (Z0 i)) - Real.log (f r ((D.S N r Z0) i)))) =
        (fun r : ℝ => (∑ i : Fin N, Real.log (f 0 (Z0 i))) -
          ∑ i : Fin N, Real.log (f r ((D.S N r Z0) i))) := by
      funext r
      rw [Finset.sum_sub_distrib]
    rw [hfun]
    exact h
  have halg := score_acceleration_pair_decomposition D hN
    (s := t) ⟨ht0.le, htT.le⟩ (D.S N t Z0)
  unfold exactCoulombLambda pathLogRatio
  convert hLam using 1
  rw [← halg]
  ring

/-- Continuity of the linearised kernel along the exact particle trajectory. -/
lemma continuousOn_linearisedKernel_along
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {T : ℝ} (hT : T ≤ T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) (i j : Fin N) :
    ContinuousOn (fun s : ℝ =>
      linearisedKernel 2 f s ((D.S N s Z0) i) ((D.S N s Z0) j))
      (Set.Icc 0 T) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hsub : Set.Icc 0 T ⊆ softTimeInterval T0 :=
    fun s hs => ⟨hs.1, hs.2.trans hT⟩
  -- trajectory continuity
  have hpath : ∀ k : Fin N, ContinuousOn (fun s : ℝ => (D.S N s Z0) k) (Set.Icc 0 T) := by
    intro k s hs
    exact (hasDerivAt_pi.mp ((D.flow N).deriv s Z0 hZ) k).continuousAt.continuousWithinAt
  -- joint score and field continuity
  have hψjoint : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    soft_velocityScore_continuousOn hf hT0
  have hEjoint : ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) :=
    soft_rieszField_continuousOn hf
  have hmap_i : ContinuousOn (fun s : ℝ => (s, (D.S N s Z0) i)) (Set.Icc 0 T) :=
    continuousOn_id.prodMk (hpath i)
  have hmap_j : ContinuousOn (fun s : ℝ => (s, (D.S N s Z0) j)) (Set.Icc 0 T) :=
    continuousOn_id.prodMk (hpath j)
  have hψ : ContinuousOn (fun s : ℝ => velocityScore f s ((D.S N s Z0) i))
      (Set.Icc 0 T) :=
    hψjoint.comp hmap_i (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
  have hE : ContinuousOn (fun s : ℝ => rieszField 2 f s (position ((D.S N s Z0) i)))
      (Set.Icc 0 T) := by
    have hmapE : ContinuousOn (fun s : ℝ => (s, position ((D.S N s Z0) i)))
        (Set.Icc 0 T) :=
      continuousOn_id.prodMk ((continuous_fst.comp_continuousOn (hpath i)))
    exact hEjoint.comp hmapE (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
  -- the kernel term
  have hK : ContinuousOn (fun s : ℝ =>
      rieszKernel 2 (position ((D.S N s Z0) i) - position ((D.S N s Z0) j)))
      (Set.Icc 0 T) := by
    by_cases hij : i = j
    · subst hij
      have hconst : (fun s : ℝ =>
          rieszKernel 2 (position ((D.S N s Z0) i) - position ((D.S N s Z0) i))) =
          (fun _ => (0 : Pos)) := by
        funext s
        rw [sub_self, rieszKernel_zero]
      rw [hconst]
      exact continuousOn_const
    · intro s hs
      have hZs : IsCollisionFree (D.S N s Z0) :=
        (D.flow N).preserves_collisionFree s Z0 hZ
      have hne : position ((D.S N s Z0) i) - position ((D.S N s Z0) j) ≠ 0 := by
        intro hzero
        exact hZs i j hij (sub_eq_zero.mp hzero)
      have hconti : ContinuousAt (fun r : ℝ => (D.S N r Z0) i) s :=
        (hasDerivAt_pi.mp ((D.flow N).deriv s Z0 hZ) i).continuousAt
      have hcontj : ContinuousAt (fun r : ℝ => (D.S N r Z0) j) s :=
        (hasDerivAt_pi.mp ((D.flow N).deriv s Z0 hZ) j).continuousAt
      have hposi : ContinuousAt (fun r : ℝ => position ((D.S N r Z0) i)) s :=
        ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt hconti
      have hposj : ContinuousAt (fun r : ℝ => position ((D.S N r Z0) j)) s :=
        ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt hcontj
      have hdiff : ContinuousAt (fun r : ℝ =>
          position ((D.S N r Z0) i) - position ((D.S N r Z0) j)) s :=
        hposi.sub hposj
      have hcompK : ContinuousAt (fun r : ℝ =>
          rieszKernel 2 (position ((D.S N r Z0) i) - position ((D.S N r Z0) j))) s := by
        refine ContinuousAt.comp (f := fun r : ℝ =>
          position ((D.S N r Z0) i) - position ((D.S N r Z0) j))
          (g := rieszKernel 2) (x := s) ?_ hdiff
        exact tb_K_continuousAt (y := position ((D.S N s Z0) i) -
          position ((D.S N s Z0) j)) hne
      exact hcompK.continuousWithinAt
  -- combine
  unfold linearisedKernel
  exact hψ.inner (hK.sub hE)

/-- Continuity of the empirical symmetrised linearised kernel along the exact flow. -/
lemma continuousOn_pairKernelAverage_bKernel_along
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {T : ℝ} (hT : T ≤ T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ =>
      pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0))
      (Set.Icc 0 T) := by
  unfold pairKernelAverage bKernel symmetrisedKernel transposedKernel
  refine continuousOn_const.mul ?_
  have hsum := continuousOn_finsetSum (Finset.univ) (t := Set.Icc 0 T)
    (f := fun r : Fin N => fun s : ℝ => ∑ j : Fin N,
      if r < j then
        (linearisedKernel 2 f s ((D.S N s Z0) r) ((D.S N s Z0) j) +
          linearisedKernel 2 f s ((D.S N s Z0) j) ((D.S N s Z0) r))
      else 0)
    (fun r _ => ?_)
  · simpa [Finset.sum_apply] using hsum
  refine continuousOn_finsetSum (Finset.univ) (t := Set.Icc 0 T)
    (f := fun j : Fin N => fun s : ℝ =>
      if r < j then
        (linearisedKernel 2 f s ((D.S N s Z0) r) ((D.S N s Z0) j) +
          linearisedKernel 2 f s ((D.S N s Z0) j) ((D.S N s Z0) r))
      else 0)
    (fun j _ => ?_)
  by_cases hrj : r < j
  · simp only [hrj, if_true]
    exact (continuousOn_linearisedKernel_along D hT hZ r j).add
      (continuousOn_linearisedKernel_along D hT hZ j r)
  · simp only [hrj, if_false]
    exact continuousOn_const

/-- Continuity of the one-particle score-field term along the exact flow. -/
lemma continuousOn_oneParticleTerm_along
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {T : ℝ} (hT : T ≤ T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N,
      inner ℝ (velocityScore f s ((D.S N s Z0) i))
        (rieszField 2 f s (position ((D.S N s Z0) i)))) (Set.Icc 0 T) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hsub : Set.Icc 0 T ⊆ softTimeInterval T0 :=
    fun s hs => ⟨hs.1, hs.2.trans hT⟩
  have hpath : ∀ k : Fin N, ContinuousOn (fun s : ℝ => (D.S N s Z0) k) (Set.Icc 0 T) := by
    intro k s hs
    exact (hasDerivAt_pi.mp ((D.flow N).deriv s Z0 hZ) k).continuousAt.continuousWithinAt
  have hψjoint : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    soft_velocityScore_continuousOn hf hT0
  have hEjoint : ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) :=
    soft_rieszField_continuousOn hf
  have hterm : ∀ i : Fin N, ContinuousOn (fun s : ℝ =>
      inner ℝ (velocityScore f s ((D.S N s Z0) i))
        (rieszField 2 f s (position ((D.S N s Z0) i)))) (Set.Icc 0 T) := by
    intro i
    have hψ : ContinuousOn (fun s : ℝ => velocityScore f s ((D.S N s Z0) i))
        (Set.Icc 0 T) :=
      hψjoint.comp (continuousOn_id.prodMk (hpath i))
        (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
    have hE : ContinuousOn (fun s : ℝ => rieszField 2 f s (position ((D.S N s Z0) i)))
        (Set.Icc 0 T) := by
      have hmapE : ContinuousOn (fun s : ℝ => (s, position ((D.S N s Z0) i)))
          (Set.Icc 0 T) :=
        continuousOn_id.prodMk (continuous_fst.comp_continuousOn (hpath i))
      exact hEjoint.comp hmapE (fun s hs => ⟨hsub hs, Set.mem_univ _⟩)
    exact hψ.inner hE
  have hsum := continuousOn_finsetSum (Finset.univ) (t := Set.Icc 0 T)
    (f := fun i : Fin N => fun s : ℝ =>
      inner ℝ (velocityScore f s ((D.S N s Z0) i))
        (rieszField 2 f s (position ((D.S N s Z0) i))))
    (fun i _ => hterm i)
  exact continuousOn_const.mul hsum


/-- Integrated form of the likelihood derivative along the exact particle flow. -/
theorem exactCoulombLambda_eq_integral {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT0 : 0 < T) (hT : T ≤ T0)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    exactCoulombLambda (D.S N) f T Z0 =
      ∫ s in (0 : ℝ)..T,
        (- pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0) +
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i)))) := by
  let F : ℝ → ℝ := fun s =>
    - pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0) +
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        inner ℝ (velocityScore f s ((D.S N s Z0) i))
          (rieszField 2 f s (position ((D.S N s Z0) i)))
  have hcontΛ : ContinuousOn (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
      (Set.Icc 0 T) :=
    (continuousOn_exactCoulombLambda D hZ).mono (fun r hr => ⟨hr.1, hr.2.trans hT⟩)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0) (F s) s := by
    intro s hs
    exact hasDerivAt_exactCoulombLambda D hN hs.1 (lt_of_lt_of_le hs.2 hT) hZ
  have hcontF : ContinuousOn F (Set.Icc 0 T) := by
    exact (continuousOn_pairKernelAverage_bKernel_along D hT hZ).neg.add
      (continuousOn_oneParticleTerm_along D hT hZ)
  have hInt : IntervalIntegrable F volume 0 T :=
    hcontF.intervalIntegrable_of_Icc hT0.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT0.le hcontΛ
    (fun s hs => hderiv s hs) hInt
  -- Λ(0) = 0
  have hzero : exactCoulombLambda (D.S N) f 0 Z0 = 0 := by
    unfold exactCoulombLambda pathLogRatio
    rw [(D.flow N).zero Z0]
    simp
  rw [hzero, sub_zero] at hFTC
  exact hFTC.symm

end RieszChaos.ProofsB
