module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxoA
public import RieszChaos.ProofsB.MaxwellLayer.MxoB

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos.ProofsB.Mxw

/-- Score identity: `f_t(z) ⟪ψ_t(z), w⟫ = ∂_v f_t(z)[w]` for a polynomial profile. -/
theorem mxo_score_inner {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (hf.positive t ht z).ne'
  have hd : Differentiable ℝ (f t) := (hf.schwartz.contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp


theorem mxo_overlap_log_deriv {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : PolyProfile T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) (i : Fin N) :
    HasDerivAt (fun r : ℝ => Real.log (f r ((S r Z0) i)))
      (inner ℝ (velocityScore f t ((S t Z0) i))
        (RieszChaos.rieszAcceleration 2 (S t Z0) i -
          rieszField 2 f t (position ((S t Z0) i)))) t := by
  have ht1 : t < T + 1 := by linarith
  have ht_mem : t ∈ profileTimeInterval T := ⟨ht0.le, ht1.le⟩
  -- derivative of the particle trajectory `s ↦ (S_s Z0) i`
  have hcoord : HasDerivAt (fun s : ℝ => (S s Z0) i)
      ((RieszChaos.rieszParticleField 2 (S t Z0)) i) t := by
    exact hasDerivAt_pi.mp (hS.deriv t Z0 hZ) i
  -- joint differentiability of `f` at `(t, z)`
  set g : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hgdef
  have hset_mem : (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) ∈
      𝓝 (t, (S t Z0) i) :=
    prod_mem_nhds (Icc_mem_nhds ht0 ht1) Filter.univ_mem
  have hcontDiffAt : ContDiffAt ℝ 1 g (t, (S t Z0) i) :=
    hf.classical.contDiffOn.contDiffAt hset_mem
  have hdiffAt : DifferentiableAt ℝ g (t, (S t Z0) i) :=
    hcontDiffAt.differentiableAt (by norm_num)
  have hfd : HasFDerivAt g (fderiv ℝ g (t, (S t Z0) i))
      (t, (S t Z0) i) := hdiffAt.hasFDerivAt
  -- composition with `r ↦ (r, S_r Z0 i)`
  have hcurve : HasDerivAt (fun r : ℝ => (r, (S r Z0) i))
      ((1 : ℝ), (RieszChaos.rieszParticleField 2 (S t Z0)) i) t :=
    (hasDerivAt_id t).prodMk hcoord
  have hcomp : HasDerivAt (fun r : ℝ => g (r, (S r Z0) i))
      (fderiv ℝ g (t, (S t Z0) i) ((1 : ℝ), (RieszChaos.rieszParticleField 2 (S t Z0)) i)) t := by
    have h' := hfd.comp_hasDerivAt t hcurve
    convert h' using 1
    rfl
  -- evaluate the derivative using the Vlasov equation
  have hEq : fderiv ℝ g (t, (S t Z0) i)
      ((1 : ℝ), (velocity ((S t Z0) i),
        rieszField 2 f t (position ((S t Z0) i)))) = 0 := by
    have h := hf.classical.equation t ht_mem ((S t Z0) i)
    rw [fderivWithin_of_mem_nhds hset_mem] at h
    exact h
  have htan : ((1 : ℝ), (RieszChaos.rieszParticleField 2 (S t Z0)) i) =
      ((1 : ℝ), (velocity ((S t Z0) i),
        rieszField 2 f t (position ((S t Z0) i)))) +
      ((0 : ℝ), ((0 : Pos),
        RieszChaos.rieszAcceleration 2 (S t Z0) i -
          rieszField 2 f t (position ((S t Z0) i)))) := by
    ext <;> simp [RieszChaos.rieszParticleField,  configVelocity, velocity, position, sub_eq_add_neg]
  rw [htan, map_add, hEq, zero_add] at hcomp
  -- identify the velocity derivative with the score pairing
  have hslice : fderiv ℝ g (t, (S t Z0) i)
      ((0 : ℝ), ((0 : Pos),
        RieszChaos.rieszAcceleration 2 (S t Z0) i -
          rieszField 2 f t (position ((S t Z0) i)))) =
      f t ((S t Z0) i) *
        inner ℝ (velocityScore f t ((S t Z0) i))
          (RieszChaos.rieszAcceleration 2 (S t Z0) i -
            rieszField 2 f t (position ((S t Z0) i))) := by
    have hφ : HasFDerivAt (fun u : Phase => (t, u))
        (ContinuousLinearMap.inr ℝ ℝ Phase) ((S t Z0) i) :=
      hasFDerivAt_prodMk_right t ((S t Z0) i)
    have hslice_fd : HasFDerivAt (fun u : Phase => f t u)
        ((fderiv ℝ g (t, (S t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase))
        ((S t Z0) i) := hfd.comp ((S t Z0) i) hφ
    have hslice_eq : fderiv ℝ (f t) ((S t Z0) i) =
        (fderiv ℝ g (t, (S t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
      hslice_fd.fderiv
    have hinner := mxo_score_inner hf ht_mem ((S t Z0) i)
      (RieszChaos.rieszAcceleration 2 (S t Z0) i -
        rieszField 2 f t (position ((S t Z0) i)))
    have hrev : (fderiv ℝ g (t, (S t Z0) i))
        ((0 : ℝ), ((0 : Pos),
          RieszChaos.rieszAcceleration 2 (S t Z0) i -
            rieszField 2 f t (position ((S t Z0) i)))) =
        fderiv ℝ (f t) ((S t Z0) i) ((0 : Pos),
          RieszChaos.rieszAcceleration 2 (S t Z0) i -
            rieszField 2 f t (position ((S t Z0) i))) := by
      rw [hslice_eq]; rfl
    rw [hrev, hinner]
  rw [hslice] at hcomp
  have hpos : 0 < f t ((S t Z0) i) :=
    hf.positive t ht_mem ((S t Z0) i)
  have hlog := hcomp.log hpos.ne'
  have hfuneq : (fun r : ℝ => Real.log (f r ((S r Z0) i))) =
      (fun y : ℝ => Real.log (g (y, (S y Z0) i))) := rfl
  rw [hfuneq]
  refine hlog.congr_deriv ?_
  simp only [g]
  field_simp [hpos.ne']

lemma mxo_overlap_sum_lt_pair {N : ℕ} (F : Fin N → Fin N → ℝ) :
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

theorem mxo_overlap_score_decomposition  {f : ℝ → Phase → ℝ}
    {N : ℕ} (hN : 0 < N) (s : ℝ) (Z : Config N) :
    - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (RieszChaos.rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))) =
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
    exact mxo_overlap_sum_lt_pair (fun i j : Fin N => linearisedKernel 2 f s (Z i) (Z j))
  -- the ordered sum in terms of the acceleration and the field term
  set A : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration 2 Z i) with hAdef
  set E : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i))) with hEdef
  have hord : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0) =
      (N : ℝ) * A - ((N : ℝ) - 1) * E := by
    have hterm : ∀ i : Fin N,
        (∑ j : Fin N, if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0) =
          (N : ℝ) * inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration 2 Z i) -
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
          (N : ℝ) • RieszChaos.rieszAcceleration 2 Z i := by
        unfold RieszChaos.rieszAcceleration
        simp only [configPosition]
        rw [smul_smul, mul_inv_cancel₀ hNne, one_smul]
      rw [hKsum, hEsum, hacc, inner_smul_right]
    calc (∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then linearisedKernel 2 f s (Z i) (Z j) else 0)
        = ∑ i : Fin N, ((N : ℝ) *
              inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration 2 Z i) -
            ((N : ℝ) - 1) *
              inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i)))) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (N : ℝ) * A - ((N : ℝ) - 1) * E := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- rewrite the left side
  have hneg : - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (RieszChaos.rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))) = -A + E := by
    rw [hAdef, hEdef]
    calc - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
          (RieszChaos.rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))))
        = ∑ i : Fin N, -inner ℝ (velocityScore f s (Z i))
            (RieszChaos.rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
          rw [Finset.sum_neg_distrib]
      _ = ∑ i : Fin N, (-inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration 2 Z i) +
            inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i)))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_sub_right]
          ring
      _ = - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration 2 Z i)) +
            ∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
              (rieszField 2 f s (position (Z i))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hneg, hpair_eq, hord, hEdef]
  field_simp [hNne]
  ring

theorem mxo_process_source {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    HasDerivAt (fun r => pathLogRatio S f (f 0) r Z0)
      (- pairKernelAverage (bKernel (linearisedKernel 2 f) t) (S t Z0) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore f t ((S t Z0) i))
            (rieszField 2 f t (position ((S t Z0) i)))) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i r => Real.log (f r ((S r Z0) i)))
    (fun i _ => mxo_overlap_log_deriv hf hS ht0 htT hZ i)
  have hconst : HasDerivAt (fun _ : ℝ => ∑ i : Fin N, Real.log (f 0 (Z0 i))) 0 t :=
    hasDerivAt_const t _
  have hd := hconst.sub hsum
  rw [zero_sub, mxo_overlap_score_decomposition (f := f) hN t (S t Z0)] at hd
  have hpath : (fun r => pathLogRatio S f (f 0) r Z0) =
      fun r => (∑ i : Fin N, Real.log (f 0 (Z0 i))) -
        ∑ i : Fin N, Real.log (f r ((S r Z0) i)) := by
    funext r
    rw [pathLogRatio, Finset.sum_sub_distrib]
  rw [hpath]
  exact hd

theorem mxo_overlap_source {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    HasDerivAt (fun r => pathLogRatio S f (f 0) r Z0)
      (- pairKernelAverage (bKernel (linearisedKernel 2 f) t) (S t Z0) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore f t ((S t Z0) i))
            (rieszField 2 f t (position ((S t Z0) i)))) t :=
  mxo_process_source hf hS hN ht0 htT hZ

theorem mxo_overlap_path {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousOn (fun r => varSupCorrected f S P r Z) (Icc 0 T) ∧
      ∀ r ∈ Ioo 0 T, HasDerivAt (fun u => varSupCorrected f S P u Z)
        (varSupCorrectedDeriv T f S P r Z) r := by
  have hI : Icc (0 : ℝ) T ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨hr.1, by linarith [hr.2]⟩
  have hflow (r : ℝ) : (fun u => P u (S (u - r) (S r Z))) = fun u => P u (S u Z) := by
    funext u
    rw [← hS.flow_add (u - r) r Z hZ, sub_add_cancel]
  have hDP (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      HasDerivWithinAt (fun u => P u (S u Z))
        (derivWithin (fun u => P u (S (u - r) (S r Z))) (profileTimeInterval T) r)
        (profileTimeInterval T) r := by
    rw [← hflow r]
    exact (hP r hr (S r Z) (hS.preserves_collisionFree r Z hZ)).hasDerivWithinAt
  have hcontP : ContinuousOn (fun r => P r (S r Z)) (Icc 0 T) :=
    fun r hr => ((hDP r (hI hr)).continuousWithinAt.mono hI)
  have htraj : Continuous (fun r => S r Z) :=
    continuous_iff_continuousAt.mpr fun r => (hS.deriv r Z hZ).continuousAt
  have hpart (i : Fin N) : ContinuousOn (fun r => Real.log (f r (S r Z i))) (Icc 0 T) := by
    have hpair : Continuous (fun r => (r, S r Z i)) :=
      continuous_id.prodMk ((continuous_apply i).comp htraj)
    have hden : ContinuousOn (fun r => f r (S r Z i)) (Icc 0 T) :=
      hf.classical.contDiffOn.continuousOn.comp hpair.continuousOn
        (fun r hr => ⟨hI hr, mem_univ _⟩)
    exact hden.log (fun r hr => (hf.positive r (hI hr) _).ne')
  have hlog : ContinuousOn (fun r => pathLogRatio S f (f 0) r Z) (Icc 0 T) := by
    unfold pathLogRatio
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hpart i)
  refine ⟨Real.continuous_exp.comp_continuousOn (hcontP.sub hlog), ?_⟩
  intro r hr
  have hrT : r < T + 1 := by linarith [hr.2]
  have hPr := (hDP r (hI ⟨hr.1.le, hr.2.le⟩)).hasDerivAt (Icc_mem_nhds hr.1 hrT)
  have hLr := mxo_overlap_source hf hS hN hr.1 hr.2 hZ
  refine ((hPr.sub hLr).exp).congr_deriv ?_
  unfold varSupCorrectedDeriv varSupCorrected varSupResidualAt varSupSelfField
  simp only [Pi.sub_apply]
  ring

end RieszChaos.ProofsB.Mxw
