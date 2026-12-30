module

public import RieszChaos.ProofsB.Zero.ZplTransport
public import RieszChaos.Proofs.Centring
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos.ProofsB

/-- Velocity-slice identity for a density which is differentiable at a nonzero
value: `F(t,z) ⟨ψ, w⟩ = DF(t,z)(0,w)`, where `ψ` is the velocity score.
Replaces `RieszChaos.Proofs.pr_score_inner`, which needs `C2Profile`. -/
theorem zpl_slice_score {F : ℝ → Phase → ℝ} {t : ℝ} {z : Phase} (hne : F t z ≠ 0)
    (hd : DifferentiableAt ℝ (F t) z) (w : Pos) :
    F t z * inner ℝ (velocityScore F t z) w = fderiv ℝ (F t) z (0, w) := by
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => F t (z.1, u))
      ((fderiv ℝ (F t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    hd.hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore F t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (F t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change F t z * ((F t z)⁻¹ * fderiv ℝ (F t) z (0, w)) = fderiv ℝ (F t) z (0, w)
  field_simp

/-- Symmetrizing the sum over strictly ordered pairs gives the off-diagonal sum. -/
lemma zpl_sum_lt_pair {N : ℕ} (F : Fin N → Fin N → ℝ) :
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
theorem zpl_score_decomposition {α : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℕ} (hN : 0 < N) (s : ℝ) (Z : Config N) :
    - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i)))) =
      - pairKernelAverage (bKernel (linearisedKernel α f) s) Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore f s (Z i)) (rieszField α f s (position (Z i))) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  -- rewrite the pair average with `bKernel`
  have hpair_eq : pairKernelAverage (bKernel (linearisedKernel α f) s) Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then linearisedKernel α f s (Z i) (Z j) else 0 := by
    unfold pairKernelAverage
    congr 1
    have hstep : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then bKernel (linearisedKernel α f) s (Z i) (Z j) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then
          (linearisedKernel α f s (Z i) (Z j) +
            linearisedKernel α f s (Z j) (Z i)) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j <;> simp [h, bKernel, symmetrisedKernel, transposedKernel]
    rw [hstep]
    exact zpl_sum_lt_pair (fun i j : Fin N => linearisedKernel α f s (Z i) (Z j))
  -- the ordered sum in terms of the acceleration and the field term
  set A : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration α Z i) with hAdef
  set E : ℝ := ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (rieszField α f s (position (Z i))) with hEdef
  have hord : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then linearisedKernel α f s (Z i) (Z j) else 0) =
      (N : ℝ) * A - ((N : ℝ) - 1) * E := by
    have hterm : ∀ i : Fin N,
        (∑ j : Fin N, if i ≠ j then linearisedKernel α f s (Z i) (Z j) else 0) =
          (N : ℝ) * inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration α Z i) -
            ((N : ℝ) - 1) *
              inner ℝ (velocityScore f s (Z i)) (rieszField α f s (position (Z i))) := by
      intro i
      have hsplit : ∀ j : Fin N,
          (if i ≠ j then linearisedKernel α f s (Z i) (Z j) else 0) =
            (if i ≠ j then
              inner ℝ (velocityScore f s (Z i))
                (rieszKernel α (position (Z i) - position (Z j))) else 0) -
            (if i ≠ j then
              inner ℝ (velocityScore f s (Z i))
                (rieszField α f s (position (Z i))) else 0) := by
        intro j
        by_cases h : i ≠ j
        · simp [h, linearisedKernel, linearisedForceKernel, inner_sub_right]
        · simp [h]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_sub_distrib]
      have hKsum : (∑ j : Fin N, if i ≠ j then
            inner ℝ (velocityScore f s (Z i))
              (rieszKernel α (position (Z i) - position (Z j))) else 0) =
          inner ℝ (velocityScore f s (Z i))
            (∑ j ∈ Finset.univ.erase i,
              rieszKernel α (position (Z i) - position (Z j))) := by
        rw [inner_sum, ← Finset.sum_filter]
        congr 1
        ext j
        simp [Finset.mem_erase, ne_comm]
      have hEsum : (∑ j : Fin N, if i ≠ j then
            inner ℝ (velocityScore f s (Z i))
              (rieszField α f s (position (Z i))) else 0) =
          ((N : ℝ) - 1) *
            inner ℝ (velocityScore f s (Z i))
              (rieszField α f s (position (Z i))) := by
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
            rieszKernel α (position (Z i) - position (Z j))) =
          (N : ℝ) • RieszChaos.rieszAcceleration α Z i := by
        unfold RieszChaos.rieszAcceleration
        simp only [configPosition]
        rw [smul_smul, mul_inv_cancel₀ hNne, one_smul]
      rw [hKsum, hEsum, hacc, inner_smul_right]
    calc (∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then linearisedKernel α f s (Z i) (Z j) else 0)
        = ∑ i : Fin N, ((N : ℝ) *
              inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration α Z i) -
            ((N : ℝ) - 1) *
              inner ℝ (velocityScore f s (Z i)) (rieszField α f s (position (Z i)))) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (N : ℝ) * A - ((N : ℝ) - 1) * E := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- rewrite the left side
  have hneg : - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
        (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i)))) = -A + E := by
    rw [hAdef, hEdef]
    calc - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
          (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i))))
        = ∑ i : Fin N, -inner ℝ (velocityScore f s (Z i))
            (RieszChaos.rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
          rw [Finset.sum_neg_distrib]
      _ = ∑ i : Fin N, (-inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration α Z i) +
            inner ℝ (velocityScore f s (Z i)) (rieszField α f s (position (Z i)))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_sub_right]
          ring
      _ = - (∑ i : Fin N, inner ℝ (velocityScore f s (Z i)) (RieszChaos.rieszAcceleration α Z i)) +
            ∑ i : Fin N, inner ℝ (velocityScore f s (Z i))
              (rieszField α f s (position (Z i))) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hneg, hpair_eq, hord, hEdef]
  field_simp [hNne]
  ring

/-- Derivative of `log F_t` along a particle path, for a density transported by
the GIVEN field `E`: the value is `⟨ψ, a - E⟩`. -/
theorem zpl_log_deriv {α T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZplTransported α T F E)
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) (i : Fin N) :
    HasDerivAt (fun r : ℝ => Real.log (F r ((S r Z0) i)))
      (inner ℝ (velocityScore F t ((S t Z0) i))
        (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))) t := by
  have ht1 : t < T + 1 := by linarith
  have ht_mem : t ∈ profileTimeInterval T := ⟨ht0.le, ht1.le⟩
  have hcoord : HasDerivAt (fun s : ℝ => (S s Z0) i)
      ((RieszChaos.rieszParticleField α (S t Z0)) i) t := by
    exact hasDerivAt_pi.mp (hS.deriv t Z0 hZ) i
  set g : ℝ × Phase → ℝ := fun p => F p.1 p.2 with hgdef
  have hset_mem : (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) ∈
      𝓝 (t, (S t Z0) i) :=
    prod_mem_nhds (Icc_mem_nhds ht0 ht1) Filter.univ_mem
  have hcontDiffAt : ContDiffAt ℝ 1 g (t, (S t Z0) i) :=
    hF.contDiffOn.contDiffAt hset_mem
  have hdiffAt : DifferentiableAt ℝ g (t, (S t Z0) i) :=
    hcontDiffAt.differentiableAt (by norm_num)
  have hfd : HasFDerivAt g (fderiv ℝ g (t, (S t Z0) i)) (t, (S t Z0) i) := hdiffAt.hasFDerivAt
  have hcurve : HasDerivAt (fun r : ℝ => (r, (S r Z0) i))
      ((1 : ℝ), (RieszChaos.rieszParticleField α (S t Z0)) i) t :=
    (hasDerivAt_id t).prodMk hcoord
  have hcomp : HasDerivAt (fun r : ℝ => g (r, (S r Z0) i))
      (fderiv ℝ g (t, (S t Z0) i) ((1 : ℝ), (RieszChaos.rieszParticleField α (S t Z0)) i)) t := by
    have h' := hfd.comp_hasDerivAt t hcurve
    convert h' using 1
    rfl
  have hEq : fderiv ℝ g (t, (S t Z0) i)
      ((1 : ℝ), (velocity ((S t Z0) i), E t (position ((S t Z0) i)))) = 0 := by
    have h := hF.equation t ht_mem ((S t Z0) i)
    rw [fderivWithin_of_mem_nhds hset_mem] at h
    exact h
  have htan : ((1 : ℝ), (RieszChaos.rieszParticleField α (S t Z0)) i) =
      ((1 : ℝ), (velocity ((S t Z0) i), E t (position ((S t Z0) i)))) +
      ((0 : ℝ), ((0 : Pos),
        RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))) := by
    ext <;> simp [RieszChaos.rieszParticleField, configVelocity, velocity, position, sub_eq_add_neg]
  rw [htan, map_add, hEq, zero_add] at hcomp
  have hpos : 0 < F t ((S t Z0) i) := hF.positive t ht_mem ((S t Z0) i)
  have hdF : DifferentiableAt ℝ (F t) ((S t Z0) i) := by
    have hφ : HasFDerivAt (fun u : Phase => (t, u))
        (ContinuousLinearMap.inr ℝ ℝ Phase) ((S t Z0) i) :=
      hasFDerivAt_prodMk_right t ((S t Z0) i)
    exact (hfd.comp ((S t Z0) i) hφ).differentiableAt
  have hslice : fderiv ℝ g (t, (S t Z0) i)
      ((0 : ℝ), ((0 : Pos),
        RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))) =
      F t ((S t Z0) i) *
        inner ℝ (velocityScore F t ((S t Z0) i))
          (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i))) := by
    have hφ : HasFDerivAt (fun u : Phase => (t, u))
        (ContinuousLinearMap.inr ℝ ℝ Phase) ((S t Z0) i) :=
      hasFDerivAt_prodMk_right t ((S t Z0) i)
    have hslice_fd : HasFDerivAt (fun u : Phase => F t u)
        ((fderiv ℝ g (t, (S t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase))
        ((S t Z0) i) := hfd.comp ((S t Z0) i) hφ
    have hslice_eq : fderiv ℝ (F t) ((S t Z0) i) =
        (fderiv ℝ g (t, (S t Z0) i)).comp (ContinuousLinearMap.inr ℝ ℝ Phase) :=
      hslice_fd.fderiv
    have hinner := zpl_slice_score (F := F) (t := t) (z := (S t Z0) i) hpos.ne' hdF
      (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))
    have hrev : (fderiv ℝ g (t, (S t Z0) i))
        ((0 : ℝ), ((0 : Pos),
          RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))) =
        fderiv ℝ (F t) ((S t Z0) i) ((0 : Pos),
          RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i))) := by
      rw [hslice_eq]; rfl
    rw [hrev, hinner]
  rw [hslice] at hcomp
  have hlog := hcomp.log hpos.ne'
  have hfuneq : (fun r : ℝ => Real.log (F r ((S r Z0) i))) =
      (fun y : ℝ => Real.log (g (y, (S y Z0) i))) := rfl
  rw [hfuneq]
  refine hlog.congr_deriv ?_
  simp only [g]
  field_simp [hpos.ne']

/-- Source-term derivative of the path log ratio for a density transported by a
given field `E`: the Riesz pair term, the one-particle field term with the
Riesz field of `F`, and the mismatch `⟨ψ, E - E[F]⟩`. -/
theorem zpl_source {α T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZplTransported α T F E)
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (hN : 0 < N) {t : ℝ} (ht0 : 0 < t) (htT : t < T)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    HasDerivAt (fun r => pathLogRatio S F (F 0) r Z0)
      (- pairKernelAverage (bKernel (linearisedKernel α F) t) (S t Z0) +
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          inner ℝ (velocityScore F t ((S t Z0) i))
            (rieszField α F t (position ((S t Z0) i)))) +
        ∑ i : Fin N,
          inner ℝ (velocityScore F t ((S t Z0) i))
            (E t (position ((S t Z0) i)) - rieszField α F t (position ((S t Z0) i)))) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i r => Real.log (F r ((S r Z0) i)))
    (fun i _ => zpl_log_deriv hF hS ht0 htT hZ i)
  have hconst : HasDerivAt (fun _ : ℝ => ∑ i : Fin N, Real.log (F 0 (Z0 i))) 0 t :=
    hasDerivAt_const t _
  have hd := hconst.sub hsum
  rw [zero_sub] at hd
  have hpt : ∀ i : Fin N,
      -inner ℝ (velocityScore F t ((S t Z0) i))
          (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i))) =
        -inner ℝ (velocityScore F t ((S t Z0) i))
            (RieszChaos.rieszAcceleration α (S t Z0) i - rieszField α F t (position ((S t Z0) i))) +
          inner ℝ (velocityScore F t ((S t Z0) i))
            (E t (position ((S t Z0) i)) - rieszField α F t (position ((S t Z0) i))) := by
    intro i
    simp only [inner_sub_right]
    ring
  have hsplit : -(∑ i : Fin N, inner ℝ (velocityScore F t ((S t Z0) i))
      (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i)))) =
      -(∑ i : Fin N, inner ℝ (velocityScore F t ((S t Z0) i))
          (RieszChaos.rieszAcceleration α (S t Z0) i -
            rieszField α F t (position ((S t Z0) i)))) +
        ∑ i : Fin N, inner ℝ (velocityScore F t ((S t Z0) i))
          (E t (position ((S t Z0) i)) - rieszField α F t (position ((S t Z0) i))) := by
    calc -(∑ i : Fin N, inner ℝ (velocityScore F t ((S t Z0) i))
          (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i))))
        = ∑ i : Fin N, -inner ℝ (velocityScore F t ((S t Z0) i))
            (RieszChaos.rieszAcceleration α (S t Z0) i - E t (position ((S t Z0) i))) :=
          by rw [Finset.sum_neg_distrib]
      _ = ∑ i : Fin N, (-inner ℝ (velocityScore F t ((S t Z0) i))
            (RieszChaos.rieszAcceleration α (S t Z0) i -
              rieszField α F t (position ((S t Z0) i))) +
            inner ℝ (velocityScore F t ((S t Z0) i))
              (E t (position ((S t Z0) i)) - rieszField α F t (position ((S t Z0) i)))) :=
          Finset.sum_congr rfl (fun i _ => hpt i)
      _ = _ := Finset.sum_add_distrib.trans (by rw [Finset.sum_neg_distrib])
  rw [hsplit, zpl_score_decomposition (α := α) (f := F) hN t (S t Z0)] at hd
  have hpath : (fun r => pathLogRatio S F (F 0) r Z0) =
      fun r => (∑ i : Fin N, Real.log (F 0 (Z0 i))) -
        ∑ i : Fin N, Real.log (F r ((S r Z0) i)) := by
    funext r
    rw [pathLogRatio, Finset.sum_sub_distrib]
  rw [hpath]
  exact hd

end RieszChaos.ProofsB
