module

public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.ProofsB.SeparationEvent
public import RieszChaos.ProofsB.Target1Proof
public import RieszChaos.ProofsB.TransportAux
public import RieszChaos.ProofsB.DerivExpansion
public import RieszChaos.ProofsB.FieldPairDecomposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma m3_plPhysTest_fderiv_bound (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ z : Phase, ‖fderiv ℝ (plPhysTest Φ a s) z‖ ≤ A * M := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun s hs a A hA z => ?_⟩
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have ha1 : ContDiff ℝ 1 (a s) := hA.2.1
  have hΦ1 : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsT
  have hdiff_a : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
    (ha1.differentiable one_ne_zero) _
  have hdiff_Φ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
    (hΦ1.differentiable one_ne_zero) z
  have hcomp : HasFDerivAt (plPhysTest Φ a s)
      ((fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)) z :=
    hdiff_a.hasFDerivAt.comp z hdiff_Φ.hasFDerivAt
  rw [show fderiv ℝ (plPhysTest Φ a s) z =
      (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) from
    hcomp.fderiv]
  calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
      ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ A * M := by
        have h1 : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
          have := hA.2.2 (Φ 0 s z)
          have ha0 : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
          linarith
        exact mul_le_mul h1 (hM s hsT z) (norm_nonneg _) hA.1

lemma m3_rieszAcceleration_norm_le_of_sep {N : ℕ} (hN : 2 ≤ N) {Z : Config N}
    (hsep : minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z) (i : Fin N) :
    ‖rieszAcceleration 2 Z i‖ ≤ (N : ℝ) ^ 6 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrpos : (0 : ℝ) < (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ‖rieszKernel 2 (configPosition Z i - configPosition Z j)‖ ≤ (N : ℝ) ^ 6 := by
    intro j hj
    have hij : i ≠ j := by
      have := (Finset.mem_erase.mp hj).1
      exact fun h => this h.symm
    have hge := hsep i j hij
    have hK := RieszChaos.M15.norm_rieszKernel_two
      (configPosition Z i - configPosition Z j)
    rw [hK]
    have hpow := Real.rpow_le_rpow_of_nonpos hrpos hge
      (by norm_num : (-(2 : ℝ)) ≤ 0)
    have hrpow : ((N : ℝ) ^ (-(3 : ℝ))) ^ (-(2 : ℝ)) = (N : ℝ) ^ 6 := by
      rw [← Real.rpow_mul hNpos.le]
      norm_num
    rw [hrpow] at hpow
    simpa [configPosition] using hpow
  have hsumK : ‖∑ j ∈ Finset.univ.erase i,
      rieszKernel 2 (configPosition Z i - configPosition Z j)‖ ≤
      ((N : ℝ) - 1) * (N : ℝ) ^ 6 := by
    calc ‖∑ j ∈ Finset.univ.erase i,
          rieszKernel 2 (configPosition Z i - configPosition Z j)‖
        ≤ ∑ j ∈ Finset.univ.erase i,
            ‖rieszKernel 2 (configPosition Z i - configPosition Z j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (N : ℝ) ^ 6 :=
          Finset.sum_le_sum fun j hj => hterm j hj
      _ = ((N : ℝ) - 1) * (N : ℝ) ^ 6 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.erase i).card = N - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
            simp
          rw [hcard]
          have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N)]
            simp
          rw [hNm1]
  unfold rieszAcceleration
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
        rieszKernel 2 (configPosition Z i - configPosition Z j)‖
      ≤ (N : ℝ)⁻¹ * (((N : ℝ) - 1) * (N : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left hsumK (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) ^ 6) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg N) 6)
    _ = (N : ℝ) ^ 6 := by
        rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

lemma m3_transportDerivative_bound_of_sep (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : ∀ s ∈ Set.Icc (0 : ℝ) T, IsCbOneBound (a s) A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z →
        |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ≤ B := by
  obtain ⟨Cbp, hCbp0, hCbp⟩ := pl_bp_act_uniform_abs_bound hbase hframe
  obtain ⟨Cre, hCre0, hCre⟩ := pl_field_residual_uniform_abs_bound hbase hframe
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  obtain ⟨M, hM0, hMfd⟩ := m3_plPhysTest_fderiv_bound hbase hframe
  have hA0 : 0 ≤ A := (hA 0 ⟨le_rfl, by linarith [hbase.hT]⟩).1
  let B : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) *
    (Cbp * A + A * M * ((N : ℝ) ^ 6 + CE)))
  have hB0 : 0 ≤ B := by
    refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) ?_
    refine mul_nonneg (Nat.cast_nonneg N) ?_
    exact add_nonneg (mul_nonneg hCbp0 hA0)
      (mul_nonneg (mul_nonneg hA0 hM0) (add_nonneg (pow_nonneg (Nat.cast_nonneg N) 6) hCE0))
  refine ⟨B, hB0, fun s hs Z hsep => ?_⟩
  have hZ : IsCollisionFree Z := by
    intro i j hij heq
    have hsep' := hsep i j hij
    rw [heq, sub_self, norm_zero] at hsep'
    have hrpos : (0 : ℝ) < (N : ℝ) ^ (-(3 : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    exact (not_le_of_gt hrpos) hsep'
  have hformula := pathLossTransportDerivative_eq_transportDerivativeFormula
    hbase hframe hS hs ha (hA s hs) hZ
  rw [hformula, transportDerivativeFormula]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  let term : Fin N → ℝ := fun i =>
    bp_act f Φ s (a s) (Φ 0 s (Z i)) +
      fderiv ℝ (plPhysTest Φ a s) (Z i)
        ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))
  have hterm : ∀ i : Fin N,
      |term i| ≤ Cbp * A + A * M * ((N : ℝ) ^ 6 + CE) := by
    intro i
    have hbp := hCbp s hs a A (hA s hs) (Φ 0 s (Z i))
    have hacc := m3_rieszAcceleration_norm_le_of_sep hN hsep i
    have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
    have hE := hCE s hsT (position (Z i))
    have hnormvec : ‖rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))‖ ≤
        (N : ℝ) ^ 6 + CE := by
      calc ‖rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))‖
          ≤ ‖rieszAcceleration 2 Z i‖ + ‖rieszField 2 f s (position (Z i))‖ :=
            norm_sub_le _ _
        _ ≤ (N : ℝ) ^ 6 + CE := add_le_add hacc hE
    have hfd := hMfd s hs a A (hA s hs) (Z i)
    have hvel_le : ‖plVelDeriv (plPhysTest Φ a s) (Z i)‖ ≤ A * M :=
      (plVelDeriv_norm_le).trans hfd
    have hsecond : |fderiv ℝ (plPhysTest Φ a s) (Z i)
        ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))| ≤
        A * M * ((N : ℝ) ^ 6 + CE) := by
      change |plVelDeriv (plPhysTest Φ a s) (Z i)
          (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))| ≤ _
      calc |plVelDeriv (plPhysTest Φ a s) (Z i)
            (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))|
          = ‖plVelDeriv (plPhysTest Φ a s) (Z i)
              (rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))‖ := rfl
        _ ≤ ‖plVelDeriv (plPhysTest Φ a s) (Z i)‖ *
              ‖rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))‖ :=
            (plVelDeriv (plPhysTest Φ a s) (Z i)).le_opNorm _
        _ ≤ (A * M) * ((N : ℝ) ^ 6 + CE) :=
            mul_le_mul hvel_le hnormvec (norm_nonneg _)
              (mul_nonneg hA0 hM0)
    exact (abs_add_le _ _).trans (add_le_add hbp hsecond)
  have hsum : |∑ i : Fin N, term i| ≤
      (N : ℝ) * (Cbp * A + A * M * ((N : ℝ) ^ 6 + CE)) := by
    calc |∑ i : Fin N, term i|
        ≤ ∑ i : Fin N, |term i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (Cbp * A + A * M * ((N : ℝ) ^ 6 + CE)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (N : ℝ) * (Cbp * A + A * M * ((N : ℝ) ^ 6 + CE)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
  have hmul : |(N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, term i| ≤ B := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * |∑ i : Fin N, term i|
        ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((N : ℝ) * (Cbp * A + A * M * ((N : ℝ) ^ 6 + CE))) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = B := rfl
  have hfun : (fun u : Phase => a s (Φ 0 s u)) = plPhysTest Φ a s := rfl
  rw [hfun]
  simpa [term, bp_act, transportDerivativeFormula] using hmul

lemma m3_pathLossFieldObservable_hasDerivAt
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T) :
    HasDerivAt (fun r : ℝ => pathLossFieldObservable Φ a r (S r Z0))
      (pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0)) s := by
  let F : ℝ → ℝ := fun r => pathLossFieldObservable Φ a r (S r Z0)
  have hflow : ∀ t : ℝ, S (t - s) (S s Z0) = S t Z0 := by
    intro t
    have h := hS.flow_add (t - s) s Z0 hZ0
    have ht : t - s + s = t := by ring
    rw [ht] at h
    exact h.symm
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt hs0, hsT⟩
  have hZ_s : IsCollisionFree (S s Z0) := hS.preserves_collisionFree s Z0 hZ0
  have hderiv_within := plTransportDeriv_hasDerivWithinAt hbase hframe ha hS hZ_s hsIcc
  have hfun : (fun t : ℝ => plFieldObs Φ a t (S (t - s) (S s Z0))) = F := by
    funext t
    simp only [F, hflow t, plFieldObs, pathLossFieldObservable]
  have hderiv_within' : HasDerivWithinAt F
      ((N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N,
        (bp_act f Φ s (a s) (Φ 0 s ((S s Z0) i)) +
          fderiv ℝ (plPhysTest Φ a s) ((S s Z0) i)
            (rieszParticleField 2 (S s Z0) i - vlasovField 2 f s ((S s Z0) i))))
      (profileTimeInterval T) s := by
    rw [← hfun]
    exact hderiv_within
  have hmem : profileTimeInterval T ∈ 𝓝 s := by
    refine Icc_mem_nhds hs0 ?_
    linarith [hsT, hbase.hT]
  have hderivAt : HasDerivAt F _ s := hderiv_within'.hasDerivAt hmem
  have hderiv_eq : pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0) =
      deriv F s := by
    unfold pathLossTransportDerivative
    have hfun2 : (fun t : ℝ =>
        pathLossFieldObservable Φ a t (S (t - s) (S s Z0))) = F := by
      funext t
      simp only [F, hflow t]
    rw [hfun2, derivWithin_of_mem_nhds hmem]
  change HasDerivAt F (pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0)) s
  rw [hderiv_eq, hderivAt.deriv]
  exact hderivAt

lemma m3_pathwise_telescoping_good
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : ∀ s ∈ Set.Icc (0 : ℝ) T, IsCbOneBound (a s) A)
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)) :
    pathLossFieldObservable Φ a τ (S τ Z0) - pathLossFieldObservable Φ a 0 Z0 =
      ∫ s in (0 : ℝ)..τ,
        pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0) := by
  let F : ℝ → ℝ := fun r => pathLossFieldObservable Φ a r (S r Z0)
  rcases eq_or_lt_of_le hτ0 with rfl | hτpos
  · rw [hS.zero Z0]
    simp
  have hScont : Continuous fun r : ℝ => S r Z0 := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (hS.deriv r Z0 hZ0).continuousAt
  have hGTcont : ContinuousOn (fun p : ℝ × Phase => plGT Φ a p)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    (plGT_contDiffOn hframe ha).continuousOn
  have hterm_cont : ∀ i : Fin N,
      ContinuousOn (fun r : ℝ => plGT Φ a (r, (S r Z0) i)) (Set.Icc (0 : ℝ) τ) := by
    intro i
    have hmaps : MapsTo (fun r : ℝ => (r, (S r Z0) i)) (Set.Icc (0 : ℝ) τ)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
      intro r hr
      exact ⟨⟨hr.1, by linarith [hr.2, hτT, hbase.hT]⟩, Set.mem_univ _⟩
    have hcurve : ContinuousOn (fun r : ℝ => (r, (S r Z0) i)) (Set.Icc (0 : ℝ) τ) :=
      continuousOn_id.prodMk (((continuous_apply i).comp hScont).continuousOn)
    exact hGTcont.comp hcurve hmaps
  have hsum_cont : ContinuousOn
      (fun r : ℝ => ∑ i : Fin N, plGT Φ a (r, (S r Z0) i)) (Set.Icc (0 : ℝ) τ) :=
    continuousOn_finsetSum Finset.univ fun i _ => hterm_cont i
  have hF_eq : F = fun r : ℝ =>
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, plGT Φ a (r, (S r Z0) i) := by
    funext r
    change plFieldObs Φ a r (S r Z0) = _
    rw [plFieldObs_eq_sum]
  have hcont : ContinuousOn F (Set.uIcc (0 : ℝ) τ) := by
    rw [Set.uIcc_of_le hτ0, hF_eq]
    exact hsum_cont.const_mul _
  have hdiff : ∀ s ∈ Set.uIoo (0 : ℝ) τ, DifferentiableAt ℝ F s := by
    intro s hs
    rw [Set.uIoo_of_le hτ0] at hs
    have hder := m3_pathLossFieldObservable_hasDerivAt hbase hframe hS hZ0 ha
      hs.1 (le_trans hs.2.le hτT)
    simpa [F] using hder.differentiableAt
  obtain ⟨B, hB0, hB⟩ := m3_transportDerivative_bound_of_sep hbase hframe hN hS ha hA
  have hbound_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) τ)),
      ‖deriv F s‖ ≤ B := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
      ⟨le_of_lt hs.1, le_trans hs.2.le hτT⟩
    have hsep_s := hsep s ⟨le_of_lt hs.1, hs.2.le⟩
    have hder := m3_pathLossFieldObservable_hasDerivAt hbase hframe hS hZ0 ha
      hs.1 (le_trans hs.2.le hτT)
    have hderF : deriv F s =
        pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0) := by
      simpa [F] using hder.deriv
    rw [hderF]
    exact hB s hsIcc (S s Z0) hsep_s
  have hIocfin : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) τ) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self) ?_
    exact measure_Icc_lt_top (μ := (volume : Measure ℝ))
  haveI hfinIoc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) τ)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hIocfin
  have hintIoc : Integrable (deriv F) (volume.restrict (Set.Ioc (0 : ℝ) τ)) := by
    refine Integrable.mono' (integrable_const B)
      (aestronglyMeasurable_deriv F (volume.restrict (Set.Ioc (0 : ℝ) τ))) ?_
    filter_upwards [hbound_ae] with s hs
    rw [Real.norm_eq_abs]
    exact hs
  have hint : IntervalIntegrable (deriv F) volume (0 : ℝ) τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0).2 hintIoc
  have hFTC : ∫ s in (0 : ℝ)..τ, deriv F s = F τ - F 0 :=
    intervalIntegral.integral_deriv_eq_sub_uIoo hcont hdiff hint
  have hEqInt : ∫ s in (0 : ℝ)..τ, deriv F s =
      ∫ s in (0 : ℝ)..τ,
        pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hτ0] at hs
    have hder := m3_pathLossFieldObservable_hasDerivAt hbase hframe hS hZ0 ha
      hs.1 (le_trans hs.2 hτT)
    simpa [F] using hder.deriv
  have hres : F τ - F 0 =
      ∫ s in (0 : ℝ)..τ,
        pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0) := by
    rw [← hFTC, hEqInt]
  simpa [F, hS.zero Z0] using hres

lemma m3_pathLossFieldObservable_zero_eq
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) {N : ℕ} (Z : Config N) :
    pathLossFieldObservable Φ a 0 Z = empiricalField (fun z : Phase => a 0 z) Z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hid : ∀ z : Phase, Φ 0 0 z = z :=
    hframe.characteristics.identity 0 h0
  unfold pathLossFieldObservable pulledBackEmpiricalField empiricalField
    vlasovPullback backwardCharacteristic
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hid]

lemma m3_gaussPLVectorX_eq_pathLossFieldObservable
    (Φ : ℝ → ℝ → Phase → Phase) {l : ℕ} (τ : ℝ)
    (φ : Fin l → Phase → ℝ) (a : ℝ → Phase → ℝ) {N : ℕ}
    (Z : Config N) (b : Fin l) (h : a τ = φ b) :
    gaussPLVectorX Φ τ φ Z b = pathLossFieldObservable Φ a τ Z := by
  unfold gaussPLVectorX pathLossFieldObservable
  rw [h]

lemma m3_pathwise_pointwise_good
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : ∀ s ∈ Set.Icc (0 : ℝ) T, IsCbOneBound (a s) A)
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0))
    (m : ℕ) :
    |pathLossFieldObservable Φ a τ (S τ Z0) -
        empiricalField (fun z : Phase => a 0 z) Z0| ≤
      ∫ s in (0 : ℝ)..τ,
        |pathLossTruncatedTransportField T S Φ a m s (S s Z0)| := by
  rw [← m3_pathLossFieldObservable_zero_eq hbase hframe a Z0]
  have htel := m3_pathwise_telescoping_good hbase hframe hN hS hτ0 hτT hZ0 ha hA hsep
  rw [htel]
  refine (intervalIntegral.abs_integral_le_integral_abs hτ0).trans ?_
  have hEqInt : (∫ s in (0 : ℝ)..τ,
        |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s (S s Z0)|) =
      ∫ s in (0 : ℝ)..τ,
        |pathLossTruncatedTransportField T S Φ a m s (S s Z0)| := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hτ0] at hs
    have hsep_s := hsep s hs
    unfold pathLossTruncatedTransportField
    rw [ite_eq_left hsep_s]
  exact le_of_eq hEqInt

lemma m3_rpow_neg_half_mul_nat {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) = Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)
      = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (N : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hNpos _ _).symm
    _ = Real.sqrt (N : ℝ) := by
        rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]

lemma m3_abs_empiricalField_le {N : ℕ} (hN : 1 ≤ N) {a : Phase → ℝ} {B : ℝ}
    (_hB0 : 0 ≤ B) (hB : ∀ z : Phase, |a z| ≤ B) (Z : Config N) :
    |empiricalField a Z| ≤ Real.sqrt (N : ℝ) * B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold empiricalField
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  have hsum : |∑ i : Fin N, a (Z i)| ≤ (N : ℝ) * B := by
    calc |∑ i : Fin N, a (Z i)| ≤ ∑ i : Fin N, |a (Z i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => hB (Z i)
      _ = (N : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
  have hsqrt : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) = Real.sqrt (N : ℝ) := by
    rcases (by omega : N = 1 ∨ 2 ≤ N) with rfl | h2
    · norm_num
    · exact m3_rpow_neg_half_mul_nat h2
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * |∑ i : Fin N, a (Z i)|
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ)) * B := by ring
    _ = Real.sqrt (N : ℝ) * B := by rw [hsqrt]

lemma m3_abs_pulledBackEmpiricalField_le
    {N : ℕ} (hN : 1 ≤ N) {Φ : ℝ → ℝ → Phase → Phase} {τ : ℝ}
    {a : Phase → ℝ} {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, |a z| ≤ B) (Z : Config N) :
    |pulledBackEmpiricalField (backwardCharacteristic Φ) τ a Z| ≤
      Real.sqrt (N : ℝ) * B := by
  unfold pulledBackEmpiricalField
  exact m3_abs_empiricalField_le hN _hB0 (fun z => hB (Φ 0 τ z)) Z

lemma m3_crude_sum_bound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (_hframe : IsVlasovFrame 2 T f Φ)
    {N l : ℕ} (hN : 2 ≤ N) {S : (N : ℕ) → ℝ → Config N → Config N}
    (_hS : IsRieszParticleFlow 2 (S N))
    {m : ℕ → ℕ} {C3 _γ Cb : ℝ} (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    {atest : Fin l → ℝ → Phase → ℝ} {τ : ℝ}
    (hback : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
      atest b τ = F.φ b ∧
      ∀ s ∈ profileTimeInterval T,
        IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4))
    (Z0 : Config N) :
    (∑ b : Fin l,
        |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0|) ≤
      (l : ℝ) * (Real.sqrt (N : ℝ) *
        (max C3 0 * (m N : ℝ) ^ 6 + max Cb 0 * (m N : ℝ) ^ 4)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm4n : 0 ≤ (m N : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
  have hm6n : 0 ≤ (m N : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
  have hC3pos : 0 ≤ max C3 0 := le_max_right _ _
  have hCbpos : 0 ≤ max Cb 0 := le_max_right _ _
  have hφ_bound : ∀ b : Fin l, ∀ z : Phase, |F.φ b z| ≤ max C3 0 * (m N : ℝ) ^ 6 := by
    intro b z
    have hcb := F.hCb b
    have h0 := hcb.bound 0 (Nat.zero_le 3) z
    rw [norm_iteratedFDeriv_zero] at h0
    have hval : |F.φ b z| ≤ C3 * (m N : ℝ) ^ 6 := by
      simpa [Real.norm_eq_abs] using h0
    calc |F.φ b z| ≤ C3 * (m N : ℝ) ^ 6 := hval
      _ ≤ max C3 0 * (m N : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm6n
  have ha_bound : ∀ b : Fin l, ∀ z : Phase,
      |atest b 0 z| ≤ max Cb 0 * (m N : ℝ) ^ 4 := by
    intro b z
    have hb : IsCbOneBound (atest b 0) (Cb * (m N : ℝ) ^ 4) :=
      (hback b).2.2 0 (m3_mem_profile_zero hbase)
    have hval : |atest b 0 z| ≤ Cb * (m N : ℝ) ^ 4 := m3_isCbOneBound_abs_le hb z
    calc |atest b 0 z| ≤ Cb * (m N : ℝ) ^ 4 := hval
      _ ≤ max Cb 0 * (m N : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm4n
  have hcoord : ∀ b : Fin l,
      |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0| ≤
        Real.sqrt (N : ℝ) *
          (max C3 0 * (m N : ℝ) ^ 6 + max Cb 0 * (m N : ℝ) ^ 4) := by
    intro b
    have hX : |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b| ≤
        Real.sqrt (N : ℝ) * (max C3 0 * (m N : ℝ) ^ 6) := by
      unfold gaussPLVectorX
      exact m3_abs_pulledBackEmpiricalField_le hN1
        (mul_nonneg hC3pos hm6n) (hφ_bound b) (S N τ Z0)
    have hY : |empiricalField (fun z : Phase => atest b 0 z) Z0| ≤
        Real.sqrt (N : ℝ) * (max Cb 0 * (m N : ℝ) ^ 4) :=
      m3_abs_empiricalField_le hN1 (mul_nonneg hCbpos hm4n) (ha_bound b) Z0
    calc |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0|
        ≤ |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b| +
            |empiricalField (fun z : Phase => atest b 0 z) Z0| := abs_sub _ _
      _ ≤ Real.sqrt (N : ℝ) * (max C3 0 * (m N : ℝ) ^ 6) +
            Real.sqrt (N : ℝ) * (max Cb 0 * (m N : ℝ) ^ 4) := add_le_add hX hY
      _ = Real.sqrt (N : ℝ) *
            (max C3 0 * (m N : ℝ) ^ 6 + max Cb 0 * (m N : ℝ) ^ 4) := by ring
  calc (∑ b : Fin l,
        |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0|)
      ≤ ∑ _b : Fin l, (Real.sqrt (N : ℝ) *
          (max C3 0 * (m N : ℝ) ^ 6 + max Cb 0 * (m N : ℝ) ^ 4)) :=
        Finset.sum_le_sum fun b _ => hcoord b
    _ = (l : ℝ) * (Real.sqrt (N : ℝ) *
          (max C3 0 * (m N : ℝ) ^ 6 + max Cb 0 * (m N : ℝ) ^ 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp

end RieszChaos.ProofsB
