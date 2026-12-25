module

public import RieszChaos.ProofsB.MixtureAssemblyAux

/-!
# Bounds on the good comparison event for the mixture path-loss proof
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

open RieszChaos.Proofs RieszChaos.ProofsB RieszChaos.ProofsB.Mixture

lemma isCbOneBound_mono' {a : Phase → ℝ} {A B : ℝ}
    (h : IsCbOneBound a A) (hAB : A ≤ B) : IsCbOneBound a B :=
  ⟨le_trans h.1 hAB, h.2.1, fun z => le_trans (h.2.2 z) hAB⟩

/-- The backward test family obtained from `GaussianBackwardTestAdjoint` with
terminal value `F.φ b` at time `τ`, scaled for the `C_b^1` bound
`2 (Cj1 m^4)`. -/
noncomputable def mixtureBackwardFamily
    {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hback : GaussianBackwardTestAdjoint D.Φ D)
    {l : ℕ} {m : ℕ → ℕ} {C3 : ℝ} {N : ℕ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    (Cj1 : ℝ) (hCb1 : ∀ b : Fin l,
      IsCbOneBound (F.φ b) (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)))
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) : Fin l → ℝ → Phase → ℝ :=
  fun b => Classical.choose
    ((Classical.choose_spec hback).2 (F.φ b)
      (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)) (hCb1 b)
      (F.hφ b).smoothBounded τ hτ)

lemma mixtureBackwardFamily_spec
    {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hback : GaussianBackwardTestAdjoint D.Φ D)
    {l : ℕ} {m : ℕ → ℕ} {C3 : ℝ} {N : ℕ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    (Cj1 : ℝ) (hCb1 : ∀ b : Fin l,
      IsCbOneBound (F.φ b) (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)))
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    (∀ b : Fin l,
      IsBackwardTest 2 T f D.Φ (mixtureBackwardFamily D hback F Cj1 hCb1 hτ b) ∧
      mixtureBackwardFamily D hback F Cj1 hCb1 hτ b τ = F.φ b ∧
      ∀ s ∈ profileTimeInterval T,
        IsCbOneBound (mixtureBackwardFamily D hback F Cj1 hCb1 hτ b s)
          (((2 * Classical.choose hback) * Cj1) * ((m N : ℕ) : ℝ) ^ 4)) ∧
    (∀ b : Fin l,
      (fun z : Phase => mixtureBackwardFamily D hback F Cj1 hCb1 hτ b 0 z)
        =ᵐ[vlasovMeasure f 0]
        (fun z : Phase =>
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (F.φ b) (F.hφ b).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) z)) := by
  classical
  have hspec := Classical.choose_spec hback
  have hCbpos : 0 < Classical.choose hback := hspec.1
  have hbackfun := hspec.2
  constructor
  · intro b
    have hb := Classical.choose_spec
      (hbackfun (F.φ b) (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)) (hCb1 b)
        (F.hφ b).smoothBounded τ hτ)
    refine ⟨hb.1, hb.2.1, fun s hs => ?_⟩
    have heq : Classical.choose hback * (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)) =
        ((2 * Classical.choose hback) * Cj1) * ((m N : ℕ) : ℝ) ^ 4 := by ring
    exact isCbOneBound_mono' (hb.2.2.1 s hs) (le_of_eq heq)
  · intro b
    have hb := Classical.choose_spec
      (hbackfun (F.φ b) (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)) (hCb1 b)
        (F.hφ b).smoothBounded τ hτ)
    exact hb.2.2.2

/-- The empirical field of the time-zero slices of the chosen backward family
equals the `Y` vector almost surely under the initial product law. -/
lemma mixtureBackwardFamily_empiricalField_ae_eq
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hback : GaussianBackwardTestAdjoint D.Φ D)
    {l : ℕ} {m : ℕ → ℕ} {C3 : ℝ} {N : ℕ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    (Cj1 : ℝ) (hCb1 : ∀ b : Fin l,
      IsCbOneBound (F.φ b) (2 * (Cj1 * ((m N : ℕ) : ℝ) ^ 4)))
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    ∀ᵐ Z0 ∂(initialProductLaw (f 0) N),
      (fun b : Fin l =>
        empiricalField (fun z : Phase =>
          mixtureBackwardFamily D hback F Cj1 hCb1 hτ b 0 z) Z0) =
        gaussPLVectorY D τ F.φ F.hφ Z0 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  have hae_coord : ∀ b : Fin l,
      (fun z : Phase => mixtureBackwardFamily D hback F Cj1 hCb1 hτ b 0 z)
        =ᵐ[vlasovMeasure f 0]
        (fun z : Phase =>
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (F.φ b) (F.hφ b).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) z) :=
    (mixtureBackwardFamily_spec D hback F Cj1 hCb1 hτ).2
  have hsingle : ∀ b : Fin l,
      (fun Z0 : Config N => empiricalField (fun z : Phase =>
        mixtureBackwardFamily D hback F Cj1 hCb1 hτ b 0 z) Z0)
        =ᵐ[initialProductLaw (f 0) N]
      (fun Z0 : Config N => empiricalField (fun z : Phase =>
        ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (F.φ b) (F.hφ b).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) z) Z0) := by
    intro b
    exact empiricalField_pi_ae_eq (hae_coord b) N
  have hall : ∀ᵐ Z0 ∂(initialProductLaw (f 0) N),
      ∀ b ∈ (Finset.univ : Finset (Fin l)),
        empiricalField (fun z : Phase =>
          mixtureBackwardFamily D hback F Cj1 hCb1 hτ b 0 z) Z0 =
        empiricalField (fun z : Phase =>
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (F.φ b) (F.hφ b).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) z) Z0 := by
    rw [Filter.eventually_all_finset]
    intro b _
    exact hsingle b
  filter_upwards [hall] with Z0 hZ0
  funext b
  have h := hZ0 b (Finset.mem_univ b)
  unfold gaussPLVectorY
  exact h

/-- Integrability of the pathwise absolute difference sum under the initial
product law. -/
lemma integrable_mixture_pathwise_sum
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN1 : 1 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    {l : ℕ} {m : ℕ → ℕ} {C3 : ℝ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    (hCb3 : ∀ b : Fin l, IsCbBound 3 (F.φ b) (C3 * ((m N : ℕ) : ℝ) ^ 6))
    {atest : Fin l → ℝ → Phase → ℝ} {A0 : ℝ}
    (hA0 : ∀ b : Fin l, IsCbOneBound (atest b 0) A0) :
    Integrable (fun Z0 : Config N =>
        ∑ b : Fin l,
          |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|)
      (initialProductLaw (f 0) N) := by
  classical
  letI hfin : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  by_cases hl0 : l = 0
  · subst l
    have hzero : (fun Z0 : Config N =>
        ∑ b : Fin 0,
          |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|) = fun _ => 0 := by
      funext Z0; simp
    rw [hzero]
    exact integrable_const _
  · have hA0nn : 0 ≤ A0 := by
      have b0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
      exact (hA0 b0).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hcoeff_le : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      simpa using this
    refine integrable_finsetSum Finset.univ fun b _ => ?_
    have hX : Integrable (fun Z0 : Config N =>
        gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b) μ0 :=
      integrable_gaussPLVectorX_comp_flow D hS hτ F.φ F.hφ hCb3 hN1 b
    have hemp : Integrable (fun Z0 : Config N =>
        empiricalField (fun z : Phase => atest b 0 z) Z0) μ0 := by
      have hcont : Continuous (fun z : Phase => atest b 0 z) :=
        (hA0 b).2.1.continuous
      have hmeas : Measurable (fun Z0 : Config N =>
          empiricalField (fun z : Phase => atest b 0 z) Z0) := by
        unfold empiricalField
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          hcont.measurable.comp (measurable_pi_apply i))
      have hbound : ∀ Z0 : Config N,
          |empiricalField (fun z : Phase => atest b 0 z) Z0| ≤ (N : ℝ) * A0 := by
        intro Z0
        rw [empiricalField_eq_sum, abs_mul, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)]
        have hsum_abs : |∑ i : Fin N, atest b 0 (Z0 i)| ≤
            ∑ i : Fin N, |atest b 0 (Z0 i)| := Finset.abs_sum_le_sum_abs _ _
        have hterm : ∀ i : Fin N, |atest b 0 (Z0 i)| ≤ A0 := by
          intro i
          have hbnd := (hA0 b).2.2 (Z0 i)
          have hnn : 0 ≤ ‖fderiv ℝ (atest b 0) (Z0 i)‖ := norm_nonneg _
          linarith
        have hsum_le : ∑ i : Fin N, |atest b 0 (Z0 i)| ≤ (N : ℝ) * A0 := by
          calc ∑ i : Fin N, |atest b 0 (Z0 i)| ≤ ∑ _i : Fin N, A0 :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = (N : ℝ) * A0 := by simp
        have hcoeff_nn : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
        have hsum_nn : 0 ≤ ∑ i : Fin N, |atest b 0 (Z0 i)| :=
          Finset.sum_nonneg fun i _ => abs_nonneg _
        calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * |∑ i : Fin N, atest b 0 (Z0 i)|
            ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N, |atest b 0 (Z0 i)| :=
              mul_le_mul_of_nonneg_left hsum_abs hcoeff_nn
          _ ≤ 1 * ((N : ℝ) * A0) := by
              exact mul_le_mul hcoeff_le hsum_le hsum_nn (by norm_num)
          _ = (N : ℝ) * A0 := by ring
      exact Integrable.of_bound hmeas.aestronglyMeasurable ((N : ℝ) * A0)
        (Filter.Eventually.of_forall hbound)
    exact (hX.sub hemp).abs

/-- If the comparison integral is bounded by `Rint` on the good path event and
the `Y` vector has second moment bounded by `Yint`, then the probability of
the complement of the good comparison event inside `H` is at most
`Rint / ρ + Yint / Ybound²`. -/
lemma mixture_goodPath_bad_prob_le
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hback : GaussianBackwardTestAdjoint D.Φ D)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t τ γ : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} {m : ℕ → ℕ} {C3 C6 : ℝ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    (hCb3 : ∀ b : Fin l, IsCbBound 3 (F.φ b) (C3 * ((m N : ℕ) : ℝ) ^ 6))
    {atest : Fin l → ℝ → Phase → ℝ} {A0 : ℝ}
    (hA0 : ∀ b : Fin l, IsCbOneBound (atest b 0) A0)
    {ρ Ybound Rint Yint : ℝ} (hρ : 0 < ρ) (hY : 0 < Ybound)
    (hRint : ∫ Z0 : Config N,
        (if pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          then ∑ b : Fin l,
            |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) ∂(initialProductLaw (f 0) N) ≤ Rint)
    (hYint : Integrable (fun Z0 : Config N =>
        ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2)
        (initialProductLaw (f 0) N) ∧
      (∫ Z0 : Config N,
        ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ^ 2
        ∂(initialProductLaw (f 0) N)) ≤ Yint) :
    (initialProductLaw (f 0) N).real
      ({Z0 : Config N |
          pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)} ∩
        ({Z0 : Config N |
          pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ) ∧
            (∑ b : Fin l,
              |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|) ≤ ρ ∧
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ≤ Ybound})ᶜ)
      ≤ Rint / ρ + Yint / Ybound ^ 2 := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  let H : Set (Config N) :=
    {Z0 : Config N | pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
  let Fsum : Config N → ℝ := fun Z0 =>
    ∑ b : Fin l,
      |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
        empiricalField (fun z : Phase => atest b 0 z) Z0|
  let Ynorm : Config N → ℝ := fun Z0 =>
    ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖
  let Good : Set (Config N) :=
    {Z0 : Config N | Z0 ∈ H ∧ Fsum Z0 ≤ ρ ∧ Ynorm Z0 ≤ Ybound}
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase hW.continuous hW.nonneg hN hS htT)
      measurable_const
  have hsum_int : Integrable Fsum μ0 := by
    have hint := integrable_mixture_pathwise_sum hbase D (by omega : 1 ≤ N) hS
      ⟨hτ0, by linarith⟩ F hCb3 hA0
    exact hint
  have hG1_int : Integrable (H.indicator Fsum) μ0 := hsum_int.indicator hHmeas
  have hG1_nn : ∀ Z0, 0 ≤ H.indicator Fsum Z0 := by
    intro Z0
    by_cases hZ : Z0 ∈ H
    · rw [Set.indicator_of_mem hZ]
      exact Finset.sum_nonneg fun b _ => abs_nonneg _
    · rw [Set.indicator_of_notMem hZ]
  have hG1_bound : ∫ Z0, H.indicator Fsum Z0 ∂μ0 ≤ Rint := by
    have heq : (fun Z0 : Config N => H.indicator Fsum Z0) =
        fun Z0 => if pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          then ∑ b : Fin l,
            |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0 := by
      funext Z0
      by_cases hZ : Z0 ∈ H
      · have hZ' : pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ) := hZ
        rw [Set.indicator_of_mem hZ, if_pos hZ']
      · have hZ' : ¬ pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ) :=
          fun h => hZ h
        rw [Set.indicator_of_notMem hZ, if_neg hZ']
    rw [heq]; exact hRint
  have hBad1 : μ0.real (H ∩ {Z0 : Config N | ρ < Fsum Z0}) ≤ Rint / ρ := by
    have hsub : H ∩ {Z0 : Config N | ρ < Fsum Z0} ⊆
        {Z0 : Config N | ρ < H.indicator Fsum Z0} := by
      intro Z0 hZ0
      have hFH : Fsum Z0 ≤ H.indicator Fsum Z0 := by
        simp [Set.indicator, hZ0.1]
      exact lt_of_lt_of_le hZ0.2 hFH
    have hmono := measureReal_mono (μ := μ0) hsub
    have hmark := markov_strict_le (μ := μ0) hG1_nn hG1_int hρ
    calc μ0.real (H ∩ {Z0 : Config N | ρ < Fsum Z0})
        ≤ μ0.real {Z0 : Config N | ρ < H.indicator Fsum Z0} := hmono
      _ ≤ (∫ Z0, H.indicator Fsum Z0 ∂μ0) / ρ := hmark
      _ ≤ Rint / ρ := div_le_div_of_nonneg_right hG1_bound hρ.le
  have hBad2 : μ0.real {Z0 : Config N | Ybound < Ynorm Z0} ≤ Yint / Ybound ^ 2 := by
    have hsq_nn : ∀ Z0 : Config N, 0 ≤ Ynorm Z0 ^ 2 := fun Z0 => sq_nonneg _
    have hY2int : Integrable (fun Z0 : Config N => Ynorm Z0 ^ 2) μ0 := by
      simpa [Ynorm] using hYint.1
    have hmark := markov_strict_le (μ := μ0) hsq_nn hY2int (sq_pos_of_pos hY)
    have hsub : {Z0 : Config N | Ybound < Ynorm Z0} ⊆
        {Z0 : Config N | Ybound ^ 2 < Ynorm Z0 ^ 2} := by
      intro Z0 hZ0
      have hy0 : 0 ≤ Ynorm Z0 := norm_nonneg _
      have hprod : 0 < (Ynorm Z0 - Ybound) * (Ynorm Z0 + Ybound) :=
        mul_pos (sub_pos.mpr hZ0) (by linarith)
      have hdiff_eq : Ynorm Z0 ^ 2 - Ybound ^ 2 =
          (Ynorm Z0 - Ybound) * (Ynorm Z0 + Ybound) := by ring
      apply sub_pos.mp
      rw [hdiff_eq]
      exact hprod
    have hmono := measureReal_mono (μ := μ0) hsub
    have hYint' : (∫ Z0 : Config N, Ynorm Z0 ^ 2 ∂μ0) ≤ Yint := by
      simpa [Ynorm] using hYint.2
    calc μ0.real {Z0 : Config N | Ybound < Ynorm Z0}
        ≤ μ0.real {Z0 : Config N | Ybound ^ 2 < Ynorm Z0 ^ 2} := hmono
      _ ≤ (∫ Z0 : Config N, Ynorm Z0 ^ 2 ∂μ0) / Ybound ^ 2 := hmark
      _ ≤ Yint / Ybound ^ 2 := div_le_div_of_nonneg_right hYint' (sq_nonneg _)
  have hsub : H ∩ Goodᶜ ⊆
      (H ∩ {Z0 : Config N | ρ < Fsum Z0}) ∪ {Z0 : Config N | Ybound < Ynorm Z0} := by
    intro Z0 hZ0
    rcases hZ0 with ⟨hZH, hnotGood⟩
    by_cases hF : Fsum Z0 ≤ ρ
    · by_cases hYle : Ynorm Z0 ≤ Ybound
      · exact absurd ⟨hZH, hF, hYle⟩ hnotGood
      · exact Or.inr (lt_of_not_ge hYle)
    · exact Or.inl ⟨hZH, lt_of_not_ge hF⟩
  calc μ0.real (H ∩ Goodᶜ)
      ≤ μ0.real ((H ∩ {Z0 : Config N | ρ < Fsum Z0}) ∪
          {Z0 : Config N | Ybound < Ynorm Z0}) :=
        measureReal_mono hsub
    _ ≤ μ0.real (H ∩ {Z0 : Config N | ρ < Fsum Z0}) +
          μ0.real {Z0 : Config N | Ybound < Ynorm Z0} := measureReal_union_le _ _
    _ ≤ Rint / ρ + Yint / Ybound ^ 2 := add_le_add hBad1 hBad2

/-- On the good comparison event, the quadratic forms of `X` and `Y` differ
by less than `Sval / 3`. -/
lemma mixture_quadraticForm_close_on_goodPath
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hback : GaussianBackwardTestAdjoint D.Φ D)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t τ γ : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} {m : ℕ → ℕ} {C3 C6 : ℝ}
    (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    {atest : Fin l → ℝ → Phase → ℝ}
    (haeY : ∀ᵐ Z0 ∂(initialProductLaw (f 0) N),
      (fun b : Fin l =>
        empiricalField (fun z : Phase => atest b 0 z) Z0) =
        gaussPLVectorY D τ F.φ F.hφ Z0)
    {ρ Ybound Sval MB : ℝ}
    (hρ0 : 0 ≤ ρ) (hY0 : 0 ≤ Ybound) (hS1 : 1 ≤ Sval) (hMB0 : 0 ≤ MB)
    (hBnorm : ‖gaussPLTubeCovMatrix D τ F.φ F.hφ‖ ≤ MB)
    (hsmall : MB * ρ * (2 * Ybound + ρ) < Sval / 3) :
    ∀ᵐ Z0 ∂(initialProductLaw (f 0) N),
      Z0 ∈ {Z0 : Config N |
          pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ) ∧
            (∑ b : Fin l,
              |gaussPLVectorX D.Φ τ (F.φ) (S τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|) ≤ ρ ∧
            ‖WithLp.toLp 2 (gaussPLVectorY D τ F.φ F.hφ Z0)‖ ≤ Ybound} →
      |gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ F.φ F.hφ)
          (gaussPLVectorX D.Φ τ (F.φ) (S τ Z0)) -
        gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ F.φ F.hφ)
          (gaussPLVectorY D τ F.φ F.hφ Z0)| < Sval / 3 := by
  classical
  filter_upwards [haeY] with Z0 hZ0 hgood
  let B := gaussPLTubeCovMatrix D τ F.φ F.hφ
  let x : Fin l → ℝ := gaussPLVectorX D.Φ τ (F.φ) (S τ Z0)
  let y : Fin l → ℝ := gaussPLVectorY D τ F.φ F.hφ Z0
  have hsum_xy : ∑ b : Fin l, |x b - y b| ≤ ρ := by
    have hsum_emp := hgood.2.1
    have hvec : (fun b : Fin l =>
        empiricalField (fun z : Phase => atest b 0 z) Z0) = y := hZ0
    calc ∑ b : Fin l, |x b - y b|
        = ∑ b : Fin l, |x b -
            empiricalField (fun z : Phase => atest b 0 z) Z0| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have := congrFun hvec b
          rw [← this]
      _ ≤ ρ := hsum_emp
  have hy_norm : ‖WithLp.toLp 2 y‖ ≤ Ybound := hgood.2.2
  have hclose := gaussPLQuadraticForm_close (B := B) (MB := MB) hBnorm hMB0
    (x := x) (y := y) (ρ := ρ) (Ybound := Ybound) (S := Sval)
    hρ0 hY0 hS1 hsum_xy hy_norm hsmall
  exact hclose

end

end RieszChaos
