module

public import RieszChaos.ProofsB.EcWDiscMeas
public import RieszChaos.ProofsB.EcWPath

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Continuity of the time slice `z ↦ f s z` of a soft profile on `softTimeInterval T0`. -/
lemma ecw_slice_cont {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) : Continuous (fun z : Phase => f s z) := by
  have hfj : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) := hf.regularity.joint_contDiff.continuousOn
  exact hfj.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨hs, mem_univ _⟩)

/-- Phase integral against the Vlasov density as a Lebesgue integral with weight `f s`. -/
lemma ecw_vl_integral {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (g : Phase → ℝ) :
    ∫ w, g w ∂(vlasovMeasure f s) = ∫ w, (ENNReal.ofReal (f s w)).toReal * g w := by
  have hm : Measurable (fun w : Phase => ENNReal.ofReal (f s w)) :=
    (ecw_slice_cont hf hs).measurable.ennreal_ofReal
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
    (ae_of_all _ fun w => ENNReal.ofReal_lt_top) g]
  simp only [smul_eq_mul]

/-- On `[0,t]` the discarded quadratic kernel is the Lebesgue form `ecwI1 + ecwI2`. -/
lemma ecw_disc_eq_I {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hf : SoftProfileCoulomb T0 f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) (htT0 : t ≤ T0) (z z' : Phase) :
    exactCoulombBackwardDiscardedQuadraticKernel D N s t z z' =
      ecwI1 D N t (s, z, z') + ecwI2 D N t (s, z, z') := by
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans htT0⟩
  rw [ecw_discKernel_eq, ecw_vl_integral hf hsT0, ecw_vl_integral hf hsT0]
  unfold ecwI1 ecwI2 ecwG1 ecwG2 ecwDens
  simp only [ecwCl_eq hs]

/-- Uniform pair-average bound. -/
lemma ecw_pairAvg_bound {N : ℕ} (hN : 1 ≤ N) (P : Phase → Phase → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ z z' : Phase, |P z z'| ≤ C) (Z : Config N) :
    |pairKernelAverage P Z| ≤ (N : ℝ) * C := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ i j : Fin N, |(if i < j then P (Z i) (Z j) else 0)| ≤ C := fun i j => by
    split_ifs
    · exact hP _ _
    · simpa using hC
  have h2 : ∀ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤ (N : ℝ) * C :=
    fun i => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => hterm i j).trans (by simp))
  have h3 : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ) * ((N : ℝ) * C) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans (by simp))
  unfold pairKernelAverage
  rw [abs_mul, abs_inv, abs_of_pos hNpos]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * C)) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hNpos.le)
    _ = (N : ℝ) * C := by field_simp

/-- Measurability in `s` of the pair average of the Lebesgue form along a continuous path. -/
lemma ecw_pairI_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htT0 : t ≤ T0)
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    {Zc : ℝ → Config N} (hZc : Continuous Zc) :
    Measurable (fun s : ℝ => pairKernelAverage
      (fun z z' : Phase => ecwI1 D N t (s, z, z') + ecwI2 D N t (s, z, z')) (Zc s)) := by
  obtain ⟨h1, h2⟩ := ecw_I_meas D N ht0 htT0 hf hχ hT0 (show 0 < N by omega)
  have hq : ∀ i j : Fin N, Measurable (fun s : ℝ => ((s, (Zc s i, Zc s j)) : ℝ × Phase × Phase)) :=
    fun i j => measurable_id.prodMk
      (((continuous_apply i).comp hZc).measurable.prodMk ((continuous_apply j).comp hZc).measurable)
  unfold pairKernelAverage
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact (h1.comp (hq i j)).add (h2.comp (hq i j))
  · simp only [if_neg hij]
    exact measurable_const

/-- On `[0,t]` the pair averages of the two forms agree. -/
lemma ecw_pair_disc_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hf : SoftProfileCoulomb T0 f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) (htT0 : t ≤ T0) (Z : Config N) :
    pairKernelAverage (fun z z' : Phase => ecwI1 D N t (s, z, z') + ecwI2 D N t (s, z, z')) Z =
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z := by
  congr 1
  funext z z'
  exact (ecw_disc_eq_I D hf hs htT0 z z').symm

set_option maxHeartbeats 800000 in
/-- Interval integrability on `[0,t]` of the discarded quadratic pair average along a
collision-free path, for each terminal time `t ∈ (0,T]`. -/
theorem ecw_discPair_intInt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hf : SoftProfileCoulomb T0 f) (hχ : SmoothCutoff χ) (hT0 : 0 < T0)
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow 2 S) {Z0 : Config N}
    (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) (S s Z0))
      volume 0 t := by
  have htT0 : t ≤ T0 := ht.2.trans hT
  have ht0 : 0 ≤ t := ht.1.le
  have htS : t ∈ softTimeInterval T0 := ⟨ht0, htT0⟩
  obtain ⟨C, hC⟩ := ecw_discKernel_bound D hN htS
  have hpath : Continuous (fun u : ℝ => S u Z0) := ect_traj_continuous hS hZ0
  have hG := ecw_pairI_meas D hN ht0 htT0 hf hχ hT0 hpath
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  refine IntegrableOn.congr_fun (f := fun s : ℝ => pairKernelAverage
      (fun z z' : Phase => ecwI1 D N t (s, z, z') + ecwI2 D N t (s, z, z')) (S s Z0))
    ?_ ?_ measurableSet_Ioc
  · apply IntegrableOn.of_bound (C := (N : ℝ) * max C 0) measure_Ioc_lt_top
    · exact hG.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1.le, hs.2.trans htT0⟩
      have hb := ecw_pairAvg_bound hN (exactCoulombBackwardDiscardedQuadraticKernel D N s t)
        (le_max_right C 0) (fun z z' => (hC s hsT0 z z').trans (le_max_left _ _)) (S s Z0)
      have hsc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, ecw_pair_disc_eq D hf hsc htT0]
      exact hb
  · intro s hs
    exact ecw_pair_disc_eq D hf ⟨hs.1.le, hs.2⟩ htT0 (S s Z0)

end RieszChaos.ProofsB
