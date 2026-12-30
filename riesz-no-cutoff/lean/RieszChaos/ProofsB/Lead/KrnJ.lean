module

public import RieszChaos.ProofsB.Lead.FamDefs
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.TimeIntegratedKernelLayer
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.E3.RowBound
public import RieszChaos.Setting.LinearisedNodes

/-! # The symmetrised time-integrated generator `J_t` (Theorem 2)

For `D : ExactCoulombSetup σ T0 χ f`, `N ≥ 1` and `t ∈ softTimeInterval T0`, the
kernel `j t (z,z') = ∫_0^t bSourceKernel (r,z,z') dr` represents
`famJ (Td N) t = famK + famK†`, lies in `L²(μ × μ)` for `μ = vlasovMeasure f 0`,
and `famJ (Td N) t` is Hilbert–Schmidt. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProduct

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- For `0 < σ` and `N ≥ 1`, the cutoff scale `N^{-σ}` is at most one. -/
theorem krn_softCutoffScale_le_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    softCutoffScale σ N ≤ 1 := by
  by_cases h1 : N = 1
  · subst h1
    simp [softCutoffScale]
  · exact (softCutoffScale_lt_one hσ (by omega)).le

/-- The transposed kernel of a Hilbert–Schmidt kernel is Hilbert–Schmidt. -/
theorem krn_transposed_isHilbertSchmidtKernel {μ : Measure Phase} [SFinite μ]
    {G : Phase → Phase → ℝ} (h : IsHilbertSchmidtKernel μ G) :
    IsHilbertSchmidtKernel μ (transposedKernel G) :=
  h.comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))

/-- Abstract form of Theorem 2: the time-integrated kernel family `K` with the
Schur, continuity and bound hypotheses gives the representation of
`famJ T t` by the symmetrised kernel `jk`. -/
theorem krn_J_abstract {T0 : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ℝ → Phase → Phase → ℝ} {CK t : ℝ}
    {jk : Phase → Phase → ℝ}
    (h0T : 0 ≤ t) (htT : t ≤ T0)
    (hcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))))
    (hKb : ∀ r ∈ softTimeInterval T0, ∀ z z' : Phase, |K r z z'| ≤ CK)
    (hTcont : ContinuousOn T (Set.Icc 0 t))
    (hrepIcc : ∀ r ∈ Set.Icc (0 : ℝ) t, RepresentsIntegralOperator (K r) (T r))
    (hschur : ∀ r ∈ Set.Icc (0 : ℝ) t, IsSchurKernel μ (K r))
    (hjk : ∀ z z' : Phase, jk z z' = ∫ r in (0 : ℝ)..t, (K r z z' + K r z' z)) :
    RepresentsIntegralOperator jk (famJ T t) ∧
    MemLp (Function.uncurry jk) 2 (μ.prod μ) ∧ IsHilbertSchmidt (famJ T t) := by
  have hIcc' : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T0 := fun r hr => ⟨hr.1, hr.2.trans htT⟩
  have hIoc' : Set.uIoc (0 : ℝ) t ⊆ softTimeInterval T0 :=
    uIoc_subset_softTimeInterval le_rfl htT h0T
  have hIcc : Set.uIcc (0 : ℝ) t ⊆ softTimeInterval T0 := by
    rw [Set.uIcc_of_le h0T]
    exact hIcc'
  have hvolfin : volume (Set.uIoc (0 : ℝ) t) ≠ ⊤ := by
    rw [Set.uIoc_of_le h0T, Real.volume_Ioc]
    simp
  haveI hSfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
    isFiniteMeasure_restrict.2 hvolfin
  -- joint measurability and integrability
  have hKmeas : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (μ.prod μ)) :=
    aeStronglyMeasurable_soft_interval_prod (T0 := T0) (ρ := μ.prod μ) hcont le_rfl htT h0T
  have hjoint : ∀ f' g' : Lp ℝ 2 μ,
      Integrable (fun q : ℝ × (Phase × Phase) =>
        K q.1 q.2.1 q.2.2 * (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (μ.prod μ)) := by
    intro f' g'
    have hf_p : AEStronglyMeasurable (fun p : Phase × Phase => (f' : Phase → ℝ) p.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable f').comp_snd
    have hg_p : AEStronglyMeasurable (fun p : Phase × Phase => (g' : Phase → ℝ) p.1) (μ.prod μ) :=
      (Lp.aestronglyMeasurable g').comp_fst
    have hf_lift : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => (f' : Phase → ℝ) q.2.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (μ.prod μ)) :=
      hf_p.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.uIoc (0 : ℝ) t))
          (ν := μ.prod μ))
    have hg_lift : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => (g' : Phase → ℝ) q.2.1)
        ((volume.restrict (Set.uIoc (0 : ℝ) t)).prod (μ.prod μ)) :=
      hg_p.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.uIoc (0 : ℝ) t))
          (ν := μ.prod μ))
    have hFmeas := (hKmeas.mul hf_lift).mul hg_lift
    have hf_int : Integrable (fun z : Phase => |(f' : Phase → ℝ) z|) μ :=
      ((Lp.memLp f').integrable one_le_two).abs
    have hg_int : Integrable (fun z : Phase => |(g' : Phase → ℝ) z|) μ :=
      ((Lp.memLp g').integrable one_le_two).abs
    have hfg_int : Integrable
        (fun p : Phase × Phase => |(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) (μ.prod μ) :=
      hg_int.mul_prod hf_int
    have hg0_int : Integrable
        (fun p : Phase × Phase => CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|))
        (μ.prod μ) :=
      hfg_int.const_mul CK
    have hpoint : ∀ r ∈ Set.uIoc (0 : ℝ) t, ∀ p : Phase × Phase,
        |K r p.1 p.2 * (f' : Phase → ℝ) p.2 * (g' : Phase → ℝ) p.1| ≤
          CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) := by
      intro r hr p
      have hK' := hKb r (hIoc' hr) p.1 p.2
      rw [abs_mul, abs_mul]
      calc |K r p.1 p.2| * |(f' : Phase → ℝ) p.2| * |(g' : Phase → ℝ) p.1|
          = |K r p.1 p.2| * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) := by ring
        _ ≤ CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) :=
            mul_le_mul_of_nonneg_right hK' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact integrable_timeRestrict_prod_of_bound measurableSet_uIoc hFmeas hg0_int hpoint
  -- the time-integrated kernel: measurable, bounded, hence Hilbert–Schmidt
  have hKmeasJ : AEStronglyMeasurable (Function.uncurry (timeIntegratedKernel K 0 t))
      (μ.prod μ) :=
    aeStronglyMeasurable_timeIntegratedKernel K (μ := μ) h0T hKmeas
  have hGb : ∀ z z' : Phase, ‖timeIntegratedKernel K 0 t z z'‖ ≤ CK * |t - 0| := by
    intro z z'
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
      rw [Real.norm_eq_abs]
      exact hKb r (hIoc' hr) z z')
  have hKMem : MemLp (Function.uncurry (timeIntegratedKernel K 0 t)) 2 (μ.prod μ) :=
    MemLp.of_bound hKmeasJ (CK * |t - 0|) (ae_of_all _ fun p => hGb p.1 p.2)
  have hKint : IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 t) := hKMem
  -- representation of the time-integrated operator and of its adjoint
  have hRep : RepresentsIntegralOperator (timeIntegratedKernel K 0 t)
      (∫ s in (0 : ℝ)..t, T s) :=
    representsIntegralOperator_intervalIntegral_of_schur (μ := μ) (K := K) (T := T)
      h0T hTcont hrepIcc hschur hjoint hKint
  have hAd : RepresentsIntegralOperator (transposedKernel (timeIntegratedKernel K 0 t))
      ((∫ s in (0 : ℝ)..t, T s)†) :=
    representsIntegralOperator_adjoint_of_hilbertSchmidt hKint hRep
  have hKT : IsHilbertSchmidtKernel μ (transposedKernel (timeIntegratedKernel K 0 t)) :=
    krn_transposed_isHilbertSchmidtKernel hKint
  have hSumJ : RepresentsIntegralOperator
      (fun x y => timeIntegratedKernel K 0 t x y + transposedKernel (timeIntegratedKernel K 0 t) x y)
      (famJ T t) :=
    krn_represents_add hKint hKT hRep hAd
  -- pointwise identification of the kernel `jk`
  have hcontR : ∀ z z' : Phase, ContinuousOn (fun r => K r z z') (Set.uIcc (0 : ℝ) t) := by
    intro z z'
    have hmap : Set.MapsTo (fun r : ℝ => (r, (z, z'))) (Set.uIcc (0 : ℝ) t)
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun r hr => ⟨hIcc hr, Set.mem_univ _⟩
    exact hcont.comp (Continuous.prodMk continuous_id continuous_const).continuousOn hmap
  have hjeq : jk = fun x y => timeIntegratedKernel K 0 t x y +
      transposedKernel (timeIntegratedKernel K 0 t) x y := by
    funext z z'
    have hsplit := intervalIntegral.integral_add
      ((hcontR z z').intervalIntegrable (μ := volume))
      ((hcontR z' z).intervalIntegrable (μ := volume))
    rw [hjk z z']
    exact hsplit
  have hJMem : MemLp (Function.uncurry jk) 2 (μ.prod μ) := by
    rw [hjeq]
    exact MemLp.add hKMem hKT
  have hJrep : RepresentsIntegralOperator jk (famJ T t) := by
    rw [hjeq]
    exact hSumJ
  exact ⟨hJrep, hJMem, isHilbertSchmidt_of_representsIntegralOperator_proof hJMem hJrep⟩

/-- **Theorem 2.** The symmetrised time-integrated regularised generator
`j t(z,z') = ∫_0^t bSourceKernel` represents `famJ (Td N) t`, lies in `L²(μ × μ)`,
and `famJ (Td N) t` is Hilbert–Schmidt. -/
theorem krn_J_rep {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    RepresentsIntegralOperator
        (fun z z' => ∫ r in (0 : ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r z z')
        (famJ (D.ops.Td N) t) ∧
    MemLp (Function.uncurry
        (fun z z' => ∫ r in (0 : ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r z z'))
      2 ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ∧
    IsHilbertSchmidt (famJ (D.ops.Td N) t) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hT0 : 0 < T0 := D.base.hT0
  have hσ : 0 < σ := D.base.hσ0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hd1 : softCutoffScale σ N ≤ 1 := krn_softCutoffScale_le_one hσ hN
  have hf := D.base.limiting
  have hΦ := ec_frameFields D
  have hχ := D.base.cutoff
  have h0T : (0 : ℝ) ≤ t := ht.1
  have htT : t ≤ T0 := ht.2
  have hIcc' : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T0 := fun r hr => ⟨hr.1, hr.2.trans htT⟩
  obtain ⟨C₁, _hC₁0, hC₁⟩ := M6.m4_Kx_bound D.base.limiting hΦ hT0 hχ
  have hcont : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ
        q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    regPulled_continuousOn_joint hf hΦ hT0 hχ hd0
  have hKb : ∀ r ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r z z'| ≤
        C₁ / (softCutoffScale σ N) ^ 2 :=
    fun r hr z z' => hC₁ (softCutoffScale σ N) hd0 hd1 r hr z z'
  have hTcont : ContinuousOn (D.ops.Td N) (Set.Icc 0 t) :=
    (m14_regTR_continuousOn (TR := D.ops.Td N) hf hΦ hT0 hχ hd0 (D.ops.Td_rep N)).mono hIcc'
  have hrepIcc : ∀ r ∈ Set.Icc (0 : ℝ) t,
      RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r)
        (D.ops.Td N r) :=
    fun r hr => D.ops.Td_rep N r (hIcc' hr)
  have hschur : ∀ r ∈ Set.Icc (0 : ℝ) t,
      IsSchurKernel (vlasovMeasure f 0)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r) :=
    fun r hr => soft_regPulled_isSchurKernel hf hΦ hT0 hχ hd0 (hIcc' hr)
  exact krn_J_abstract (μ := vlasovMeasure f 0) (T := D.ops.Td N)
    (K := fun r => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r)
    (CK := C₁ / (softCutoffScale σ N) ^ 2)
    (jk := fun z z' => ∫ r in (0 : ℝ)..t, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f D.Φ r z z')
    h0T htT hcont hKb hTcont hrepIcc hschur (fun z z' => rfl)

end RieszChaos.ProofsB
