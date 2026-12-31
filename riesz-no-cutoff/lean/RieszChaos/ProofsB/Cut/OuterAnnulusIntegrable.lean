module

public import RieszChaos.ProofsB.Cut.OuterAnnulusLag
public import RieszChaos.ProofsB.IndBDischarge
public import RieszChaos.ProofsB.IndInt

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology RieszChaos.Proofs
open scoped ENNReal

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 670000 in
lemma cut_outer_annulus_primitive_fderiv_le {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h)
    {M M' : ℝ} (hM : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M)
    (hM' : ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase =>
        micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s q.1 q.2) w‖ ≤ C := by
  have hT : 0 < T := hbase.hT
  obtain ⟨Cb, hCb0, hCb⟩ := cut_outer_annulus_fderiv_bounded hα hbase hχ ha har
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hK0 : 0 ≤ M * M' := mul_nonneg ((norm_nonneg _).trans (hM 0 h0 0))
    ((norm_nonneg _).trans (hM' 0 h0 0))
  refine ⟨Cb * (M * M') * h, mul_nonneg (mul_nonneg hCb0 hK0) hh.le, fun s hs w => ?_⟩
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
    fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hbase hχ ha har
  have hfun : (fun q : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s
      q.1 q.2) = (fun q : Phase × Phase => ∫ u in (0 : ℝ)..h,
        mshF T h (bKernel (cut_annulus_pair α χ a r f)) Φ s q u) :=
    funext fun q => mshF_eq_micTri hs q
  rw [hfun]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCb0 hK0) hh.le) fun v => ?_
  rw [mshInt_fderiv_apply hT hframe hh hβc hβd hβpg s w v]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) h, ‖mshDv T h (bKernel (cut_annulus_pair α χ a r f)) Φ s w u v‖
      ≤ Cb * (M * M') * ‖v‖ := by
    intro u hu
    rw [uIoc_of_le hh.le] at hu
    obtain ⟨hu0, huh⟩ := hu
    have ht' : micClamp T (s + u) ∈ profileTimeInterval T := micClamp_mem hT _
    have hs' : micClamp T s ∈ profileTimeInterval T := micClamp_mem hT _
    have hw1 : 0 ≤ 1 - u / h := by
      rw [sub_nonneg, div_le_one hh]; exact huh
    have hw2 : 1 - u / h ≤ 1 := by
      have : 0 ≤ u / h := div_nonneg hu0.le hh.le
      linarith
    set φ : Phase × Phase :=
      (fderiv ℝ (fun z : Phase => Φ (micClamp T (s + u)) (micClamp T s) z) w.1 v.1,
        fderiv ℝ (fun z : Phase => Φ (micClamp T (s + u)) (micClamp T s) z) w.2 v.2) with hφ
    have hφb : ‖φ‖ ≤ M * M' * ‖v‖ := by
      rw [Prod.norm_def]
      apply max_le
      · exact (ind_Phi_fderiv_apply_le hframe hM hM' ht' hs' w.1 v.1).trans
          (mul_le_mul_of_nonneg_left (by
            have := norm_fst_le v; linarith [norm_nonneg v.1]) hK0)
      · exact (ind_Phi_fderiv_apply_le hframe hM hM' ht' hs' w.2 v.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le v) hK0)
    have hD := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f)
        (micClamp T (s + u)) q.1 q.2)
        (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2))
      φ)
    have hDn := hCb _ ht'
      (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2)
    unfold mshDv
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw1]
    calc (1 - u / h) * ‖fderiv ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f)
          (micClamp T (s + u)) q.1 q.2)
          (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2) φ‖
        ≤ 1 * (Cb * (M * M' * ‖v‖)) := by
          apply mul_le_mul hw2 _ (norm_nonneg _) zero_le_one
          exact hD.trans (mul_le_mul hDn hφb (norm_nonneg _) hCb0)
      _ = Cb * (M * M') * ‖v‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun u => mshDv T h (bKernel (cut_annulus_pair α χ a r f)) Φ s w u v)
    (C := Cb * (M * M') * ‖v‖) hpt
  rw [sub_zero, abs_of_pos hh] at hint
  calc _ ≤ Cb * (M * M') * ‖v‖ * h := hint
    _ = Cb * (M * M') * h * ‖v‖ := by ring


lemma cut_outer_annulus_drift_bound {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase,
      |micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ s z z'| ≤ 2 * C := by
  have hT : 0 < T := hbase.hT
  obtain ⟨C, hC0, hC⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  refine ⟨C, hC0, fun z z' => ?_⟩
  have hX : |∫ u in (0 : ℝ)..h, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| ≤ C * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
      (C := C) (f := fun u => bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      (fun u _ => by
        rw [Real.norm_eq_abs]
        exact hC _ (micClamp_mem hT _) _ _)
    rw [sub_zero, abs_of_pos hh, Real.norm_eq_abs] at this
    exact this
  have hβs : |bKernel (cut_annulus_pair α χ a r f) s z z'| ≤ C := hC s hs z z'
  unfold micTriDrift
  have hh' : 0 < h⁻¹ := inv_pos.mpr hh
  calc |h⁻¹ * (∫ u in (0 : ℝ)..h, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')) -
        bKernel (cut_annulus_pair α χ a r f) s z z'|
      ≤ |h⁻¹ * (∫ u in (0 : ℝ)..h, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))| +
        |bKernel (cut_annulus_pair α χ a r f) s z z'| := abs_sub _ _
    _ = h⁻¹ * |∫ u in (0 : ℝ)..h, bKernel (cut_annulus_pair α χ a r f) (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| +
        |bKernel (cut_annulus_pair α χ a r f) s z z'| := by
          rw [abs_mul, abs_of_pos hh']
    _ ≤ h⁻¹ * (C * h) + C :=
          add_le_add (mul_le_mul_of_nonneg_left hX hh'.le) hβs
    _ = 2 * C := by field_simp; ring


set_option maxHeartbeats 740000 in
theorem cut_outer_annulus_transport_integrable {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval T)
    (hM' : ∃ M' : ℝ, ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M')
    (hKi : ∀ i k : Fin N, i ≠ k →
      Integrable (fun Z : Config N => ‖rieszKernel α (position (Z i) - position (Z k))‖)
        (productLaw f s N))
    (Q : ℝ → Phase → Phase → ℝ)
    (hQ : Integrable (fun Z : Config N => pairKernelAverage (Q s) Z) (productLaw f s N)) :
    Integrable (fun Z : Config N =>
      particleTransportDerivative T S (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z
        + pairKernelAverage (Q s) Z) (productLaw f s N) := by
  have hT : 0 < T := hbase.hT
  obtain ⟨M', hM'⟩ := hM'
  obtain ⟨M, hM0, hM⟩ := rk_flow_fderiv_bound hbase hframe
  obtain ⟨CD, hCD0, hCD⟩ := cut_outer_annulus_primitive_fderiv_le hα hbase hframe hχ ha har hh hM hM'
  obtain ⟨CB, hCB0, hCB⟩ := cut_outer_annulus_drift_bound hα hbase hχ ha har hh hs
  obtain ⟨B, hB0, hB⟩ := hbase.field_boundedLipschitz.bounded
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
    fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hbase hχ ha har
  have hGd : Differentiable ℝ (fun q : Phase × Phase =>
      micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s q.1 q.2) :=
    fun w => msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hs w
  haveI hpl : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs)
  have hdrC : Continuous (fun q : Phase × Phase =>
      micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ s q.1 q.2) :=
    ind_slice_continuous (G := fun w : ℝ × Phase × Phase =>
      micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ w.1 w.2.1 w.2.2)
      (msh_micTriDrift_continuousOn hT hframe hβc) hs
  have hFc : ∀ i j : Fin N, Continuous (fun Z : Config N =>
      fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s
        q.1 q.2) (Z i, Z j)) := by
    intro i j
    have hsl : Continuous (fun q : Phase × Phase =>
        fderiv ℝ (fun q' : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s
          q'.1 q'.2) q) :=
      ind_slice_continuous (G := fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q' : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ
          w.1 q'.1 q'.2) w.2) (msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg) hs
    have hpair : Continuous (fun Z : Config N => ((Z i, Z j) : Phase × Phase)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact hsl.comp hpair
  have hΔm : ∀ i : Fin N, Measurable (fun Z : Config N =>
      rieszAcceleration α Z i - rieszField α f s (position (Z i))) :=
    fun i => ind_force_measurable hα hbase hs i
  have hmeasF : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j) := by
    intro i j
    have hfun : (fun Z : Config N => micForcePair α f (micTriKernel T h
        (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j) = fun Z : Config N =>
        fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s
          q.1 q.2) (Z i, Z j) ((0, rieszAcceleration α Z i - rieszField α f s (position (Z i))), 0)
        + fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s
          q.1 q.2) (Z i, Z j) ((0 : Phase), (0, rieszAcceleration α Z j - rieszField α f s
            (position (Z j)))) :=
      funext fun Z => ind_micForcePair_eq α f _ s Z i j hGd
    rw [hfun]
    have v1 : Measurable (fun Z : Config N =>
        (((0 : Pos), rieszAcceleration α Z i - rieszField α f s (position (Z i))), (0 : Phase))) :=
      ((measurable_const.prodMk (hΔm i))).prodMk measurable_const
    have v2 : Measurable (fun Z : Config N =>
        ((0 : Phase), ((0 : Pos), rieszAcceleration α Z j - rieszField α f s (position (Z j))))) :=
      measurable_const.prodMk ((measurable_const.prodMk (hΔm j)))
    exact (ind_clm_apply_measurable (hFc i j).measurable v1).add
      (ind_clm_apply_measurable (hFc i j).measurable v2)
  have hΔint : ∀ i : Fin N, Integrable (fun Z : Config N =>
      ‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖) (productLaw f s N) := by
    intro i
    have hsum : Integrable (fun Z : Config N => ∑ k ∈ Finset.univ.erase i,
        ‖rieszKernel α (position (Z i) - position (Z k))‖) (productLaw f s N) :=
      integrable_finsetSum _ (fun k hk => hKi i k (Finset.ne_of_mem_erase hk).symm)
    refine Integrable.mono' ((hsum.const_mul ((N : ℝ)⁻¹)).add (integrable_const B))
      (hΔm i).norm.aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have ha : ‖rieszAcceleration α Z i‖ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        ‖rieszKernel α (position (Z i) - position (Z k))‖ := by
      unfold rieszAcceleration
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
    calc ‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖
        ≤ ‖rieszAcceleration α Z i‖ + ‖rieszField α f s (position (Z i))‖ := norm_sub_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
            ‖rieszKernel α (position (Z i) - position (Z k))‖ + B :=
          add_le_add ha (hB s hs (Z i))
  have hFint : ∀ i j : Fin N, Integrable (fun Z : Config N =>
      if i < j then micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j
        else 0) (productLaw f s N) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true]
      refine Integrable.mono' (((hΔint i).add (hΔint j)).const_mul CD)
        (hmeasF i j).aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
      exact ind_micForcePair_bound α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z
        i j hGd (hCD s hs)
    · simp only [hij, if_false]
      exact integrable_zero _ _ _
  have hsumF : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j
        else 0)) (productLaw f s N) :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hFint i j))).const_mul _
  have hdr : Integrable (fun Z : Config N =>
      pairKernelAverage (micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z)
      (productLaw f s N) :=
    ind_pairAvg_integrable _ hdrC (by linarith) (fun z z' => hCB z z')
  have hg := (hdr.add hsumF).add hQ
  have hfs : Measurable (f s) := (hbase.schwartz.contDiff s hs).continuous.measurable
  have hnull : productLaw f s N (collisionSet N) = 0 := productMeasure_collisionSet_eq_zero hfs N
  have hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ
    by_contra h
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)
  refine hg.congr ?_
  filter_upwards [hae] with Z hZ
  simp only [Pi.add_apply]
  rw [ind_transport_clamp_eq hs Z, (cut_outer_annulus_lag hα hbase hframe hh χ hχ a r ha har hS).2 hs hZ]


/-- The full-annulus correction is integrable with its exact transport
derivative before clipping. -/
theorem cut_outer_annulus_microIntegrable {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r)
    (hh : 0 < h) (hs : s ∈ profileTimeInterval T) :
    MicroIntegrable T f S (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ)
      (bKernel (cut_annulus_pair α χ a r f)) s := by
  let β := bKernel (cut_annulus_pair α χ a r f)
  haveI : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs)
  obtain ⟨C,hC0,hC⟩ := cut_outer_annulus_bounded hα hbase hχ ha har
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  refine ⟨msh_mshPClamp_integrable (N := N) hbase hframe hh hβc hC0 hC hs,?_⟩
  obtain ⟨M,_,HM⟩ := indb_flow_back_fderiv_bound hbase hframe
  have hβd : Differentiable ℝ (Function.uncurry (β s)) := fun q =>
    (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har hs q).differentiableAt
  exact cut_outer_annulus_transport_integrable hα hbase hframe hS hχ ha har hh hs ⟨M,HM⟩
    (fun i j hij => indb_hKi hα.one_lt hα.lt_three hbase hframe hs i j hij)
    β (ind_pairAvg_integrable _ hβd.continuous hC0 (hC s hs))

end RieszChaos.ProofsB
