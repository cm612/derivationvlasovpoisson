module
public import RieszChaos.ProofsB.InfoData.AffinityPathBudget
public import RieszChaos.ProofsB.InfoData.AffinityFTC
public import RieszChaos.ProofsB.InfoData.AffinityReduction

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Finset
open scoped ENNReal Topology

/-- Measurability of the Newton flow in both variables after changing it
only on the null initial collision set. -/
theorem w1_flowMod_joint_measurable {N : ℕ} {S : ℝ→Config N→Config N}
    (hS : IsRieszParticleFlow 2 S) :
    Measurable (fun p : ℝ×Config N=>collisionFreeFlowModification S p.1 p.2) := by
  change Measurable (Function.uncurry (collisionFreeFlowModification S))
  apply measurable_uncurry_of_continuous_of_measurable
  · intro Z
    by_cases hZ : Z∈collisionSet N
    · have he : (fun s=>collisionFreeFlowModification S s Z)=fun _=>Z := by
        funext s
        exact collisionFreeFlowModification_of_mem S s hZ
      rw [he]
      exact continuous_const
    · have he : (fun s=>collisionFreeFlowModification S s Z)=fun s=>S s Z := by
        funext s
        exact collisionFreeFlowModification_agree S s hZ
      rw [he]
      have hd : Differentiable ℝ (fun s=>S s Z) := fun s=>
        (hS.deriv s Z ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ)).differentiableAt
      exact hd.continuous
  · intro s
    exact measurable_collisionFreeFlowModification S s (hS.measurable s)

/-- The real force budget is continuous along a genuinely noncolliding
trajectory, even when it is not globally continuous on configurations. -/
theorem w1_forceBudget_path_continuous {N : ℕ} {S : ℝ→Config N→Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z) :
    Continuous (fun t=>w1_forceBudget N (S t Z)) := by
  have hd : Differentiable ℝ (fun t=>S t Z) := fun t=>(hS.deriv t Z hZ).differentiableAt
  have hf := hd.continuous
  unfold w1_forceBudget
  simp_rw [w1_coulomb_norm]
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j hj
  apply Continuous.rpow_const
  · exact ((continuous_fst.comp ((continuous_apply i).comp hf)).sub
      (continuous_fst.comp ((continuous_apply j).comp hf))).norm
  · intro t
    left
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (hS.preserves_collisionFree t Z hZ i j (Ne.symm (Finset.mem_erase.mp hj).1)))

/-- Closed-stripe L¹ transport estimate for the true reference product.
The collision-free pullback, relative-rate estimate and product moment
are all unconditional and use the same reference law. -/
theorem w1_fixed_affinity_transport {T : ℝ} (x : FixedDatumRaw) (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) : W1AffinityTransportL1 T x choice := by
  obtain ⟨C,hC,hpath⟩ := w1_fixedQ_product_path_budget hx
  obtain ⟨B,hB,hrow⟩ := w1_forceBudget_reference hx
  refine ⟨C*B,by positivity,?_⟩
  intro N hN t u ht hu
  let S := fixedDatumFlows x N
  let S' := collisionFreeFlowModification S
  let μ := (volume : Measure (Config N))
  haveI : SigmaFinite μ := sigmaFinite_volume_config N
  let f := fixedDatumProfile x
  let Q := fun s Z=>productDensity (fixedQ choice f N s) (S s Z)
  let D := fun p : ℝ×Config N=>ENNReal.ofReal
    (C*productDensity (w1_clampedQ T choice f N p.1) (S' p.1 p.2)*w1_forceBudget N (S' p.1 p.2))
  have hcontQ := w1_clampedQ_continuous hx choice N
  have hS' : IsRieszParticleFlow 2 S' := collisionFreeFlowModification_isRieszParticleFlow (hx.flows N)
  have hmS : Measurable (fun p : ℝ×Config N=>S' p.1 p.2) := w1_flowMod_joint_measurable (hx.flows N)
  have hDm : Measurable D := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (Finset.measurable_prod _ fun i _=>hcontQ.measurable.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp hmS)))).mul
      ((w1_forceBudget_measurable N).comp hmS))
  have hq (s : ℝ) (hs : s∈fixedTimeInterval T) : Measurable (fixedQ choice f N s) := by
    rw [←w1_clampedQ_eq choice f N hs]
    exact hcontQ.measurable.comp (measurable_const.prodMk measurable_id)
  have hqn (s : ℝ) (hs : s∈fixedTimeInterval T) : ∀ z,0≤fixedQ choice f N s z :=
    fun z=>(w1_fixedQ_positive hx choice hN hs z).le
  have hQi (s : ℝ) (hs : s∈fixedTimeInterval T) : Integrable (Q s) μ := by
    let G := fun Z : Config N=>productDensity (fixedQ choice f N s) Z
    have hm : Measurable G := Finset.measurable_prod _ fun i _=>(hq s hs).comp (measurable_pi_apply i)
    have hn : ∀ Z,0≤G Z := productDensity_nonneg (hqn s hs)
    haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (G Z))) := by
      rw [←initialProductLaw_eq_withDensity_productDensity (hq s hs) (hqn s hs)]
      exact hx.toFixedDatumCore.referenceLaw_isProbability choice N hs
    exact ((hx.flows N).volume_preserving_global s).integrable_comp_of_integrable
      (w1_affinity_density_mass μ G hm hn).1
  have hDrow (s : ℝ) (hs : s∈fixedTimeInterval T) :
      ∫⁻ Z,D (s,Z) ∂μ≤ENNReal.ofReal ((C*B)*(N:ℝ)) := by
    let q := fixedQ choice f N s
    let G := fun Z : Config N=>ENNReal.ofReal (C*productDensity q Z*w1_forceBudget N Z)
    have hP : Measurable (fun Z : Config N=>productDensity q Z) :=
      Finset.measurable_prod _ fun i _=>(hq s hs).comp (measurable_pi_apply i)
    have hG : Measurable G := ENNReal.measurable_ofReal.comp
      ((measurable_const.mul hP).mul (w1_forceBudget_measurable N))
    have he : (fun Z=>D (s,Z))=fun Z=>G (S' s Z) := by
      funext Z
      unfold D G q
      rw [w1_clampedQ_eq choice f N hs]
    rw [he,(hS'.volume_preserving_global s).lintegral_comp hG]
    have hsplit (Z : Config N) : G Z=ENNReal.ofReal C*
        (ENNReal.ofReal (productDensity q Z)*ENNReal.ofReal (w1_forceBudget N Z)) := by
      unfold G
      rw [ENNReal.ofReal_mul (mul_nonneg hC (productDensity_nonneg (hqn s hs) Z)),
        ENNReal.ofReal_mul hC,mul_assoc]
    simp_rw [hsplit]
    have hprod : Measurable (fun Z : Config N=>ENNReal.ofReal (productDensity q Z)*
        ENNReal.ofReal (w1_forceBudget N Z)) :=
      (ENNReal.measurable_ofReal.comp hP).mul (ENNReal.measurable_ofReal.comp (w1_forceBudget_measurable N))
    rw [lintegral_const_mul _ hprod]
    have hμ : fixedReferenceLaw choice f N s=μ.withDensity (fun Z=>ENNReal.ofReal (productDensity q Z)) :=
      initialProductLaw_eq_withDensity_productDensity (hq s hs) (hqn s hs)
    have hP' : Measurable (fun Z : Config N=>ENNReal.ofReal (productDensity q Z)) := ENNReal.measurable_ofReal.comp hP
    have hF' : Measurable (fun Z : Config N=>ENNReal.ofReal (w1_forceBudget N Z)) :=
      ENNReal.measurable_ofReal.comp (w1_forceBudget_measurable N)
    have H := hrow choice N s hN hs
    change ∫⁻ Z : Config N,ENNReal.ofReal (w1_forceBudget N Z) ∂fixedReferenceLaw choice f N s≤_ at H
    rw [hμ,lintegral_withDensity_eq_lintegral_mul _ hP' hF'] at H
    refine (mul_le_mul_of_nonneg_left H bot_le).trans_eq ?_
    rw [←ENNReal.ofReal_mul hC]
    congr 1
    ring
  have hpoint (a b : ℝ) (ha : a∈fixedTimeInterval T) (hb : b∈fixedTimeInterval T) (hab : a≤b) :
      ∀ᵐ Z ∂μ,ENNReal.ofReal |Q b Z-Q a Z|≤∫⁻ s in Icc a b,D (s,Z) := by
    filter_upwards [compl_mem_ae_iff.2 (volume_collisionSet_eq_zero N)] with Z hZ
    have hz := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    have hSd : Differentiable ℝ (fun s=>S s Z) := fun s=>((hx.flows N).deriv s Z hz).differentiableAt
    have hSc := hSd.continuous
    let F := fun s=>productDensity (w1_clampedQ T choice f N s) (S s Z)
    have hFc : Continuous F := continuous_finsetProd _ fun i _=>hcontQ.comp
      (continuous_id.prodMk ((continuous_apply i).comp hSc))
    let G := fun s=>C*F s*w1_forceBudget N (S s Z)
    have hGc : Continuous G := (continuous_const.mul hFc).mul (w1_forceBudget_path_continuous (hx.flows N) hz)
    have htime (s : ℝ) (hs : s∈Icc a b) : s∈fixedTimeInterval T := ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩
    have hFF : EqOn F (fun s=>Q s Z) (Icc a b) := by
      intro s hs
      unfold F Q
      rw [w1_clampedQ_eq choice f N (htime s hs)]
    have hGd (s : ℝ) (hs : s∈Icc a b) : D (s,Z)=ENNReal.ofReal (G s) := by
      unfold D G F
      change ENNReal.ofReal (C*productDensity (w1_clampedQ T choice f N s) (S' s Z)*w1_forceBudget N (S' s Z))=_
      have hh : S' s Z=S s Z := collisionFreeFlowModification_agree S s hZ
      rw [hh]
    have H := w1_affinity_ftc_majorant a b hab (fun s=>Q s Z) G
      (hFc.continuousOn.congr hFF.symm) hGc (fun s hs=>by
        unfold G
        rw [hFF hs]
        exact mul_nonneg (mul_nonneg hC (productDensity_nonneg (hqn s (htime s hs)) _)) (w1_forceBudget_nonneg N _))
      (fun s hs=>by
        have hs' := Ioo_subset_Icc_self hs
        obtain ⟨d,hd,hdb⟩ := hpath choice N Z s hN hz ⟨lt_of_le_of_lt ha.1 hs.1,lt_of_lt_of_le hs.2 hb.2⟩
        refine ⟨d,hd,?_⟩
        unfold G
        rw [hFF hs']
        exact hdb)
    refine H.trans_eq ?_
    apply lintegral_congr_ae
    exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs=>(hGd s hs).symm
  by_cases hut : u≤t
  · change ∫ Z,|Q t Z-Q u Z| ∂μ≤_
    rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    have H := w1_transport_L1_of_occupation μ u t ((C*B)*(N:ℝ)) hut (by positivity)
      (Q t) (Q u) (hQi t ht) (hQi u hu) D hDm (hpoint u t hu ht hut)
      (fun s hs=>hDrow s ⟨hu.1.trans hs.1,hs.2.trans ht.2⟩)
    exact H
  · have htu : t≤u := le_of_not_ge hut
    change ∫ Z,|Q t Z-Q u Z| ∂μ≤_
    rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    have H := w1_transport_L1_of_occupation μ t u ((C*B)*(N:ℝ)) htu (by positivity)
      (Q u) (Q t) (hQi u hu) (hQi t ht) D hDm (hpoint t u ht hu htu)
      (fun s hs=>hDrow s ⟨ht.1.trans hs.1,hs.2.trans hu.2⟩)
    rw [show (fun Z=>|Q t Z-Q u Z|)=(fun Z=>|Q u Z-Q t Z|) by funext Z; exact abs_sub_comm _ _,neg_sub]
    exact H

/-- Exact frozen eq:aff-mod, with no additional assumptions. -/
theorem w1_theorem_fixed_affinity_modulus {T : ℝ} (x : FixedDatumRaw)
    (hx : IsFiniteFixedDatum 1 T x) (choice : FixedQChoice) :
    ∃ C_aff : ℝ, 0 ≤ C_aff ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t u : ℝ,
        t ∈ fixedTimeInterval T → u ∈ fixedTimeInterval T →
        |fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t -
            fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) u| ≤
          C_aff * Real.sqrt ((N : ℝ) * |t - u|) :=
  w1_fixed_affinity_modulus_of_transport x hx choice (w1_fixed_affinity_transport x hx choice)

end RieszChaos.ProofsB
