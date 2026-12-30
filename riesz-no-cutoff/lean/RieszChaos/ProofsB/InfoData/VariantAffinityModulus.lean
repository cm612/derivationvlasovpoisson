module
public import RieszChaos.ProofsB.InfoData.VariantAffinityPullback
public import RieszChaos.ProofsB.InfoData.VariantProductPath

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Finset
open scoped ENNReal Topology

/-- The variable-kernel analogue of the continuous time-clamped
reference on the full time line. -/
theorem w1_variant_clampedQ_continuous {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) {N : ℕ} (hN : 2≤N) (choice : FixedQChoice) :
    Continuous (fun p : ℝ×Phase=>w1_clampedQ T choice (variantDatumProfile x N) N p.1 p.2) := by
  let κ := fun p : ℝ×Phase=>(max 0 (min T p.1),p.2)
  have hκ : Continuous κ := (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hmap : MapsTo κ univ (fixedTimeInterval T×ˢ (univ : Set Phase)) := by
    intro p _
    exact ⟨⟨le_max_left _ _,max_le hx.hT.le (min_le_left _ _)⟩,mem_univ _⟩
  have hf := continuousOn_univ.mp ((hx.classical N hN).contDiffOn.continuousOn.comp hκ.continuousOn hmap)
  cases choice with
  | pure => exact hf
  | mixture => exact (continuous_const.mul hf).add (continuous_const.mul (fixedW_continuous.comp continuous_snd))

/-- Uniform L¹ transport estimate for the actual reference products
of every finite variant datum. The proof uses one W replacement,
so does not impose any uniform score bound beyond the frozen datum. -/
theorem w1_variant_affinity_transport {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ B : ℝ,0≤B ∧ ∀ (choice : FixedQChoice) (N : ℕ),2≤N → ∀ t u : ℝ,
      t∈fixedTimeInterval T→u∈fixedTimeInterval T →
      ∫ Z : Config N, |productDensity (fixedQ choice (variantDatumProfile x N) N t)
          (w1_variantFlowMod (ρ N) (variantDatumFlows x N) t Z) -
        productDensity (fixedQ choice (variantDatumProfile x N) N u)
          (w1_variantFlowMod (ρ N) (variantDatumFlows x N) u Z)| ≤ B*N*|t-u| := by
  obtain ⟨C,hC,hpath⟩ := w1_variant_product_path hx hM hχ hα hρ
  obtain ⟨B,hB,hrow⟩ := w1_variant_productBudget_moment hx hχ hα hρ
  refine ⟨C*B,by positivity,?_⟩
  intro choice N hN t u ht hu
  let S := variantDatumFlows x N
  let S' := w1_variantFlowMod (ρ N) S
  let μ := (volume : Measure (Config N))
  haveI : SigmaFinite μ := sigmaFinite_volume_config N
  let f := variantDatumProfile x N
  let Q := fun s Z=>productDensity (fixedQ choice f N s) (S' s Z)
  let D := fun p : ℝ×Config N=>ENNReal.ofReal
    (C*w1_variant_productBudget (α N) (ρ N) χ (w1_clampedQ T choice f N p.1) (S' p.1 p.2))
  obtain ⟨hmS,hmjoint,hvol,hl,hr,hgood⟩ := w1_variantFlowMod_props (hx.flows N hN)
  have hmS' : Measurable (fun p : ℝ×Config N=>S' p.1 p.2) := hmjoint
  have hcontQ := w1_variant_clampedQ_continuous hx hN choice
  have hDm : Measurable D := by
    unfold D w1_variant_productBudget w1_replaceDensity
    apply ENNReal.measurable_ofReal.comp
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i _
    apply Measurable.mul
    · exact (fixedW_measurable.comp ((measurable_pi_apply i).comp hmS')).mul
        (Finset.measurable_prod _ fun j _=>hcontQ.measurable.comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp hmS')))
    · exact (w1_variant_rowBudget_measurable hχ (hα N hN).1 (hρ N hN) i).comp hmS'
  have hq (s : ℝ) (hs : s∈fixedTimeInterval T) : Measurable (fixedQ choice f N s) := by
    rw [←w1_clampedQ_eq choice f N hs]
    exact hcontQ.measurable.comp (measurable_const.prodMk measurable_id)
  have hqn (s : ℝ) (hs : s∈fixedTimeInterval T) : ∀ z,0≤fixedQ choice f N s z :=
    fixedQ_nonneg choice (fun z=>(hx.positive N hN s hs z).le)
  have hQi (s : ℝ) (hs : s∈fixedTimeInterval T) : Integrable (Q s) μ := by
    let G := fun Z : Config N=>productDensity (fixedQ choice f N s) Z
    have hm : Measurable G := Finset.measurable_prod _ fun i _=>(hq s hs).comp (measurable_pi_apply i)
    have hn : ∀ Z,0≤G Z := productDensity_nonneg (hqn s hs)
    haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (G Z))) := by
      rw [←initialProductLaw_eq_withDensity_productDensity (hq s hs) (hqn s hs)]
      exact hx.toIsVariantDatumCore.referenceLaw_isProbability choice hN hs
    exact (hvol s).integrable_comp_of_integrable (w1_affinity_density_mass μ G hm hn).1
  have hDrow (s : ℝ) (hs : s∈fixedTimeInterval T) :
      ∫⁻ Z,D (s,Z) ∂μ≤ENNReal.ofReal ((C*B)*(N:ℝ)) := by
    let q := fixedQ choice f N s
    let G := fun Z : Config N=>ENNReal.ofReal (w1_variant_productBudget (α N) (ρ N) χ q Z)
    have hG : Measurable G := by
      unfold G w1_variant_productBudget w1_replaceDensity
      apply ENNReal.measurable_ofReal.comp
      apply Finset.measurable_sum
      intro i _
      exact (((fixedW_measurable.comp (measurable_pi_apply i)).mul
        (Finset.measurable_prod _ fun j _=>(hq s hs).comp (measurable_pi_apply j))).mul
        (w1_variant_rowBudget_measurable hχ (hα N hN).1 (hρ N hN) i))
    have he : (fun Z=>D (s,Z))=fun Z=>ENNReal.ofReal C*G (S' s Z) := by
      funext Z
      unfold D G q
      rw [w1_clampedQ_eq choice f N hs,ENNReal.ofReal_mul hC]
    have hm : Measurable (fun Z=>G (S' s Z)) := hG.comp (hmS s)
    rw [he,lintegral_const_mul _ hm,(hvol s).lintegral_comp hG]
    have H : ∫⁻ Z,G Z≤ENNReal.ofReal (B*(N:ℝ)) := hrow choice N s hN hs
    exact (mul_le_mul_of_nonneg_left H bot_le).trans_eq (by rw [←ENNReal.ofReal_mul hC]; congr 1; ring)
  have hpoint (a b : ℝ) (ha : a∈fixedTimeInterval T) (hb : b∈fixedTimeInterval T) (hab : a≤b) :
      ∀ᵐ Z ∂μ,ENNReal.ofReal |Q b Z-Q a Z|≤∫⁻ s in Icc a b,D (s,Z) := by
    filter_upwards [hgood] with Z hZ
    obtain ⟨hz,hsame,hZd⟩ := hZ
    have hSd : Differentiable ℝ (fun s=>S' s Z) := fun s=>(hZd s).differentiableAt
    have hSc := hSd.continuous
    have hrcont (i : Fin N) : Continuous (fun s=>w1_variant_rowBudget (α N) (ρ N) χ i (S' s Z)) := by
      unfold w1_variant_rowBudget
      apply continuous_const.add
      apply continuous_const.mul
      apply continuous_finsetSum
      intro j hj
      let F := fun s=>configPosition (S' s Z) i-configPosition (S' s Z) j
      have hFc : Continuous F := (continuous_fst.comp ((continuous_apply i).comp hSc)).sub
        (continuous_fst.comp ((continuous_apply j).comp hSc))
      apply continuous_iff_continuousAt.mpr
      intro s
      have hne : ρ N=0→F s≠0 := by
        intro hρz
        have hflow := hx.flows N hN
        rw [hρz,isVariantRieszParticleFlow_zero_iff] at hflow
        have hc := hflow.preserves_collisionFree s Z (hz hρz)
        unfold F configPosition
        have hsame' : S' s Z=S s Z := hsame s
        rw [hsame']
        exact sub_ne_zero.mpr (hc i j (Ne.symm (Finset.mem_erase.mp hj).1))
      exact (w1_variant_norm_continuousAt hχ (hα N hN).1 (hρ N hN) hne).comp hFc.continuousAt
    let F := fun s=>productDensity (w1_clampedQ T choice f N s) (S' s Z)
    have hFc : Continuous F := continuous_finsetProd _ fun i _=>hcontQ.comp
      (continuous_id.prodMk ((continuous_apply i).comp hSc))
    let G := fun s=>C*w1_variant_productBudget (α N) (ρ N) χ (w1_clampedQ T choice f N s) (S' s Z)
    have hGc : Continuous G := by
      unfold G w1_variant_productBudget w1_replaceDensity
      apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact (((fixedW_continuous.comp ((continuous_apply i).comp hSc)).mul
        (continuous_finsetProd _ fun j _=>hcontQ.comp
          (continuous_id.prodMk ((continuous_apply j).comp hSc)))).mul (hrcont i))
    have htime (s : ℝ) (hs : s∈Icc a b) : s∈fixedTimeInterval T := ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩
    have hFF : EqOn F (fun s=>Q s Z) (Icc a b) := by
      intro s hs
      unfold F Q
      rw [w1_clampedQ_eq choice f N (htime s hs)]
    have hGn (s : ℝ) (hs : s∈Icc a b) : 0≤G s := by
      unfold G
      rw [w1_clampedQ_eq choice f N (htime s hs)]
      apply mul_nonneg hC
      unfold w1_variant_productBudget w1_replaceDensity
      exact Finset.sum_nonneg fun i _=>mul_nonneg
        (mul_nonneg (fixedW_pos _).le (Finset.prod_nonneg fun j _=>hqn s (htime s hs) _))
          (w1_variant_rowBudget_nonneg _ _ _ _ _)
    exact w1_affinity_ftc_majorant a b hab (fun s=>Q s Z) G
      (hFc.continuousOn.congr hFF.symm) hGc hGn (fun s hs=>by
        obtain ⟨d,hd,hdb⟩ := hpath choice N (fun r=>S' r Z) s hN
          ⟨lt_of_le_of_lt ha.1 hs.1,lt_of_lt_of_le hs.2 hb.2⟩ (hZd s)
        refine ⟨d,hd,?_⟩
        unfold G
        rw [w1_clampedQ_eq choice f N (htime s (Ioo_subset_Icc_self hs))]
        exact hdb)
  by_cases hut : u≤t
  · change ∫ Z,|Q t Z-Q u Z| ∂μ≤_
    rw [abs_of_nonneg (sub_nonneg.mpr hut)]
    exact w1_transport_L1_of_occupation μ u t ((C*B)*(N:ℝ)) hut (by positivity)
      (Q t) (Q u) (hQi t ht) (hQi u hu) D hDm (hpoint u t hu ht hut)
      (fun s hs=>hDrow s ⟨hu.1.trans hs.1,hs.2.trans ht.2⟩)
  · have htu : t≤u := le_of_not_ge hut
    change ∫ Z,|Q t Z-Q u Z| ∂μ≤_
    rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    rw [show (fun Z=>|Q t Z-Q u Z|)=(fun Z=>|Q u Z-Q t Z|) by funext Z; exact abs_sub_comm _ _,neg_sub]
    exact w1_transport_L1_of_occupation μ t u ((C*B)*(N:ℝ)) htu (by positivity)
      (Q u) (Q t) (hQi u hu) (hQi t ht) D hDm (hpoint t u ht hu htu)
      (fun s hs=>hDrow s ⟨ht.1.trans hs.1,hs.2.trans hu.2⟩)

/-- Uniform affinity modulus for the full finite variant datum.
No extra regularity or uniform-score hypothesis. -/
theorem w1_variant_affinity_modulus {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ),2≤N→∀ t u : ℝ,
      t∈fixedTimeInterval T→u∈fixedTimeInterval T→
      |variantDatumAffinity x N choice t-variantDatumAffinity x N choice u|≤C*Real.sqrt (N*|t-u|) := by
  obtain ⟨B,hB,hL⟩ := w1_variant_affinity_transport hx hM hχ hα hρ
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro choice N hN t u ht hu
  let f := variantDatumProfile x N
  let S' := w1_variantFlowMod (ρ N) (variantDatumFlows x N)
  let μ := (volume : Measure (Config N))
  let p := fun Z : Config N=>productDensity (f 0) Z
  let q := fun s=>fixedQ choice f N s
  let Q := fun s Z=>productDensity (q s) (S' s Z)
  obtain ⟨hmS,hmjoint,hvol,hl,hr,hgood⟩ := w1_variantFlowMod_props (hx.flows N hN)
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : Measurable (f 0) := (hx.contDiff_time N hN 0 h0).continuous.measurable
  have hn0 : ∀ z,0≤f 0 z := fun z=>(hx.positive N hN 0 h0 z).le
  have hq (s : ℝ) (hs : s∈fixedTimeInterval T) : Measurable (q s) := by
    cases choice
    · exact (hx.contDiff_time N hN s hs).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time N hN s hs).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hqn (s : ℝ) (hs : s∈fixedTimeInterval T) : ∀ z,0≤q s z :=
    fixedQ_nonneg choice (fun z=>(hx.positive N hN s hs z).le)
  have hpm : Measurable p := Finset.measurable_prod _ fun i _=>hf0.comp (measurable_pi_apply i)
  have hpn : ∀ Z,0≤p Z := productDensity_nonneg hn0
  haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (p Z))) := by
    rw [←initialProductLaw_eq_withDensity_productDensity hf0 hn0]
    change IsProbabilityMeasure (initialProductLaw (variantDatumProfile x N 0) N)
    rw [hx.initial_eq N hN]
    exact hx.toIsVariantDatumCore.initialProductLaw_isProbability N
  have hP := w1_affinity_density_mass μ p hpm hpn
  have hQ (s : ℝ) (hs : s∈fixedTimeInterval T) : Integrable (Q s) μ := by
    let G := fun Z : Config N=>productDensity (q s) Z
    have hm : Measurable G := Finset.measurable_prod _ fun i _=>(hq s hs).comp (measurable_pi_apply i)
    have hn : ∀ Z,0≤G Z := productDensity_nonneg (hqn s hs)
    haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (G Z))) := by
      rw [←initialProductLaw_eq_withDensity_productDensity (hq s hs) (hqn s hs)]
      exact hx.toIsVariantDatumCore.referenceLaw_isProbability choice hN hs
    exact (hvol s).integrable_comp_of_integrable (w1_affinity_density_mass μ G hm hn).1
  rw [w1_variant_affinity_pullback hx hN choice t ht,w1_variant_affinity_pullback hx hN choice u hu]
  calc
    _ ≤ Real.sqrt (∫ Z,|Q t Z-Q u Z| ∂μ) :=
      w1_affinity_integral_modulus μ p (Q t) (Q u) hpn
        (fun Z=>productDensity_nonneg (hqn t ht) _) (fun Z=>productDensity_nonneg (hqn u hu) _)
        hP.1 (hQ t ht) (hQ u hu) hP.2
    _ ≤ Real.sqrt (B*((N:ℝ)*|t-u|)) := Real.sqrt_le_sqrt ((hL choice N hN t u ht hu).trans_eq (by ring))
    _ = _ := Real.sqrt_mul hB _

end RieszChaos.ProofsB
