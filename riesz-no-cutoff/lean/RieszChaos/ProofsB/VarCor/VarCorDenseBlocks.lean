module

public import RieszChaos.ProofsB.Dense.ClosureFromSupportedBlocks
public import RieszChaos.ProofsB.Dense.ClipAffinity
public import RieszChaos.ProofsB.Dense.GridCertificateReduction

/-! # One grid for all profiles: translated grids, block certificates and the common law -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 800000 in
/-- The base-zero grid transported to a profile `u` with `‖u‖_{C_b^{16}} < A`: all data
are copied, only the admissibility `stays` is recomputed by the triangle inequality. -/
def dcl_translate {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction (A+1) R 0 V₀ k r D)
    (hu : cbNorm16 u < A) (hV : ∀ v ∈ G.V, cbNorm16 v < 1) :
    DenseLocalGridConstruction (A+1) R u V₀ k r D where
  V := G.V
  openV := G.openV
  zeroV := G.zeroV
  subV := G.subV
  stays := fun v hv => by
    have h1 : cbNormUpTo 16 u < A := hu
    have h2 : cbNormUpTo 16 v < 1 := hV v hv
    have h3 := cbNormUpTo_add_le 16 u v
    show cbNormUpTo 16 (u+v) < A+1
    linarith
  s := G.s
  hs := G.hs
  m := G.m
  hm := G.hm
  a := G.a
  apos := G.apos
  asmall := G.asmall
  perturb := G.perturb
  perturb_eq := G.perturb_eq
  continuous_perturb := G.continuous_perturb
  perturb_mem := G.perturb_mem
  population := G.population
  mesh := G.mesh

set_option maxHeartbeats 800000 in
/-- Supported positive blocks built from a grid at parameter `A+1`, with the certificate
constants `cI, Cstar` given explicitly. -/
noncomputable def dcl_blocks {A T R c C : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {O : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (G : DenseLocalGridConstruction (A+1) R u V₀ k r 31) (hR : 0≤R) (hC : (2*R+5)^6≤C)
    (hfrac : Tendsto (fun N : ℕ=>posteriorP N (k N)) atTop (𝓝 1))
    (cI Cstar : ℝ) (hcI : 0<cI) (hCstar : 0<Cstar)
    (hcert : ∀ t∈O∪Ioc (0:ℝ) T, ∀ᶠ j in atTop, ∀ choice : FixedQChoice,
      Nonempty (DensePositiveBlockCertificate j (G.m j) 6 (G.s j) (k (G.s j))
        (G.a j) T t c C Cstar (cI*t*Real.log (G.m j:ℝ)) choice
        (fun p=>denseCanonicalDatum (X (u+G.perturb p)))
        (Measure.infinitePi fun l : {l : ℕ // l≠j} =>
          uniformParameterMeasure (G.a l.1) (Fintype.card {z // z∈tbCentres R (G.m l.1)})))) :
    DenseSupportedPositiveBlocks A T k r O X u V₀ c C where
  V := G.V
  hVopen := G.openV
  hVzero := G.zeroV
  hVsub := G.subV
  huV := G.stays
  ell := fun j => Fintype.card {z // z∈tbCentres R (G.m j)}
  a := G.a
  ha := G.apos
  perturb := G.perturb
  hPerturb := G.continuous_perturb
  support := G.perturb_mem
  s := G.s
  m := G.m
  hs := G.hs
  hk := fun j => (G.population j).2.1
  hr := fun j => (G.population j).2.2
  hWindow := fun j => (G.mesh j).2.2.2
  cI := cI
  Cstar := Cstar
  hcI := hcI
  hCs := hCstar
  mesh := by
    have hp := (hfrac.comp G.hs.tendsto_atTop).eventually
      (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
    filter_upwards [hp] with j hj
    refine ⟨G.hm j,(G.mesh j).1,?_,(G.mesh j).2.1,hj.le⟩
    rw [card_tbCen]
    exact (tb_centres_card hR ((by omega : 1≤2).trans (G.hm j))).trans
      (mul_le_mul_of_nonneg_right hC (by positivity))
  cert := hcert

/-- The common perturbation law of a grid: its push-forward under the grid series. -/
noncomputable def dcl_law {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} (G : DenseLocalGridConstruction A R u V₀ k r 31) :
    Measure CbSmoothProfile :=
  (Measure.infinitePi fun l : ℕ =>
    uniformParameterMeasure (G.a l) (Fintype.card {z // z∈tbCentres R (G.m l)})).map G.perturb

theorem dcl_law_prob {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} (G : DenseLocalGridConstruction A R u V₀ k r 31) :
    IsProbabilityMeasure (dcl_law G) := by
  unfold dcl_law
  letI : ∀ l : ℕ, IsProbabilityMeasure
      (uniformParameterMeasure (G.a l) (Fintype.card {z // z∈tbCentres R (G.m l)})) :=
    fun l => isProbabilityMeasure_uniformParameterMeasure (G.apos l)
  exact (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi fun l : ℕ =>
    uniformParameterMeasure (G.a l) (Fintype.card {z // z∈tbCentres R (G.m l)}))
    G.continuous_perturb.measurable.aemeasurable).2 inferInstance

theorem dcl_law_ae {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} (G : DenseLocalGridConstruction A R u V₀ k r 31) :
    ∀ᵐ v ∂(dcl_law G), v ∈ G.V := by
  unfold dcl_law
  exact (ae_map_iff G.continuous_perturb.measurable.aemeasurable G.openV.measurableSet).2
    (Filter.Eventually.of_forall G.perturb_mem)

set_option maxHeartbeats 650000 in
/-- Almost-sure affinity decay for the supported blocks (copy of the block selection, with the
block given). -/
theorem dcl_block_decay {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ} {D : Set ℝ}
    {X : CbSmoothProfile→FixedDatumRaw} {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (hA : 0≤A) (hT : 0≤T) (hD : D⊆Ioc (0:ℝ) T) (hDc : D.Countable)
    (hx : ∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u))
    (hi : ∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u)
    (U : DenseCommonFrameBounds (A+1) T X) {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    (B : DenseSupportedPositiveBlocks A T k r D X u V₀ c C) :
    ∀ᵐ v ∂((Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)).map B.perturb),
      (∀ t∈D, ∀ choice : FixedQChoice, Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (B.s j)) *
          denseProfileAffinity k (denseCanonicalDatum ∘ X) (u+v) (B.s j) choice t) atTop (𝓝 0)) ∧
      (∀ᵐ t∂(volume.restrict (Ioc (0:ℝ) T)), ∀ choice : FixedQChoice,
          Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (B.s j)) *
          denseProfileAffinity k (denseCanonicalDatum ∘ X) (u+v) (B.s j) choice t) atTop (𝓝 0)) := by
  letI (l : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (B.a l) (B.ell l)) :=
    isProbabilityMeasure_uniformParameterMeasure (B.ha l)
  let μ := Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)
  let ν := μ.map B.perturb
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ:=μ) B.hPerturb.measurable.aemeasurable).2 inferInstance
  have hP : MeasurePreserving B.perturb μ ν := ⟨B.hPerturb.measurable,rfl⟩
  have hν : ∀ᵐ v ∂ν,v∈B.V :=
    (ae_map_iff B.hPerturb.measurable.aemeasurable B.hVopen.measurableSet).2
      (Filter.Eventually.of_forall B.support)
  let Y := denseCanonicalDatum ∘ X
  let J (choice : FixedQChoice) (j : ℕ) (p : CbSmoothProfile×ℝ) :=
    ENNReal.ofReal (Real.exp ((j:ℝ)*r (B.s j))*denseProfileAffinity k Y (u+p.1) (B.s j) choice p.2)
  let I := Ioc (0:ℝ) T
  have hmeas (choice : FixedQChoice) (j : ℕ) :
      Measurable (fun p : B.V×I=>J choice j (p.1,p.2)) := by
    let L (v : B.V) : profileOA (A+1) := ⟨u+v,B.huV v v.2⟩
    have hL : Continuous L := (continuous_const.add continuous_subtype_val).subtype_mk _
    let i (t : I) : fixedTimeInterval T := ⟨t,Ioc_subset_Icc_self t.2⟩
    have hi' : Continuous i := continuous_subtype_val.subtype_mk _
    have HA := dense_joint_profile_affinity (show 0≤A+1 by linarith) hT hx hi U
      (B.s j) (k (B.s j)) choice
    exact ((HA.comp ((hL.measurable.comp measurable_fst).prodMk
      (hi'.measurable.comp measurable_snd))).const_mul _).ennreal_ofReal
  have hsum (t : ℝ) (ht : t∈I) (choice : FixedQChoice) :
      (∑' j,∫⁻ v,J choice j (v,t) ∂ν)≠⊤ := by
    have hmap (j : ℕ) :
        (∫⁻ v,J choice j (v,t) ∂ν) = ∫⁻ p,J choice j (B.perturb p,t) ∂μ := by
      let t' : I := ⟨t,ht⟩
      have hv : Measurable (fun v : B.V=>J choice j (v,t)) := by
        change Measurable ((fun p : B.V×I=>J choice j (p.1,p.2)) ∘
          (fun v : B.V=>(v,t')))
        exact (hmeas choice j).comp (measurable_id.prodMk measurable_const)
      have ha : AEMeasurable (fun v=>J choice j (v,t)) (ν.restrict B.V) :=
        aemeasurable_restrict_of_measurable_subtype B.hVopen.measurableSet hv
      have he : ν.restrict B.V=ν := Measure.restrict_eq_self_of_ae_mem hν
      rw [he] at ha
      exact (hP.lintegral_comp' (f:=fun v=>J choice j (v,t)) ha).symm
    simp_rw [hmap]
    exact dense_supported_positive_summable hc hC hA hT hD hx hi U B (Or.inr ht) choice
  have HD (choice : FixedQChoice) := dense_fubini_on_support ν B.hVopen.measurableSet hν
    (J choice) (hmeas choice) (fun t ht=>hsum t ht choice)
  have hD₀ : ∀ᵐ v ∂ν,∀ t : D,∀ choice : FixedQChoice,
      Tendsto (fun j=>J choice j (v,t.1)) atTop (𝓝 0) := by
    letI : Countable D := hDc.to_subtype
    exact ae_all_iff.mpr fun t=>ae_all_iff.mpr fun c=>(HD c).1 t (hD t.2)
  have hTime := ae_all_iff.mpr (fun c=>(HD c).2)
  have realify (v : CbSmoothProfile) (t : ℝ) (c : FixedQChoice)
      (H : Tendsto (fun j=>J c j (v,t)) atTop (𝓝 0)) :
      Tendsto (fun j : ℕ=>Real.exp ((j:ℝ)*r (B.s j))*
        denseProfileAffinity k Y (u+v) (B.s j) c t) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa [Function.comp_def,J,ENNReal.toReal_ofReal,
      mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _)] using H'
  filter_upwards [hD₀,hTime] with v hv htv
  refine ⟨fun t ht c=>realify v t c (hv ⟨t,ht⟩ c),?_⟩
  filter_upwards [ae_all_iff.mpr htv] with t ht c
  exact realify v t c (ht c)

set_option maxHeartbeats 400000 in
/-- A decay of the clipped affinities along a fixed sequence gives the subsequence property
(as in the random-perturbation step of the library). -/
theorem dcl_subseq_of_decay {T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ} {D : Set ℝ}
    {X : CbSmoothProfile → FixedDatumRaw} {w : CbSmoothProfile}
    (hD : D ⊆ Ioc (0:ℝ) T) (hk : ∀ N, k N ≤ N) (hr : ∀ᶠ N in atTop, 0 < r N)
    (hx : IsSmoothFixedDatum T (X w)) (s : ℕ → ℕ) (hs : StrictMono s)
    (hdec : (∀ t ∈ D, ∀ c : FixedQChoice, Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X w (s j) c t) atTop (𝓝 0)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), ∀ c : FixedQChoice,
          Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X w (s j) c t) atTop (𝓝 0))) :
    CorDenseSubsequenceProperty T k r D X w := by
  have run (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) (c : FixedQChoice)
      (hc : Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
        denseProfileAffinity k X w (s j) c t) atTop (𝓝 0)) (b : ℝ) := by
    refine dense_events_tendsto_from_clips k r X w hx s id hs strictMono_id hk hr c
      ⟨ht.1.le,ht.2⟩ ?_ b
    exact squeeze_zero' (Eventually.of_forall fun j => le_min zero_le_one
      (mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _)))
      (Eventually.of_forall fun _ => min_le_right _ _) hc
  refine ⟨s,hs,fun t ht c b => run t (hD ht) c (hdec.1 t ht c) b,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hdec.2] with t ht h c b
  exact run t ht c (h c) b

/-- For every profile `u` of the block family, the perturbations `u+v` for `v` distributed
by the block law have the subsequence property (the law does not depend on `u`). -/
theorem dcl_block_ae {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ} {D : Set ℝ}
    {X : CbSmoothProfile→FixedDatumRaw} {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (hA : 0≤A) (hT : 0≤T) (hD : D⊆Ioc (0:ℝ) T) (hDc : D.Countable) (hk : ∀ N, k N≤N)
    (hr : ∀ᶠ N in atTop, 0<r N)
    (hx : ∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u))
    (hi : ∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u)
    (U : DenseCommonFrameBounds (A+1) T X) {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    (B : DenseSupportedPositiveBlocks A T k r D X u V₀ c C) :
    ∀ᵐ v ∂((Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)).map B.perturb),
      CorDenseSubsequenceProperty T k r D X (u+v) := by
  have hV : ∀ᵐ v ∂((Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)).map
      B.perturb), v ∈ B.V :=
    (ae_map_iff B.hPerturb.measurable.aemeasurable B.hVopen.measurableSet).2
      (Filter.Eventually.of_forall B.support)
  filter_upwards [dcl_block_decay hc hC hA hT hD hDc hx hi U B, hV] with v hdec hvV
  exact dense_canonical_subsequence_transfer (hx _ (B.huV v hvV))
    (dcl_subseq_of_decay (X := denseCanonicalDatum ∘ X) hD hk hr
      (dense_canonical_datum_smooth (hx _ (B.huV v hvV))) B.s B.hs hdec)

end RieszChaos.ProofsB
