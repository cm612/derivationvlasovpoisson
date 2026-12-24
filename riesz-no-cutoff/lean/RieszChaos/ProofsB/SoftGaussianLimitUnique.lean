module

public import RieszChaos.Soft.GaussianApproxDefs

/-!
# Uniqueness of the Gaussian limit law (`softGaussianLimit_measure_unique`)

This module proves `RieszChaos.softGaussianLimit_measure_unique`: any two
`SoftGaussianLimit β κ T M` models have the same law on
`C([0,T],ℝ) × C([0,M],ℝ)`.

The proof pushes both laws along the injective evaluation map
`evSum : C(K₁,ℝ) × C(K₂,ℝ) → (K₁ ⊕ K₂ → ℝ)` and identifies the image laws via
finite-dimensional distributions: for a finite set `I` of tagged times, the
law of the restriction is the image under `blockEval I` of the product of the
two finite-dimensional Brownian laws.  The latter depend on the model only
through `β`, `κ` and the projective family of Brownian motion; independence is
supplied by `SoftGaussianLimit.independent`.  Equality of the pushforward
measures follows from `IsProjectiveLimit.unique`, and the measurable-space
identity `comap evSum = Borel(C×C)` reflects it back to the path-space law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open ProbabilityTheory.BrownianReal

section Proof

attribute [local instance] RieszChaos.SoftGaussianLimit.mΩ RieszChaos.SoftGaussianLimit.prob

variable {β : ℝ → ℝ} {κ T M : ℝ}

private noncomputable def bTime (β : ℝ → ℝ) (T : ℝ) (t : softTimeInterval T) : ℝ≥0 :=
  Real.toNNReal (2 * β t.1)

private noncomputable def bTime2 (κ : ℝ) (M : ℝ) (u : softTimeInterval M) : ℝ≥0 :=
  Real.toNNReal (2 * κ * u.1)

private noncomputable def firstVec (L : SoftGaussianLimit β κ T M)
    (I₁ : Finset (softTimeInterval T)) : L.Ω → (I₁ → ℝ) :=
  fun ω t => L.B (bTime β T t.1) ω

private noncomputable def secondVec (L : SoftGaussianLimit β κ T M)
    (I₂ : Finset (softTimeInterval M)) : L.Ω → (I₂ → ℝ) :=
  fun ω u => κ * u.1.1 + L.Btilde (bTime2 κ M u.1) ω

private noncomputable def firstMap (β : ℝ → ℝ) (T : ℝ)
    (I₁ : Finset (softTimeInterval T)) :
    (I₁.image (fun t : softTimeInterval T => bTime β T t) → ℝ) → (I₁ → ℝ) :=
  fun x (t : I₁) => x ⟨bTime β T t.1,
    Finset.mem_image_of_mem (fun t : softTimeInterval T => bTime β T t) t.2⟩

private noncomputable def secondMap (κ : ℝ) (M : ℝ)
    (I₂ : Finset (softTimeInterval M)) :
    (I₂.image (fun u : softTimeInterval M => bTime2 κ M u) → ℝ) → (I₂ → ℝ) :=
  fun x (u : I₂) => κ * u.1.1 + x ⟨bTime2 κ M u.1,
    Finset.mem_image_of_mem (fun u : softTimeInterval M => bTime2 κ M u) u.2⟩

private lemma firstMap_measurable (β : ℝ → ℝ) (T : ℝ)
    (I₁ : Finset (softTimeInterval T)) : Measurable (firstMap β T I₁) := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_pi_apply _

private lemma secondMap_measurable (κ : ℝ) (M : ℝ)
    (I₂ : Finset (softTimeInterval M)) : Measurable (secondMap κ M I₂) := by
  rw [measurable_pi_iff]
  intro u
  exact measurable_const.add (measurable_pi_apply _)

private lemma firstVec_law (L : SoftGaussianLimit β κ T M)
    (I₁ : Finset (softTimeInterval T)) :
    L.μ.map (firstVec L I₁) =
      (projectiveFamily (I₁.image (fun t : softTimeInterval T => bTime β T t))).map
        (firstMap β T I₁) := by
  classical
  let J₁ : Finset ℝ≥0 := I₁.image (fun t : softTimeInterval T => bTime β T t)
  have hφ₁ : Measurable (firstMap β T I₁) := firstMap_measurable β T I₁
  have hB := L.brownian_B.toIsPreBrownianReal.hasLaw J₁
  have hY : HasLaw (firstMap β T I₁)
      ((projectiveFamily J₁).map (firstMap β T I₁)) (projectiveFamily J₁) :=
    hasLaw_map hφ₁.aemeasurable
  have hcomp := hY.fun_comp hB
  have hfun : firstVec L I₁ = (firstMap β T I₁) ∘ (fun ω => J₁.restrict (L.B · ω)) := by
    funext ω t
    rfl
  rw [hfun]
  exact hcomp.map_eq

private lemma secondVec_law (L : SoftGaussianLimit β κ T M)
    (I₂ : Finset (softTimeInterval M)) :
    L.μ.map (secondVec L I₂) =
      (projectiveFamily (I₂.image (fun u : softTimeInterval M => bTime2 κ M u))).map
        (secondMap κ M I₂) := by
  classical
  let J₂ : Finset ℝ≥0 := I₂.image (fun u : softTimeInterval M => bTime2 κ M u)
  have hφ₂ : Measurable (secondMap κ M I₂) := secondMap_measurable κ M I₂
  have hB := L.brownian_Btilde.toIsPreBrownianReal.hasLaw J₂
  have hY : HasLaw (secondMap κ M I₂)
      ((projectiveFamily J₂).map (secondMap κ M I₂)) (projectiveFamily J₂) :=
    hasLaw_map hφ₂.aemeasurable
  have hcomp := hY.fun_comp hB
  have hfun : secondVec L I₂ = (secondMap κ M I₂) ∘ (fun ω => J₂.restrict (L.Btilde · ω)) := by
    funext ω u
    rfl
  rw [hfun]
  exact hcomp.map_eq

private lemma firstVec_aemeasurable (L : SoftGaussianLimit β κ T M)
    (I₁ : Finset (softTimeInterval T)) : AEMeasurable (firstVec L I₁) L.μ := by
  classical
  let J₁ : Finset ℝ≥0 := I₁.image (fun t : softTimeInterval T => bTime β T t)
  have hfun : firstVec L I₁ =
      (firstMap β T I₁) ∘ (fun ω => J₁.restrict (L.B · ω)) := by
    funext ω t; rfl
  rw [hfun]
  exact (firstMap_measurable β T I₁).comp_aemeasurable
    (L.brownian_B.toIsPreBrownianReal.hasLaw J₁).aemeasurable

private lemma secondVec_aemeasurable (L : SoftGaussianLimit β κ T M)
    (I₂ : Finset (softTimeInterval M)) : AEMeasurable (secondVec L I₂) L.μ := by
  classical
  let J₂ : Finset ℝ≥0 := I₂.image (fun u : softTimeInterval M => bTime2 κ M u)
  have hfun : secondVec L I₂ =
      (secondMap κ M I₂) ∘ (fun ω => J₂.restrict (L.Btilde · ω)) := by
    funext ω u; rfl
  rw [hfun]
  exact (secondMap_measurable κ M I₂).comp_aemeasurable
    (L.brownian_Btilde.toIsPreBrownianReal.hasLaw J₂).aemeasurable

private lemma pairVec_law (L : SoftGaussianLimit β κ T M)
    (I₁ : Finset (softTimeInterval T)) (I₂ : Finset (softTimeInterval M)) :
    L.μ.map (fun ω => (firstVec L I₁ ω, secondVec L I₂ ω)) =
      ((projectiveFamily (I₁.image (fun t : softTimeInterval T => bTime β T t))).map
        (firstMap β T I₁)).prod
      ((projectiveFamily (I₂.image (fun u : softTimeInterval M => bTime2 κ M u))).map
        (secondMap κ M I₂)) := by
  classical
  let J₁ : Finset ℝ≥0 := I₁.image (fun t : softTimeInterval T => bTime β T t)
  let J₂ : Finset ℝ≥0 := I₂.image (fun u : softTimeInterval M => bTime2 κ M u)
  have hφ₁ : Measurable (firstMap β T I₁) := firstMap_measurable β T I₁
  have hφ₂ : Measurable (secondMap κ M I₂) := secondMap_measurable κ M I₂
  have hfun₁ : firstVec L I₁ = (firstMap β T I₁) ∘ (fun ω => J₁.restrict (L.B · ω)) := by
    funext ω t; rfl
  have hfun₂ : secondVec L I₂ = (secondMap κ M I₂) ∘ (fun ω => J₂.restrict (L.Btilde · ω)) := by
    funext ω u; rfl
  have hInd : (firstVec L I₁) ⟂ᵢ[L.μ] (secondVec L I₂) := by
    rw [hfun₁, hfun₂]
    exact (L.independent J₁ J₂).comp hφ₁ hφ₂
  have h := hInd.map_prod_eq_prod_map_map
    (firstVec_aemeasurable L I₁) (secondVec_aemeasurable L I₂)
  rwa [firstVec_law L I₁, secondVec_law L I₂] at h

private noncomputable def splitLeft {T M : ℝ}
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    Finset (softTimeInterval T) :=
  I.preimage Sum.inl (by intro a _ b _ h; exact Sum.inl.inj h)

private noncomputable def splitRight {T M : ℝ}
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    Finset (softTimeInterval M) :=
  I.preimage Sum.inr (by intro a _ b _ h; exact Sum.inr.inj h)

private lemma mem_splitLeft {T M : ℝ}
    {I : Finset (softTimeInterval T ⊕ softTimeInterval M)} {t : softTimeInterval T} :
    t ∈ splitLeft I ↔ Sum.inl t ∈ I := by
  simp [splitLeft]

private lemma mem_splitRight {T M : ℝ}
    {I : Finset (softTimeInterval T ⊕ softTimeInterval M)} {u : softTimeInterval M} :
    u ∈ splitRight I ↔ Sum.inr u ∈ I := by
  simp [splitRight]

private noncomputable def blockEval {T M : ℝ}
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    (splitLeft I → ℝ) × (splitRight I → ℝ) → (I → ℝ) :=
  fun p i => match h : i.1 with
    | Sum.inl t => p.1 ⟨t, (mem_splitLeft).2 (h ▸ i.2)⟩
    | Sum.inr u => p.2 ⟨u, (mem_splitRight).2 (h ▸ i.2)⟩

private lemma blockEval_measurable {T M : ℝ}
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    Measurable (blockEval I) := by
  rw [measurable_pi_iff]
  intro i
  obtain ⟨x, hx⟩ := i
  cases x with
  | inl t =>
      have hmem : t ∈ splitLeft I := (mem_splitLeft).2 hx
      change Measurable (fun p : (splitLeft I → ℝ) × (splitRight I → ℝ) =>
        p.1 ⟨t, hmem⟩)
      fun_prop
  | inr u =>
      have hmem : u ∈ splitRight I := (mem_splitRight).2 hx
      change Measurable (fun p : (splitLeft I → ℝ) × (splitRight I → ℝ) =>
        p.2 ⟨u, hmem⟩)
      fun_prop

private noncomputable def procPath (L : SoftGaussianLimit β κ T M) :
    L.Ω → (softTimeInterval T ⊕ softTimeInterval M → ℝ) :=
  fun ω => Sum.elim (fun t => L.pathFirst ω t) (fun u => L.pathSecond ω u)

private noncomputable def procBrown (L : SoftGaussianLimit β κ T M) :
    L.Ω → (softTimeInterval T ⊕ softTimeInterval M → ℝ) :=
  fun ω => Sum.elim (fun t => L.B (bTime β T t) ω)
    (fun u => κ * u.1 + L.Btilde (bTime2 κ M u) ω)

private lemma procPath_ae_eq_procBrown (L : SoftGaussianLimit β κ T M) :
    procPath L =ᵐ[L.μ] procBrown L := by
  filter_upwards [L.ae_pathFirst, L.ae_pathSecond] with ω h₁ h₂
  funext x
  cases x with
  | inl t => exact h₁ t
  | inr u => exact h₂ u

private lemma procPath_measurable (L : SoftGaussianLimit β κ T M) :
    Measurable (procPath L) := by
  rw [measurable_pi_iff]
  intro x
  cases x with
  | inl t =>
      change Measurable (fun ω => L.pathFirst ω t)
      exact (ContinuousMap.measurable_eval t).comp
        (measurable_fst.comp L.measurable_pair)
  | inr u =>
      change Measurable (fun ω => L.pathSecond ω u)
      exact (ContinuousMap.measurable_eval u).comp
        (measurable_snd.comp L.measurable_pair)

private noncomputable def fdLaw (β : ℝ → ℝ) (κ : ℝ) (T M : ℝ)
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) : Measure (I → ℝ) :=
  (((projectiveFamily ((splitLeft I).image
        (fun t : softTimeInterval T => bTime β T t))).map
      (firstMap β T (splitLeft I))).prod
    ((projectiveFamily ((splitRight I).image
        (fun u : softTimeInterval M => bTime2 κ M u))).map
      (secondMap κ M (splitRight I)))).map (blockEval I)

private lemma law_restrict_procPath (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    L.μ.map (fun ω => I.restrict (procPath L ω)) = fdLaw β κ T M I := by
  classical
  have hcongr : L.μ.map (fun ω => I.restrict (procPath L ω)) =
      L.μ.map (fun ω => I.restrict (procBrown L ω)) := by
    refine Measure.map_congr ?_
    filter_upwards [procPath_ae_eq_procBrown L] with ω h
    funext i
    exact congrFun h i.1
  rw [hcongr]
  let pairFun : L.Ω → ((splitLeft I → ℝ) × (splitRight I → ℝ)) :=
    fun ω => (firstVec L (splitLeft I) ω, secondVec L (splitRight I) ω)
  have hfun : (fun ω => I.restrict (procBrown L ω)) = (blockEval I ∘ pairFun) := by
    funext ω i
    obtain ⟨x, hx⟩ := i
    cases x with
    | inl t => rfl
    | inr u => rfl
  rw [hfun]
  have hpair : AEMeasurable pairFun L.μ :=
    (firstVec_aemeasurable L (splitLeft I)).prodMk
      (secondVec_aemeasurable L (splitRight I))
  rw [← AEMeasurable.map_map_of_aemeasurable
    (blockEval_measurable I).aemeasurable hpair]
  rw [pairVec_law L (splitLeft I) (splitRight I)]
  rfl

private lemma finiteDim_law_eq (L₁ L₂ : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T ⊕ softTimeInterval M)) :
    L₁.μ.map (fun ω => I.restrict (procPath L₁ ω)) =
      L₂.μ.map (fun ω => I.restrict (procPath L₂ ω)) := by
  rw [law_restrict_procPath L₁ I, law_restrict_procPath L₂ I]

private lemma procPath_law_eq (L₁ L₂ : SoftGaussianLimit β κ T M) :
    L₁.μ.map (procPath L₁) = L₂.μ.map (procPath L₂) := by
  classical
  let P : ∀ I : Finset (softTimeInterval T ⊕ softTimeInterval M), Measure (I → ℝ) :=
    fun I => L₁.μ.map (fun ω => I.restrict (procPath L₁ ω))
  have hPfin : ∀ I, IsFiniteMeasure (P I) := fun I => Measure.isFiniteMeasure_map L₁.μ _
  have h₁ : IsProjectiveLimit (L₁.μ.map (procPath L₁)) P := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable
      (Finset.measurable_restrict I).aemeasurable (procPath_measurable L₁).aemeasurable]
    rfl
  have h₂ : IsProjectiveLimit (L₂.μ.map (procPath L₂)) P := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable
      (Finset.measurable_restrict I).aemeasurable (procPath_measurable L₂).aemeasurable]
    exact (finiteDim_law_eq L₁ L₂ I).symm
  exact IsProjectiveLimit.unique h₁ h₂

private lemma comap_coe_eq (T : ℝ) :
    (inferInstance : MeasurableSpace (softTimeInterval T → ℝ)).comap
      (fun f : C(softTimeInterval T, ℝ) => (f : softTimeInterval T → ℝ)) =
      (inferInstance : MeasurableSpace C(softTimeInterval T, ℝ)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private noncomputable def evPair (T M : ℝ) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) →
      (softTimeInterval T → ℝ) × (softTimeInterval M → ℝ) :=
  fun p => ((p.1 : softTimeInterval T → ℝ), (p.2 : softTimeInterval M → ℝ))

private lemma comap_evPair_eq (T M : ℝ) :
    (inferInstance : MeasurableSpace
        ((softTimeInterval T → ℝ) × (softTimeInterval M → ℝ))).comap (evPair T M) =
      (inferInstance : MeasurableSpace
        (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))) := by
  change ((inferInstance : MeasurableSpace (softTimeInterval T → ℝ)).prod
      (inferInstance : MeasurableSpace (softTimeInterval M → ℝ))).comap (evPair T M) =
    (inferInstance : MeasurableSpace C(softTimeInterval T, ℝ)).prod
      (inferInstance : MeasurableSpace C(softTimeInterval M, ℝ))
  unfold MeasurableSpace.prod
  rw [MeasurableSpace.comap_sup]
  simp only [MeasurableSpace.comap_comp]
  congr 1
  · change (inferInstance : MeasurableSpace (softTimeInterval T → ℝ)).comap
        ((fun f : C(softTimeInterval T, ℝ) => (f : softTimeInterval T → ℝ)) ∘ Prod.fst) =
      (inferInstance : MeasurableSpace C(softTimeInterval T, ℝ)).comap Prod.fst
    rw [← MeasurableSpace.comap_comp, comap_coe_eq T]
  · change (inferInstance : MeasurableSpace (softTimeInterval M → ℝ)).comap
        ((fun f : C(softTimeInterval M, ℝ) => (f : softTimeInterval M → ℝ)) ∘ Prod.snd) =
      (inferInstance : MeasurableSpace C(softTimeInterval M, ℝ)).comap Prod.snd
    rw [← MeasurableSpace.comap_comp, comap_coe_eq M]

private noncomputable def evSum (T M : ℝ) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) →
      (softTimeInterval T ⊕ softTimeInterval M → ℝ) :=
  fun p => Sum.elim (fun t => p.1 t) (fun u => p.2 u)

private lemma comap_evSum_eq (T M : ℝ) :
    (inferInstance : MeasurableSpace
        (softTimeInterval T ⊕ softTimeInterval M → ℝ)).comap (evSum T M) =
      (inferInstance : MeasurableSpace
        (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))) := by
  let e : ((softTimeInterval T → ℝ) × (softTimeInterval M → ℝ)) ≃ᵐ
      (softTimeInterval T ⊕ softTimeInterval M → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : softTimeInterval T ⊕ softTimeInterval M => ℝ)).symm
  have hev : evSum T M = e ∘ evPair T M := by
    funext p x
    cases x <;> rfl
  rw [hev, ← MeasurableSpace.comap_comp]
  have he : (inferInstance : MeasurableSpace
        (softTimeInterval T ⊕ softTimeInterval M → ℝ)).comap e =
      (inferInstance : MeasurableSpace
        ((softTimeInterval T → ℝ) × (softTimeInterval M → ℝ))) :=
    e.measurableEmbedding.comap_eq
  rw [he]
  exact comap_evPair_eq T M

private lemma evSum_measurable (T M : ℝ) : Measurable (evSum T M) := by
  rw [measurable_pi_iff]
  intro x
  cases x with
  | inl t =>
      exact (ContinuousMap.measurable_eval t).comp measurable_fst
  | inr u =>
      exact (ContinuousMap.measurable_eval u).comp measurable_snd

private lemma softGaussianLaw_map_evSum (L : SoftGaussianLimit β κ T M) :
    (softGaussianLaw L).map (evSum T M) = L.μ.map (procPath L) := by
  rw [softGaussianLaw]
  have hpair : Measurable (softGaussianPair L) := L.measurable_pair
  rw [Measure.map_map (evSum_measurable T M) hpair]
  rfl

/-- **Uniqueness of the Gaussian limit law.**  Any two `SoftGaussianLimit`
models with the same parameters `β, κ, T, M` have the same law on
`C([0,T],ℝ) × C([0,M],ℝ)`. -/
theorem softGaussianLimit_measure_unique {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M) :
    softGaussianLaw L₁ = softGaussianLaw L₂ := by
  have hmap : (softGaussianLaw L₁).map (evSum T M) =
      (softGaussianLaw L₂).map (evSum T M) := by
    rw [softGaussianLaw_map_evSum L₁, softGaussianLaw_map_evSum L₂]
    exact procPath_law_eq L₁ L₂
  apply Measure.ext
  intro s hs
  have hs' : MeasurableSet[(inferInstance : MeasurableSpace
      (softTimeInterval T ⊕ softTimeInterval M → ℝ)).comap (evSum T M)] s := by
    rw [comap_evSum_eq T M]
    exact hs
  obtain ⟨t, ht, hpre⟩ := hs'
  rw [← hpre, ← Measure.map_apply (evSum_measurable T M) ht,
    hmap, Measure.map_apply (evSum_measurable T M) ht]

end Proof

end RieszChaos.ProofsB
