module

public import RieszChaos.ProofsB.Dense.CanonicalBlockDensity
public import RieszChaos.ProofsB.Dense.JointProfileDensity
public import RieszChaos.ProofsB.Dense.CanonicalDatum

/-! # Joint density measurability for an actual supported active block -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Freezing all inactive coordinates is a continuous embedding of
the doubled active box into the single supported perturbation family.
Joint profile continuity therefore gives both required measurable
densities, for the original particle count and either reference. -/
theorem dense_canonical_block_measurable {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (X : CbSmoothProfile→FixedDatumRaw)
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (B : DenseCommonFrameBounds A T X) (j N : ℕ) {t : ℝ} (ht : t∈fixedTimeInterval T)
    (choice : FixedQChoice)
    (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m l.1)})) :
    let P := denseCanonicalBlockLaw j choice (fun p=>denseCanonicalDatum (X (u+G.perturb p))) ω
    JointMeasurableOnDoubledBox P.f0 (G.a j) ∧
      JointMeasurableOnDoubledBox (P.qt N t) (G.a j) := by
  intro P
  let ell (l : ℕ) := Fintype.card {z // z∈tbCentres R (G.m l)}
  let V := doubledParameterBox (G.a j) (ell j)
  let F (η : V) : DenseGridParams R G.m := infoGram_patch_block j (ω,(η:ParameterSpace (ell j)))
  have hF : Continuous F := by
    apply continuous_pi
    intro l
    by_cases hl : l=j
    · subst l
      simpa [F,infoGram_patch_block] using
        (continuous_subtype_val : Continuous (Subtype.val : V→ParameterSpace (ell j)))
    · simp only [F,infoGram_patch_block,dif_neg hl]
      exact continuous_const
  let P₁ (η : V) : profileOA A := ⟨u+G.perturb (F η),G.stays _ (G.perturb_mem (F η))⟩
  have hP : Continuous P₁ := (continuous_const.add (G.continuous_perturb.comp hF)).subtype_mk _
  have hcore := (dense_joint_profile_density hA hData hInit B).measurable
  have hp (s : fixedTimeInterval T) : Measurable
      (fun p : V×Phase=>fixedDatumProfile (X (P₁ p.1)) s p.2) :=
    hcore.comp ((hP.measurable.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  refine ⟨hp ⟨0,⟨le_rfl,hT⟩⟩,?_⟩
  cases choice
  · exact hp ⟨t,ht⟩
  · exact ((hp ⟨t,ht⟩).const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)

end RieszChaos.ProofsB
