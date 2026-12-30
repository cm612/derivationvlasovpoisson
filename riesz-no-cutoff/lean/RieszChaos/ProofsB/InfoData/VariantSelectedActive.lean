module
public import RieszChaos.ProofsB.InfoData.VariantSelectedProfile
public import RieszChaos.ProofsB.InfoData.VariantCommonBackground
public import RieszChaos.ProofsB.InfoData.VariantDatumCongr

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

/-- Clipping a single active parameter at its fixed wider box does not
change the total common perturbation. -/
theorem w1_variant_series_clip_active {ell : ℕ→ℕ} (a : ℕ→ℝ)
    (ha : ∀ j,0≤a j) (h : ∀ j,Fin (ell j)→BoundedContinuousFunction Phase ℝ)
    (p : ∀ j,ParameterSpace (ell j)) (j : ℕ) :
    w1VariantSeries (fun j=>a j/2) h p =
      w1VariantSeries (fun j=>a j/2) h (infoGram_patch_block j ((fun k=>p k.1),w1VariantFrozenParam (a j) (p j))) := by
  unfold w1VariantSeries
  apply tsum_congr
  intro k
  by_cases hk : k=j
  · subst k
    simp only [infoGram_patch_block,dif_pos rfl,w1VariantBlock]
    apply Finset.sum_congr rfl
    intro i _
    change w1VariantClip (a j/2) (p j i) • h j i =
      w1VariantClip (a j/2) (w1VariantFrozenParam (a j) (p j) i) • h j i
    have H := w1_variant_frozen_param_bound (ha j) (p j) i
    have H₁ := abs_le.mp H
    have he : w1VariantClip (a j/2) (w1VariantFrozenParam (a j) (p j) i)=
        w1VariantFrozenParam (a j) (p j) i := by
      unfold w1VariantClip
      rw [min_eq_right (by linarith [H₁.2]),max_eq_right (by linarith [H₁.1])]
    rw [he]
    rfl
  · simp only [infoGram_patch_block,dif_neg hk]

/-- Exact active perturbation equals the normalized common BCF
background, including the frequency and normalization factors. -/
theorem w1_variant_common_initial_active {ell : ℕ} (L : ℝ)
    (u : BoundedContinuousFunction Phase ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ)
    (η : ParameterSpace ell) (he : ∀ z,u z=B z+∑ i,η i*h i z) :
    w1VariantCommonInitial L u=w1PerturbDatum L B h η := by
  have hW : (fun z=>Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+u z)) =
      w1PerturbWeight L B h η := by
    funext z
    unfold w1PerturbWeight
    rw [he]
    congr 1
    ring
  unfold w1VariantCommonInitial w1PerturbDatum
  rw [hW]
  funext z
  rw [congrFun hW z]

/-- Any local active block is a selected profile of the same
total perturbation at its patched parameter, with uniform constants. -/
noncomputable def w1_variant_selected_of_active {M m ell : ℕ} {T U L R K A a : ℝ} {C : ℕ→ℝ}
    {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    (hT : 0<T) (hTU : T≤U) (hL : 1≤L)
    (B : Phase→ℝ) (h : Fin ell→Phase→ℝ) (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
    (u : BoundedContinuousFunction Phase ℝ) (he : ∀ z,u z=B z+∑ i,η i*h i z)
    (x : VariantDatumRaw) (Φ : ℕ→ℝ→ℝ→Phase→Phase)
    (hx : IsFiniteVariantDatum M U α ρ χ x)
    (hi : variantDatumInitial x=w1PerturbDatum L B h η)
    (hφ : ∀ N≥2,IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile x N))) (Φ N))
    (htr : ∀ N≥2,∀ t∈fixedTimeInterval U,∀ z,variantDatumProfile x N t z=w1PerturbDatum L B h η (Φ N 0 t z))
    (hLip : ∀ N≥2,∀ t,LipschitzWith (K*L).toNNReal (variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t))
    (hE : ∀ N≥2,∀ t∈fixedTimeInterval U,∀ y,‖variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t y‖≤R)
    (hcap : ∀ N≥2,∀ t∈fixedTimeInterval U,∀ z,‖variantDatumProfile x N t z‖≤A*w1PhaseWeight z) :
    W1VariantSelectedProfile M T L R K A ((3+3*C 1)*L) α ρ χ u := by
  have hsub : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  refine ⟨x,Φ,w1_variant_finite_datum_restrict hT hTU hx,hi.trans (w1_variant_common_initial_active L u B h η he).symm,
    hφ,?_,hLip,fun N hN t ht y=>hE N hN t (hsub ht) y,fun N hN t ht z=>hcap N hN t (hsub ht) z,?_⟩
  · intro N hN t ht z
    rw [hi]
    exact htr N hN t (hsub ht) z
  · rw [hi]
    intro z w
    have hd : Differentiable ℝ (fun q=>Real.log (w1PerturbDatum L B h η q)) :=
      ((w1_perturb_contDiff H η L).differentiable (by norm_num)).log
        (fun q=>((w1_perturb_initial_mass H η hη L).2.1 q).ne')
    rw [←Real.norm_eq_abs]
    apply convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _=>hd q) _ (mem_univ w) (mem_univ z)
    intro q _
    have H' := w1_perturb_log_deriv H η hη L q
    rw [abs_of_nonneg (zero_le_one.trans hL)] at H'
    exact H'.trans (by nlinarith [H.const_nonneg 1])

end RieszChaos.ProofsB
