module
public import RepulsiveChaos.Step.Comparison.Defs
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical
open scoped ENNReal

theorem small_geometry_mono {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    {C C' : ℝ} {K K' : ℕ} (hL : 1 ≤ logScale N) (hC : C ≤ C') (hK : K ≤ K') (hC0 : 0 ≤ C)
    (h : SmallStepGeometry s S C K) : SmallStepGeometry s S C' K' := by
  have hLn := zero_le_one.trans hL
  have hp := pow_le_pow_right₀ hL hK
  have hCK : C*logScale N^K ≤ C'*logScale N^K' :=
    mul_le_mul hC hp (by positivity) (hC0.trans hC)
  obtain ⟨hwhole,hdis,hsize,hspeed,hpos,href,hphys,hext⟩ := h
  refine ⟨hwhole,hdis,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (hsize i hi).trans (mul_le_mul_of_nonneg_right hC hLn)
  · intro i hi t ht
    exact (hspeed i hi t ht).trans (mul_le_mul_of_nonneg_right hC hLn)
  · intro back i hi t ht
    exact (hpos back i hi t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by unfold spacingD; positivity)) (by unfold scatterS; positivity))
  · intro back i hi
    obtain ⟨hI,hb⟩ := href back i hi
    refine ⟨hI,hb.trans ?_⟩
    rw [mul_right_comm C,mul_right_comm C']
    exact mul_le_mul_of_nonneg_right hCK (by unfold spacingD; positivity)
  · intro i hi
    obtain ⟨hI,hb⟩ := hphys i hi
    refine ⟨hI,hb.trans ?_⟩
    rw [mul_right_comm C,mul_right_comm C']
    exact mul_le_mul_of_nonneg_right hCK (by unfold spacingD; positivity)
  · intro i hi j hj he
    obtain ⟨hI,hb⟩ := hext i hi j hj he
    exact ⟨hI,hb.trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg _))⟩

theorem edge_prices_mono {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (back : Bool)
    {C C' : ℝ} {K K' : ℕ} (hL : 1 ≤ logScale N) (hC : C ≤ C') (hK : K ≤ K') (hC0 : 0 ≤ C)
    (h : EdgePrices s S back C K) : EdgePrices s S back C' K' := by
  unfold EdgePrices at *
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨h₁.trans ?_,h₂,h₃⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_right₀ hL hK) (by positivity) (hC0.trans hC))
    (by unfold spacingD; positivity)

/-- SM1: monotone constants. -/
theorem geometric_output_mono {N : ℕ} (hN : 2 ≤ N) (s : PhysicalStep N) (S : Finset (Fin N))
    {C C' : ℝ} {K K' : ℕ} (hC : C ≤ C') (hK : K ≤ K') (hC0 : 0 ≤ C)
    (h : GeometricStepOutput s S C K) : GeometricStepOutput s S C' K' := by
  have hL := outer_logScale_one_le hN
  have hLn : 0 ≤ logScale N := by linarith
  have hCK : C*logScale N^K ≤ C'*logScale N^K' :=
    mul_le_mul hC (pow_le_pow_right₀ hL hK) (by positivity) (hC0.trans hC)
  obtain ⟨hlarge,hcard,hsmall,hprice,hcontact,hvir⟩ := h
  refine ⟨hlarge.trans (mul_le_mul_of_nonneg_right hC (by unfold likelihoodScale; positivity)),
    hcard.trans (mul_le_mul_of_nonneg_right hCK (by unfold likelihoodScale; positivity)),
    small_geometry_mono s S hL hC hK hC0 hsmall,
    fun back => edge_prices_mono s S back hL hC hK hC0 (hprice back),hcontact,?_⟩
  intro i hi
  exact (hvir i hi).trans (mul_le_mul_of_nonneg_right hCK (by unfold scatterS spacingD; positivity))

theorem internalEdges_mono {N : ℕ} (s : PhysicalStep N) {S S' : Finset (Fin N)} (hsub : S' ⊆ S) :
    internalEdges s S' ⊆ internalEdges s S := by
  unfold internalEdges
  intro e he
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp he
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1,hsub h2⟩,hp⟩

theorem edgeRadius_nn {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) :
    0 ≤ edgeRadius s back e := by
  unfold edgeRadius
  apply Real.sInf_nonneg
  rintro r ⟨t,ht,rfl⟩
  unfold edgeRho
  exact (norm_nonneg _).trans (le_max_right _ _)

theorem edgeSpeed_nn {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) :
    0 ≤ edgeSpeed s back e := (norm_nonneg _).trans (le_max_left _ _)

theorem edgeImpulse_nn {N : ℕ} (s : PhysicalStep N) (back : Bool) (e : EdgeLabel N) :
    0 ≤ edgeImpulse s back e := by
  unfold edgeImpulse charge
  exact div_nonneg (by positivity) (mul_nonneg (edgeRadius_nn s back e) (edgeSpeed_nn s back e))

theorem edge_prices_restrict {N : ℕ} (s : PhysicalStep N) (S S' : Finset (Fin N))
    (back : Bool) (C : ℝ) (K : ℕ) (hsub : S' ⊆ S) (h : EdgePrices s S back C K) : EdgePrices s S' back C K := by
  have he := internalEdges_mono s hsub
  unfold EdgePrices at *
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨le_trans (add_le_add ?_ ?_) h₁,fun e he' => h₂ e (he he'),fun e he' f hf' hne hs => h₃ e (he he') f (he hf') hne hs⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => div_nonneg (sq_nonneg _) (edgeSpeed_nn s back e))
  · let F (e f : EdgeLabel N) := spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e
    have hnn (e f : EdgeLabel N) : 0 ≤ F e f := by
      unfold F spacingD
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (edgeImpulse_nn s back e)) (edgeImpulse_nn s back f)) (edgeRadius_nn s back e)
    calc
      _ ≤ ∑ e ∈ internalEdges s S',∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),F e f :=
        Finset.sum_le_sum (fun e _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ he) (fun f _ _ => hnn e f))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => Finset.sum_nonneg (fun f _ => hnn e f))

theorem small_geometry_restrict {N : ℕ} (s : PhysicalStep N) (S S' : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hsub : S' ⊆ S) (hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S')
    (h : SmallStepGeometry s S C K) : SmallStepGeometry s S' C K := by
  obtain ⟨_,hdis,hsize,hspeed,hpos,href,hphys,hext⟩ := h
  exact ⟨hwhole,Finset.disjoint_of_subset_left hsub hdis,fun i hi => hsize i (hsub hi),fun i hi => hspeed i (hsub hi),
    fun back i hi => hpos back i (hsub hi),fun back i hi => href back i (hsub hi),fun i hi => hphys i (hsub hi),
    fun i hi j hj => hext i (hsub hi) j (hsub hj)⟩

theorem geometric_output_restrict {N : ℕ} (hN : 2 ≤ N) (s : PhysicalStep N) (S S' : Finset (Fin N)) (C C' : ℝ) (K K' : ℕ)
    (hC : 0 ≤ C) (hS : GeometricStepOutput s S C K) (hsub : S' ⊆ S)
    (hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S')
    (hcard : ((N-S'.card:ℕ):ℝ) ≤ C'*logScale N^K'*likelihoodScale s.δ N) :
    GeometricStepOutput s S' (max C C') (max K K') := by
  obtain ⟨hlarge,_,hsmall,hprice,hcontact,hvir⟩ :=
    geometric_output_mono hN s S (le_max_left C C') (le_max_left K K') hC hS
  have hL := outer_logScale_one_le hN
  have hC' : 0 ≤ C' := by
    by_contra! hn
    have hNp : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hh : C'*logScale N^K'*likelihoodScale s.δ N < 0 := by
      unfold likelihoodScale
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (pow_pos (by linarith) _)) (Real.rpow_pos_of_pos hNp _)
    linarith [show 0 ≤ ((N-S'.card:ℕ):ℝ) by positivity]
  have hc' := mul_le_mul (le_max_right C C') (pow_le_pow_right₀ hL (le_max_right K K')) (by positivity) (hC.trans (le_max_left _ _))
  exact ⟨hlarge,hcard.trans (mul_le_mul_of_nonneg_right hc' (by unfold likelihoodScale; positivity)),
    small_geometry_restrict s S S' _ _ hsub hwhole hsmall,fun back => edge_prices_restrict s S S' back _ _ hsub (hprice back),
    fun back i hi => hcontact back i (hsub hi),hvir⟩

theorem stepAbsoluteError_mono {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N) (S S' : Finset (Fin N)) (hS : S' ⊆ S) (back : Bool) :
    stepAbsoluteError χ s S' back ≤ stepAbsoluteError χ s S back := by
  unfold stepAbsoluteError
  apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
  let F (i j : Fin N) := ∫ t in Icc s.a s.b,
      |centredScore s.f (nearForce χ s.δ s.σ N) t (physical s t i) (physical s t j)-
        centredScore s.f (nearForce χ s.δ s.σ N) t (refStep s back t i) (refStep s back t j)|
  have hF (i j : Fin N) : 0 ≤ F i j := integral_nonneg (fun _ => abs_nonneg _)
  calc
    _ ≤ ∑ i ∈ S',∑ j ∈ S.filter (fun j => i < j),F i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS) (fun j _ _ => hF i j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => Finset.sum_nonneg (fun j _ => hF i j))

end RepulsiveChaos.StepRest
