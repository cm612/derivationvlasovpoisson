module
public import RepulsiveChaos.Step.Rest.PriceEdgeWitness
public import RepulsiveChaos.Step.Rest.Monotonicity

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem pregeometry_restrict {N : ℕ} (s : PhysicalStep N) (S S' : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hsub : S'⊆S) (hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S')
    (hS : SmallStepPreGeometry s S C K) : SmallStepPreGeometry s S' C K := by
  obtain ⟨_,hd,hsize,hspeed,hdisp⟩ := hS
  exact ⟨hwhole,Finset.disjoint_of_subset_left hsub hd,fun i hi => hsize i (hsub hi),
    fun i hi => hspeed i (hsub hi),fun back i hi => hdisp back i (hsub hi)⟩

theorem active_price_restrict {N J : ℕ} (s : PhysicalStep N) (S S' : Finset (Fin N))
    (hsub : S'⊆S) (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (back : Bool) :
    activePriceTuples s S' A U W back =
      (activePriceTuples s S A U W back).filter (fun a => priceSupport a⊆S') := by
  ext a
  simp only [activePriceTuples,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h; exact ⟨⟨h.1.trans hsub,h.2⟩,h.1⟩
  · rintro ⟨h,h'⟩; exact ⟨h',h.2⟩

/-- A realized candidate for each actual edge and ordered cross term.
The decoding map priceKey ensures the sum is counted without duplication. -/
theorem prices_from_witnesses {N J : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (S : Finset (Fin N)) (Cgeom : ℝ) (Kgeom : ℕ)
    (hC : 0<Cgeom) (hS : SmallStepPreGeometry s S Cgeom Kgeom)
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ)
    (hUs : ∀ k z z',U k z z'=U k z' z) (hW : W=ballInd ((1+4*Cgeom)*spacingD N*logScale N))
    (back : Bool) (hBin : ∀ e∈internalEdges s S,∃ k,EdgeBinWitness s A U back e k)
    (C : ℝ) (K : ℕ)
    (hGood : ∀ a∈activePriceTuples s S A U W back,
      priceCoeff s.δ N a≤spacingD N/likelihoodScale s.δ N ∧ ¬productFlag s.δ N a)
    (hSum : (∑ a∈activePriceTuples s S A U W back,priceCoeff s.δ N a)≤C*logScale N^K*spacingD N) :
    EdgePrices s S back C K := by
  let E := activePriceTuples s S A U W back
  have hcross (e f : EdgeLabel N) (he : e∈internalEdges s S) (hf : f∈internalEdges s S)
      (hne : e≠f) (hc : edgesInSameComponent s e f) :
      ∃ a∈E,priceKey a=Sum.inr (e,f) ∧
        spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e≤priceCoeff s.δ N a ∧
        (edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f≤logScale N^10*charge N*spacingD N → productFlag s.δ N a) := by
    obtain ⟨k,hk⟩ := hBin e he
    obtain ⟨l,hl⟩ := hBin f hf
    exact active_cross_witness T pad Cd cd s hs S Cgeom Kgeom hC hS A U W hUs hW back e f he hf hne hc k l hk hl
  have hwit (k : PriceKey N) (hk : k∈priceKeys s S) :
      ∃ a∈E,priceKey a=k ∧ keyWork s back k≤priceCoeff s.δ N a := by
    rcases k with e|⟨e,f⟩
    · have he : e∈internalEdges s S := by simpa [priceKeys] using hk
      obtain ⟨l,hl⟩ := hBin e he
      obtain ⟨a,ha,hkey,hprice⟩ := active_single_witness s S A U W back e he l hl hs.1
      exact ⟨a,ha,hkey,hprice⟩
    · have h : (e,f)∈((internalEdges s S).product (internalEdges s S)).filter
          (fun p => p.1≠p.2 ∧ edgesInSameComponent s p.1 p.2) := by simpa [priceKeys] using hk
      obtain ⟨hmem,hne,hcomp⟩ := Finset.mem_filter.mp h
      obtain ⟨he,hf⟩ := Finset.mem_product.mp hmem
      obtain ⟨a,ha,hkey,hprice,_⟩ := hcross e f he hf hne hcomp
      exact ⟨a,ha,hkey,hprice⟩
  choose a ha hkey hprice using fun k : ↥(priceKeys s S) => hwit k.val k.property
  have hinj : Function.Injective a := fun x y h => Subtype.ext ((hkey x).symm.trans (by rw [h,hkey y]))
  have hsum : (∑ k∈priceKeys s S,keyWork s back k)≤∑ q∈E,priceCoeff s.δ N q := by
    calc
      _ = ∑ k : ↥(priceKeys s S),keyWork s back k.val := by rw [← Finset.sum_attach];rfl
      _ ≤ ∑ k : ↥(priceKeys s S),priceCoeff s.δ N (a k) := Finset.sum_le_sum fun k _ => hprice k
      _ = ∑ q∈Finset.univ.image a,priceCoeff s.δ N q := by rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq;exact ha k)
        (fun q _ _ => priceCoeff_nonneg s.δ (by have := hs.1;omega) q)
  unfold EdgePrices
  refine ⟨?_,?_,?_⟩
  · rw [← priceKeys_sum];exact hsum.trans hSum
  · intro e he
    obtain ⟨l,hl⟩ := hBin e he
    obtain ⟨a,ha,hkey,hprice⟩ := active_single_witness s S A U W back e he l hl hs.1
    exact hprice.trans (hGood a ha).1
  · intro e he f hf hne hc
    obtain ⟨a,ha,hkey,hprice,hprod⟩ := hcross e f he hf hne.symm hc
    exact lt_of_not_ge fun h => (hGood a ha).2 (hprod h)

end RepulsiveChaos.StepRest
