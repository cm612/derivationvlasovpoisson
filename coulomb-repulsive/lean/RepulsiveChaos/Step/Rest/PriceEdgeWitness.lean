module
public import RepulsiveChaos.Step.Rest.PriceActualKeys
public import RepulsiveChaos.Step.Rest.PriceActiveTuples

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Chosen bin for a realized edge: upper endpoints comparable to actual
prices, and the deterministic product test has value one. -/
def EdgeBinWitness {N J : ℕ} (s : PhysicalStep N) (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (back : Bool) (e : EdgeLabel N) (k : PriceBin J) : Prop :=
  BinValid s.δ N A k ∧
  edgeRadius s back e≤binRadius s.δ N k ∧ binRadius s.δ N k≤2*edgeRadius s back e ∧
  edgeSpeed s back e≤binSpeed s.δ N k ∧ binSpeed s.δ N k≤2*edgeSpeed s back e ∧
  U k (physical s (stepLaunch s back) e.1) (physical s (stepLaunch s back) e.2)=1

theorem price_edge_witness {N J : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad Cd cd)
    (S : Finset (Fin N)) (C : ℝ) (K : ℕ) (hC : 0<C) (hS : SmallStepPreGeometry s S C K)
    (A : ℝ) (hA : 2*(1+4*C)≤A) (U : PriceBin J → Phase → Phase → ℝ) (back : Bool)
    (hBin : ∀ r u : ℝ, coreRadius s.δ N≤r → r≤(1+4*C)*logScale N*spacingD N →
      coreRadius s.δ N/spacingD N≤u → u≤(1+4*C)*logScale N → r/spacingD N≤u →
      ∃ k l : Fin J, let r' := coreRadius s.δ N*2^(k.val+1)
        let u' := (coreRadius s.δ N/spacingD N)*2^(l.val+1)
        r≤r' ∧ r'≤2*r ∧ u≤u' ∧ u'≤2*u ∧ r'≤2*spacingD N*u' ∧ 2*Cd*spacingD N≤u')
    (hHit : ∀ k : PriceBin J, BinValid s.δ N A k → ∀ z z', ‖z.2-z'.2‖≤binSpeed s.δ N k →
      (∃ t∈Icc s.a s.b,‖(s.φ t (stepLaunch s back) z).1-(s.φ t (stepLaunch s back) z').1‖≤binRadius s.δ N k) → U k z z'=1)
    (e : EdgeLabel N) (he : e∈internalEdges s S) :
    ∃ k : PriceBin J, EdgeBinWitness s A U back e k := by
  obtain ⟨hr,hrU,hu,huU⟩ := price_edge_size T pad Cd cd s hs S C K hC hS back e he
  obtain ⟨k,l,hkr,hkr',hlu,hlu',hru,hsmall⟩ := hBin (edgeRadius s back e) (edgeSpeed s back e)
    hr hrU hu huU (le_max_right _ _)
  let b : PriceBin J := (k,l)
  have hL : 0≤logScale N := by linarith [step_logScale_one_le hs.1]
  have hD : 0<spacingD N := spacingD_pos (by have := hs.1;omega)
  have hvalid : BinValid s.δ N A b := by
    refine ⟨?_,?_,hru⟩
    · change coreRadius s.δ N*2^(k.val+1)≤_
      nlinarith [mul_le_mul_of_nonneg_right hA (mul_nonneg hL hD.le)]
    · change (coreRadius s.δ N/spacingD N)*2^(l.val+1)≤_
      nlinarith [mul_le_mul_of_nonneg_right hA hL]
  have hvel : ‖(physical s (stepLaunch s back) e.1).2-(physical s (stepLaunch s back) e.2).2‖≤binSpeed s.δ N b :=
    (le_max_left _ _ : pairSpeed (physical s (stepLaunch s back)) e.1 e.2≤edgeSpeed s back e).trans hlu
  have he' := internalEdges_mem s S he
  have hmin := (step_extrema_facts T pad Cd cd s hs back e he'.2.2.1.ne).1.1
  obtain ⟨t,ht,heq⟩ := hmin
  have hvis : ∃ t∈Icc s.a s.b,‖(s.φ t (stepLaunch s back) (physical s (stepLaunch s back) e.1)).1-
      (s.φ t (stepLaunch s back) (physical s (stepLaunch s back) e.2)).1‖≤binRadius s.δ N b := by
    refine ⟨t,ht,?_⟩
    change pairDist (refStep s back t) e.1 e.2≤_
    exact (le_max_right _ _).trans (heq.le.trans hkr)
  exact ⟨b,hvalid,hkr,hkr',hlu,hlu',hHit b hvalid _ _ hvel hvis⟩

/-- Common active tuple membership from a same-component support and a
realized visit. -/
theorem active_tuple_mem {N J : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (back : Bool)
    (a : PriceIndex N J) (hs : priceSupport a⊆S)
    (hc : ∀ j∈priceSupport a,sameComponent (physical s) s.a s.b (stepSide s.tuning N) (priceAnchor a) j)
    (hv : priceVisit s.δ N A U W a (physical s (stepLaunch s back))=1) :
    a∈activePriceTuples s S A U W back :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,hc,hv⟩

/-- Single edge: a candidate realizing its one-price upper coefficient. -/
theorem active_single_witness {N J : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (back : Bool)
    (e : EdgeLabel N) (he : e∈internalEdges s S) (k : PriceBin J)
    (hk : EdgeBinWitness s A U back e k)
    (hN : 2≤N) :
    ∃ a∈activePriceTuples s S A U W back, priceKey a=Sum.inl e ∧
      (edgeImpulse s back e)^2/edgeSpeed s back e≤priceCoeff s.δ N a := by
  obtain ⟨hi,hj,hij,hcomp⟩ := internalEdges_mem s S he
  obtain ⟨hkV,hkr,hkr',hku,hku',hvisit⟩ := hk
  let a : PriceIndex N J := .inl (e.1,e.2,k)
  have haV : PriceIndex.Valid s.δ N A a := ⟨hij.ne,hkV⟩
  refine ⟨a,active_tuple_mem s S A U W back a ?_ ?_ ?_,?_,?_⟩
  · intro i hi'
    have h : i=e.1 ∨ i=e.2 := by simpa [a,priceSupport] using hi'
    rcases h with rfl|rfl <;> assumption
  · intro j hj'
    have h : j=e.1 ∨ j=e.2 := by simpa [a,priceSupport] using hj'
    change sameComponent (physical s) s.a s.b (stepSide s.tuning N) e.1 j
    rcases h with rfl|rfl
    · exact (sameComponent_equiv _ _ _ _).refl _
    · exact hcomp
  · change priceVisit s.δ N A U W a _=1
    simp only [priceVisit,haV,if_true,a]
    exact hvisit
  · change Sum.inl (orderedEdge e.1 e.2)=Sum.inl e
    rw [orderedEdge_of_lt _ _ hij]
  · unfold edgeImpulse
    change (charge N/(edgeRadius s back e*edgeSpeed s back e))^2/edgeSpeed s back e≤onePrice (charge N) _ _
    have hr : 0<edgeRadius s back e := by
      -- minimum of a positive clamped radius; bin upper ≤ twice the actual radius
      have hc := coreRadius_pos (show 1≤N by omega) s.δ
      have hp : 0<binRadius s.δ N k := by unfold binRadius;positivity
      linarith
    have hu : 0<edgeSpeed s back e := by
      have hc := coreRadius_pos (show 1≤N by omega) s.δ
      have hD := spacingD_pos (by omega : 0<N)
      have hp : 0<binSpeed s.δ N k := by unfold binSpeed;positivity
      linarith
    exact onePrice_dominates _ _ _ _ _ hr hu hkr hku hkr' hku'

/-- Cross-price candidate for an ordered pair of distinct internal edges.
Shared and disjoint witnesses are encoded without losing their order. -/
theorem active_cross_witness {N J : ℕ} (T pad Cd cd : ℝ) (s : PhysicalStep N)
    (hs : s.Valid T pad Cd cd) (S : Finset (Fin N)) (C : ℝ) (K : ℕ) (hC : 0<C)
    (hS : SmallStepPreGeometry s S C K)
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ)
    (hUs : ∀ k z z',U k z z'=U k z' z)
    (hW : W=ballInd ((1+4*C)*spacingD N*logScale N)) (back : Bool)
    (e f : EdgeLabel N) (he : e∈internalEdges s S) (hf : f∈internalEdges s S)
    (hne : e≠f) (hcomp : edgesInSameComponent s e f)
    (k l : PriceBin J) (hk : EdgeBinWitness s A U back e k) (hl : EdgeBinWitness s A U back f l) :
    ∃ a∈activePriceTuples s S A U W back, priceKey a=Sum.inr (e,f) ∧
      spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e≤priceCoeff s.δ N a ∧
      (edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f≤logScale N^10*charge N*spacingD N → productFlag s.δ N a) := by
  obtain ⟨he1,he2,heLt,heComp⟩ := internalEdges_mem s S he
  obtain ⟨hf1,hf2,hfLt,hfComp⟩ := internalEdges_mem s S hf
  obtain ⟨hkV,hr,hr',hu,hu',hkHit⟩ := hk
  obtain ⟨hlV,hsR,hsR',hv,hv',hlHit⟩ := hl
  let Z := physical s (stepLaunch s back)
  let rel := sameComponent (physical s) s.a s.b (stepSide s.tuning N)
  have hrel := sameComponent_equiv (physical s) s.a s.b (stepSide s.tuning N)
  have hre (x : Fin N) (hx : x=e.1 ∨ x=e.2) : rel e.1 x := by
    rcases hx with rfl|rfl
    · exact hrel.refl _
    · exact heComp
  have hrf (x : Fin N) (hx : x=f.1 ∨ x=f.2) : rel e.1 x := by
    rcases hx with rfl|rfl
    · exact hcomp
    · exact hrel.trans hcomp hfComp
  have hmemE (x : Fin N) (hx : x=e.1 ∨ x=e.2) : x∈S := hx.elim (fun h => h.symm ▸ he1) (fun h => h.symm ▸ he2)
  have hmemF (x : Fin N) (hx : x=f.1 ∨ x=f.2) : x∈S := hx.elim (fun h => h.symm ▸ hf1) (fun h => h.symm ▸ hf2)
  have hN := hs.1
  have hD := spacingD_pos (by omega : 0<N)
  have hc := coreRadius_pos (by omega : 1≤N) s.δ
  have hbr (b : PriceBin J) : 0<binRadius s.δ N b := by unfold binRadius;positivity
  have hbu (b : PriceBin J) : 0<binSpeed s.δ N b := by unfold binSpeed;positivity
  have hr0 : 0<edgeRadius s back e := by linarith [hbr k]
  have hu0 : 0<edgeSpeed s back e := by linarith [hbu k]
  have hs0 : 0<edgeRadius s back f := by linarith [hbr l]
  have hv0 : 0<edgeSpeed s back f := by linarith [hbu l]
  have hprice : spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e≤
      twoPrice (spacingD N) (charge N) (binRadius s.δ N k) (binSpeed s.δ N k) (binRadius s.δ N l) (binSpeed s.δ N l) :=
    twoPrice_dominates _ _ _ _ _ _ _ _ _ _ hD.le hr0 hu0 hs0 hv0 hr hu hsR hv hr' hu' hsR' hv'
  have hprod : edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f≤logScale N^10*charge N*spacingD N →
      binRadius s.δ N k*binRadius s.δ N l*binSpeed s.δ N l≤8*logScale N^10*charge N*spacingD N := by
    intro hh
    calc
      _ ≤ (2*edgeRadius s back e)*(2*edgeRadius s back f)*(2*edgeSpeed s back f) := by
        exact mul_le_mul (mul_le_mul hr' hsR' (hbr l).le (by positivity)) hv'
          (hbu l).le (by positivity)
      _ = 8*(edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f) := by ring
      _ ≤ _ := by nlinarith
  rcases ordered_edges_split e f heLt hfLt hne with ⟨i,j,m,hij,him,hjm,heq,hfq⟩|⟨hij,hik,hjk,hjl⟩
  · have hE := orderedEdge_mem i j e heq
    have hF := orderedEdge_mem i m f hfq
    have hiE : i=e.1 ∨ i=e.2 := hE.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hjE : j=e.1 ∨ j=e.2 := hE.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have hmF : m=f.1 ∨ m=f.2 := hF.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have hUe : U k (Z i) (Z j)=1 := by
      rcases hE with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2];exact hkHit
      · rw [h1,h2,hUs];exact hkHit
    have hUf : U l (Z i) (Z m)=1 := by
      rcases hF with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1,h2];exact hlHit
      · rw [h1,h2,hUs];exact hlHit
    let a : PriceIndex N J := .inr (.inl (i,j,m,k,l))
    have haV : PriceIndex.Valid s.δ N A a := ⟨hij,him,hjm,hkV,hlV⟩
    refine ⟨a,active_tuple_mem s S A U W back a ?_ ?_ ?_,?_,hprice,hprod⟩
    · intro x hx
      have h : x=i ∨ x=j ∨ x=m := by simpa [a,priceSupport] using hx
      rcases h with rfl|rfl|rfl
      · exact hmemE _ hiE
      · exact hmemE _ hjE
      · exact hmemF _ hmF
    · intro x hx
      have h : x=i ∨ x=j ∨ x=m := by simpa [a,priceSupport] using hx
      change rel i x
      apply hrel.trans (hrel.symm (hre i hiE))
      rcases h with rfl|rfl|rfl
      · exact hre _ hiE
      · exact hre _ hjE
      · exact hrf _ hmF
    · simp only [priceVisit,haV,if_true,a]
      change U k (Z i) (Z j)*U l (Z i) (Z m)=1
      rw [hUe,hUf,one_mul]
    · change Sum.inr (orderedEdge i j,orderedEdge i m)=Sum.inr (e,f)
      rw [heq,hfq]
  · let a : PriceIndex N J := .inr (.inr (e.1,e.2,f.1,f.2,k,l))
    have haV : PriceIndex.Valid s.δ N A a := ⟨heLt.ne,hij,hik,hjk,hjl,hfLt.ne,hkV,hlV⟩
    have htun := hs.2.2.2.2.2.1
    have hd : 0<stepSide s.tuning N := mul_pos htun.1 hD
    have hdD : stepSide s.tuning N≤spacingD N := by unfold stepSide;exact mul_le_of_le_one_left hD.le htun.2.1
    have hL := step_logScale_one_le hN
    have hlaunch := launch_mem_step T pad Cd cd s hs back
    have hdiam := (component_geometry (physical s) s.a s.b (stepSide s.tuning N)
      hs.2.2.2.2.2.2.2.2.2.2.1.1 hd (particleFlow_cont_all _ _ _).continuousOn).2.2.2.2 e.1 f.1 hcomp
      (stepLaunch s back) (stepLaunch s back) hlaunch hlaunch
    have hprox : W (Z e.1) (Z f.1)=1 := by
      rw [hW]
      unfold ballInd
      apply if_pos
      have hsize := hS.2.2.1 e.1 he1
      nlinarith [mul_le_mul_of_nonneg_left hsize (show 0≤4*stepSide s.tuning N by positivity),
        mul_le_mul_of_nonneg_right hdD (show 0≤4*C*logScale N by positivity),
        mul_pos hD (show 0<logScale N by linarith)]
    refine ⟨a,active_tuple_mem s S A U W back a ?_ ?_ ?_,?_,hprice,hprod⟩
    · intro x hx
      have h : x=e.1 ∨ x=e.2 ∨ x=f.1 ∨ x=f.2 := by simpa [a,priceSupport] using hx
      rcases h with rfl|rfl|rfl|rfl <;> assumption
    · intro x hx
      have h : x=e.1 ∨ x=e.2 ∨ x=f.1 ∨ x=f.2 := by simpa [a,priceSupport] using hx
      change rel e.1 x
      rcases h with rfl|rfl|rfl|rfl
      · exact hrel.refl _
      · exact heComp
      · exact hcomp
      · exact hrel.trans hcomp hfComp
    · simp only [priceVisit,haV,if_true,a]
      change U k (Z e.1) (Z e.2)*U l (Z f.1) (Z f.2)*W (Z e.1) (Z f.1)=1
      rw [hkHit,hlHit,hprox];norm_num
    · change Sum.inr (orderedEdge e.1 e.2,orderedEdge f.1 f.2)=Sum.inr (e,f)
      rw [orderedEdge_of_lt _ _ heLt,orderedEdge_of_lt _ _ hfLt]

end RepulsiveChaos.StepRest
