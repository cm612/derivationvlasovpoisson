module
public import RepulsiveChaos.Step.Rest.PriceCandidateCount
public import RepulsiveChaos.Step.Rest.PreGeometry

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- All candidate witnesses whose visit is true, contained in a single
retained physical component. Keeping all possible bins avoids any
measurable selection of the actual minimising pair radius. -/
noncomputable def activePriceTuples {N J : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ) (W : Phase → Phase → ℝ) (back : Bool) :
    Finset (PriceIndex N J) :=
  Finset.univ.filter fun a => priceSupport a⊆S ∧
    (∀ j∈priceSupport a,sameComponent (physical s) s.a s.b (stepSide s.tuning N) (priceAnchor a) j) ∧
    priceVisit s.δ N A U W a (physical s (stepLaunch s back))=1

/-- O(L⁸) multiplicity of all bins/tuples at any label. -/
theorem active_price_multiplicity {N J : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (C : ℝ) (K : ℕ) (hC : 0<C) (hN : 2≤N) (hJ : (J:ℝ)≤5*logScale N)
    (hS : SmallStepPreGeometry s S C K) (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (W : Phase → Phase → ℝ) (back : Bool) (i : Fin N) :
    (((activePriceTuples s S A U W back).filter (fun a => i∈priceSupport a)).card:ℝ)≤
      (25*C^2+625*C^3+625*C^4)*logScale N^8 := by
  let B := (activePriceTuples s S A U W back).filter (fun a => i∈priceSupport a)
  let R := componentLabels (physical s) s.a s.b (stepSide s.tuning N) i
  let L := logScale N
  have hL : 1≤L := step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  by_cases h : i∈S
  · have hsupp (a : PriceIndex N J) (ha : a∈B) : priceSupport a⊆R := by
      obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
      have hcomp := (Finset.mem_filter.mp ha).2.2.1
      intro j hj
      have he := sameComponent_equiv (physical s) s.a s.b (stepSide s.tuning N)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans (he.symm (hcomp i hi)) (hcomp j hj)⟩
    have hcard : (B.card:ℝ)≤(R.card:ℝ)^2*(J:ℝ)^2+(R.card:ℝ)^3*(J:ℝ)^4+(R.card:ℝ)^4*(J:ℝ)^4 := by
      exact_mod_cast price_candidate_count R B hsupp
    have hR : (R.card:ℝ)≤C*L := (by
      exact_mod_cast Nat.le_add_right R.card ((componentCubes (physical s) s.a s.b (stepSide s.tuning N) i).ncard)
      : (R.card:ℝ)≤(componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ)).trans (hS.2.2.1 i h)
    refine hcard.trans ?_
    calc
      _ ≤ (C*L)^2*(5*L)^2+(C*L)^3*(5*L)^4+(C*L)^4*(5*L)^4 := by gcongr
      _ = 25*C^2*L^4+625*C^3*L^7+625*C^4*L^8 := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 4≤8)) (show 0≤25*C^2 by positivity),
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 7≤8)) (show 0≤625*C^3 by positivity)]
  · have he : B=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact h ((Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1 (Finset.mem_filter.mp ha).2)
    change (B.card:ℝ)≤_
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

theorem active_price_select {N J : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (C : ℝ) (K : ℕ) (hC : 0<C) (hN : 2≤N) (hJ : (J:ℝ)≤5*logScale N)
    (hS : SmallStepPreGeometry s S C K) (A : ℝ) (U : PriceBin J → Phase → Phase → ℝ)
    (W : Phase → Phase → ℝ) (hU : ∀ b z z',0≤U b z z' ∧ U b z z'≤1)
    (hW : ∀ z z',0≤W z z' ∧ W z z'≤1)
    (back : Bool) (mV mB : ℝ) (n : ℕ)
    (hTestV : TupleBudget priceSupport (fun a => priceValue s.δ N A U W a (physical s (stepLaunch s back))) mV n 4)
    (hTestB : TupleBudget priceSupport (fun a => priceBadFlag s.δ N A U W a (physical s (stepLaunch s back))) mB n 4) :
    let E := activePriceTuples s S A U W back
    ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      ((S.card-S'.card:ℕ):ℝ)≤C*logScale N*(2*Real.exp 1*mB+8*(n:ℝ)) ∧
      (∀ a∈E,priceSupport a⊆S' → priceCoeff s.δ N a≤spacingD N/likelihoodScale s.δ N ∧ ¬productFlag s.δ N a) ∧
      (∑ a∈E.filter (fun a => priceSupport a⊆S'),priceCoeff s.δ N a)≤
        2*Real.exp 1*mV+8*(n:ℝ)*(((25*C^2+625*C^3+625*C^4)*logScale N^8)*(spacingD N/likelihoodScale s.δ N)) := by
  intro E
  let Z := physical s (stepLaunch s back)
  let v := fun a : PriceIndex N J => priceValue s.δ N A U W a Z
  let b := fun a : PriceIndex N J => priceBadFlag s.δ N A U W a Z
  let thresh := spacingD N/likelihoodScale s.δ N
  let mult := (25*C^2+625*C^3+625*C^4)*logScale N^8
  have hL := step_logScale_one_le hN
  have hL0 : 0≤logScale N := by linarith
  have hthresh : 0≤thresh := by unfold thresh spacingD likelihoodScale;positivity
  have hmult : 0≤mult := by unfold mult;positivity
  have hv0 (a : PriceIndex N J) : 0≤v a := mul_nonneg (priceCoeff_nonneg s.δ (by omega) a) (priceVisit_range s.δ A U W hU hW a Z).1
  have hb0 (a : PriceIndex N J) : 0≤b a ∧ b a≤1 := by unfold b priceBadFlag;split_ifs;exact priceVisit_range s.δ A U W hU hW a Z;norm_num
  have hanchor (a : PriceIndex N J) (_ : a∈E) : priceAnchor a∈priceSupport a := priceAnchor_mem a
  have hsupp (a : PriceIndex N J) (ha : a∈E) : priceSupport a⊆S := (Finset.mem_filter.mp ha).2.1
  have hcomp (a : PriceIndex N J) (ha : a∈E) (i : Fin N) (hi : i∈priceSupport a) :
      sameComponent (physical s) s.a s.b (stepSide s.tuning N) (priceAnchor a) i := (Finset.mem_filter.mp ha).2.2.1 i hi
  have hvisit (a : PriceIndex N J) (ha : a∈E) : priceVisit s.δ N A U W a Z=1 := (Finset.mem_filter.mp ha).2.2.2
  have hval (a : PriceIndex N J) (ha : a∈E) : v a=priceCoeff s.δ N a := by unfold v priceValue;rw [hvisit a ha,mul_one]
  have hflag (a : PriceIndex N J) (ha : a∈E) (h : thresh<v a) : b a=1 := by
    rw [hval a ha] at h
    unfold b priceBadFlag
    rw [if_pos (Or.inl h),hvisit a ha]
  obtain ⟨S',hsub,hwhole,hdel,hgood,hsum⟩ := tuple_price_select s S C K hC.le hS hL0 E priceSupport priceAnchor
    v b mV mB thresh mult n 4 hthresh hmult hv0 hb0 hanchor hsupp hcomp
    (active_price_multiplicity s S C K hC hN hJ hS A U W back) hflag hTestV hTestB
  refine ⟨S',hsub,hwhole,by convert hdel using 1 <;> ring,?_,?_⟩
  · intro a ha hsa
    obtain ⟨h1,h2⟩ := hgood a ha hsa
    have ht : priceCoeff s.δ N a≤thresh := by simpa [hval a ha] using h1
    refine ⟨ht,?_⟩
    intro hf
    have he : b a=1 := by unfold b priceBadFlag;rw [if_pos (Or.inr hf),hvisit a ha]
    rw [he] at h2;linarith
  · have he : (∑ a∈E.filter (fun a => priceSupport a⊆S'),priceCoeff s.δ N a) =
        ∑ a∈E.filter (fun a => priceSupport a⊆S'),v a :=
      Finset.sum_congr rfl fun a ha => (hval a (Finset.mem_filter.mp ha).1).symm
    rw [he]
    convert hsum using 1 <;> ring

end RepulsiveChaos.StepRest
