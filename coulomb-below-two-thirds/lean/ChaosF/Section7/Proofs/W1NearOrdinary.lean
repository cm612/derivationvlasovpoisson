module
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.OutSmallBallTail

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

/-- Simultaneous ordinary mark counts in a polynomial catalogue,
with deletions rather than an additive p error in each individual
tube. This is the one-label case of the batch argument. -/
theorem w1_near_ordinary_batch (a : ℝ) (ha : 0<a) (g : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (A : Finset (Set Phase)) (B : ℝ),
      A.card≤N^g→0≤B→(∀ U∈A,MeasurableSet U ∧ μ U≤ENNReal.ofReal B)→
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>μ) G ∧
        ∀ Z∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N*likelihoodScale N ∧
          ∀ U∈A,(((Finset.univ\D).filter fun i=>Z i∈U).card:ℝ)≤C*logScale N*(1+N*B) := by
  obtain ⟨C,hC,N₀,hbatch⟩ := arr_batch_test a 1 ha one_pos 0 g 1
  refine ⟨C,hC,N₀,?_⟩
  intro N hN h₂ μ hμ A B hA hB hmass
  let Q := fun (Z : Config N) (U : Set Phase) (p : Fin 1→Fin N)=>Z (p 0)∈U
  have hNB : 0≤(N:ℝ)*B := by positivity
  have H := hbatch N hN h₂ (1+N*B) (by linarith) (Set Phase) A hA (Measure.pi fun _ : Fin N=>μ) Q
  have htest : ∀ A'⊆A,∀ t : ℕ,
      (Measure.pi fun _ : Fin N=>μ) {Z | ∃ M : Fin t→Fin 1→Fin N,Function.Injective (Function.uncurry M) ∧
        ∀ e,∃ U∈A',Q Z U (M e)}≤
        ENNReal.ofReal ((1*logScale N^0*(A'.card:ℝ)*(1+N*B))^t/t.factorial) := by
    intro A' hA' t
    let V := ⋃ U∈A',U
    have hVm : MeasurableSet V := A'.measurableSet_biUnion fun U hU=>(hmass U (hA' hU)).1
    have hV : μ V≤ENNReal.ofReal ((A'.card:ℝ)*B) := by
      calc
        _ ≤ ∑ U∈A',μ U := measure_biUnion_finset_le _ _
        _ ≤ ∑ U∈A',ENNReal.ofReal B := Finset.sum_le_sum fun U hU=>(hmass U (hA' hU)).2
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    let X : Set (Fin 1→Phase) := {x | x 0∈V}
    have hX : MeasurableSet X := hVm.preimage (measurable_pi_apply 0)
    have hXmass : (Measure.pi fun _ : Fin 1=>μ) X=μ V := (measurePreserving_eval (fun _ : Fin 1=>μ) 0).measure_preimage hVm.nullMeasurableSet
    let M := (A'.card:ℝ)*(N:ℝ)*B
    have hM : 0≤M := by unfold M; positivity
    have hmean : (N:ℝ≥0∞)^1*(Measure.pi fun _ : Fin 1=>μ) X≤ENNReal.ofReal M := by
      rw [pow_one,hXmass]
      refine (mul_le_mul_of_nonneg_left hV bot_le).trans_eq ?_
      have he : M=(N:ℝ)*((A'.card:ℝ)*B) := by unfold M; ring
      rw [he,ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)),ENNReal.ofReal_natCast]
    refine (measure_mono ?_).trans ((out_small_tail one_pos μ X hX M hM hmean t).trans ?_)
    · rintro Z ⟨I,hI,h⟩
      exact ⟨I,hI,fun e=>by obtain ⟨U,hU,hz⟩ := h e; exact mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨hU,hz⟩⟩⟩
    · apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero,mul_one,one_mul]
      have he : M=(A'.card:ℝ)*((N:ℝ)*B) := by unfold M; ring
      rw [he]
      gcongr
      linarith
  obtain ⟨G,hG,hg⟩ := H htest
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hd⟩ := hg Z hZ
  refine ⟨D,by simpa only [zero_add,pow_one] using hD,?_⟩
  intro U hU
  let S := (Finset.univ\D).filter fun i=>Z i∈U
  let M : Fin S.card→Fin 1→Fin N := fun e _=>S.equivFin.symm e
  have hM : Function.Injective (Function.uncurry M) := by
    intro x y h
    apply Prod.ext
    · apply S.equivFin.symm.injective
      exact Subtype.ext h
    · exact Subsingleton.elim _ _
  have ht (e : Fin S.card) : Q Z U (M e) ∧ ∀ i,M e i∉D := by
    have h := Finset.mem_filter.mp (S.equivFin.symm e).property
    exact ⟨h.2,fun _=>(Finset.mem_sdiff.mp h.1).2⟩
  simpa only [zero_add,pow_one] using hd U hU S.card M hM ht

end ChaosF.Proofs
