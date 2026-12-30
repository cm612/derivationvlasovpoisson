module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MktMass
public import ChaosF.Section7.Proofs.ArrVisitMean
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.Proofs.OutSmallBallTail

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Near-past test: the second mark makes a visit at radius v and
relative speed w during the prescribed step window. The first mark
may additionally lie in any permitted measurable tube. -/
def w1NearPast (F : Pred) (s a b v w : ℝ) (x y : Phase) : Prop :=
  ∃ t∈Icc a b,‖(F.E.φ t s x).1-(F.E.φ t s y).1‖≤v ∧
    ‖(F.E.φ t s x).2-(F.E.φ t s y).2‖≤w

set_option maxHeartbeats 500000 in
theorem w1_near_past_pair_meas (F : Pred) (s a b v w : ℝ) (pad Cf cf : ℝ)
    (hE : F.E.Good pad Cf cf) (hs : s∈paddedWindow F.E.T pad)
    (hI : Icc a b⊆paddedWindow F.E.T pad) :
    MeasurableSet {x : Fin 2→Phase | w1NearPast F s a b v w (x 0) (x 1)} := by
  let g : (Fin 2→Phase)→Phase×Phase := fun x=>(x 0,x 1)
  let A : Set (Phase×Phase) := {x | w1NearPast F s a b v w x.1 x.2}
  have hg : Measurable g := (measurable_pi_apply (0:Fin 2)).prodMk (measurable_pi_apply (1:Fin 2))
  have hA : MeasurableSet A := mkt_visit_meas hE.flow hs a b v w hI
  change MeasurableSet (g ⁻¹' A)
  exact hA.preimage hg

set_option maxHeartbeats 750000 in
/-- Conditional two-mark probability and simultaneous disjoint-pair tail.
No fine-offset perturbation touches either past mark. -/
theorem w1_near_past_tail (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s a b v w : ℝ),N₀≤N→
      F.Setup s P Bs T pad Cf cf N→F.α≤a→a≤b→b≤F.α+scTau N→0<v→0<w→v≤(b-a)*w→
      ∀ (A : Finset (Set Phase)) (B : ℝ),0≤B→
      (∀ U∈A,MeasurableSet U ∧ RepulsiveChaos.markLaw F.E.f s U≤ENNReal.ofReal B)→
      ∀ t : ℕ,productLaw F.E.f s N {Z | ∃ M : Fin t→Fin 2→Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e,∃ U∈A,
          Z (M e 0)∈U ∧ w1NearPast F s a b v w (Z (M e 0)) (Z (M e 1))}≤
      ENNReal.ofReal ((C*(A.card:ℝ)*(N:ℝ)^2*(b-a)*v^2*(w*min 1 (w^3))*B)^t/t.factorial) := by
  obtain ⟨C,hC,N₀,hfib⟩ := mkt_fibre P hP Bs T pad Cf cf
  obtain ⟨Np,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C,hC,N₀+Np,?_⟩
  intro F N s a b v w hN hF ha hab hb hv hw hvw A B hB hA t
  have hτpad := (hpad F N s (by omega) hF).1
  let μ := RepulsiveChaos.markLaw F.E.f s
  let V := ⋃ U∈A,U
  have hV : MeasurableSet V := A.measurableSet_biUnion fun U hU=>(hA U hU).1
  have hVm : μ V≤ENNReal.ofReal ((A.card:ℝ)*B) := by
    calc
      _ ≤ ∑ U∈A,μ U := measure_biUnion_finset_le _ _
      _ ≤ ∑ _U∈A,ENNReal.ofReal B := Finset.sum_le_sum fun U hU=>(hA U hU).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  have hs : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.env.data.pad_pos,hF.ok.start,hF.mem.1],by linarith [hF.env.data.pad_pos,hF.ok.stop,hF.mem.2]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s hs).1
  let X := {p : Fin 2→Phase | p 0∈V ∧ w1NearPast F s a b v w (p 0) (p 1)}
  have ha' : Icc a b⊆paddedWindow F.E.T pad := by
    intro x hx
    exact ⟨by linarith [hF.ok.start,hF.env.data.pad_pos,hx.1],
      by linarith [hF.ok.start,hF.ok.stop,hF.ok.order,hF.env.data.pad_pos,hτpad,hx.2,hb]⟩
  -- The same measurable visit predicate as in the ordinary tuple tree.
  have hm : MeasurableSet {p : Fin 2→Phase | w1NearPast F s a b v w (p 0) (p 1)} :=
    w1_near_past_pair_meas F s a b v w pad Cf cf hF.env hs ha'
  have hX : MeasurableSet X := (hV.preimage (measurable_pi_apply 0)).inter hm
  let Q := C*(b-a)*v^2*(w*min 1 (w^3))
  have hQ : 0≤Q := by unfold Q; positivity
  have hcond (x : Phase) : μ {y | w1NearPast F s a b v w x y}≤ENNReal.ofReal Q :=
    hfib F N s a b v w x (by omega) hF ha hab hb hv hw hvw
  have hmass := arr_visit_fin_two μ (w1NearPast F s a b v w) (ENNReal.ofReal Q) V hV hm hcond
  let M := C*(A.card:ℝ)*(N:ℝ)^2*(b-a)*v^2*(w*min 1 (w^3))*B
  have hM : 0≤M := by unfold M; positivity
  have hmean : (N:ℝ≥0∞)^2*(Measure.pi fun _ : Fin 2=>μ) X≤ENNReal.ofReal M := by
    refine (mul_le_mul_of_nonneg_left (hmass.trans (mul_le_mul_of_nonneg_left hVm bot_le)) bot_le).trans_eq ?_
    have hEq : M=(N:ℝ)^2*(Q*((A.card:ℝ)*B)) := by unfold M Q; ring
    rw [hEq,ENNReal.ofReal_mul (by positivity : 0≤(N:ℝ)^2),
      ENNReal.ofReal_mul hQ,ENNReal.ofReal_pow (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine (measure_mono ?_).trans (out_small_tail (by decide : 0<2) μ X hX M hM hmean t)
  rintro Z ⟨I,hI,h⟩
  refine ⟨I,hI,?_⟩
  intro e
  obtain ⟨U,hU,hZ,hp⟩ := h e
  exact ⟨mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨hU,hZ⟩⟩,hp⟩

set_option maxHeartbeats 750000 in
/-- Simultaneous polynomial catalogue test for the past pair. The
additive one is retained, and the total deletion costs only polylog p. -/
theorem w1_near_past_batch (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) (g : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s t₁ t₂ v w : ℝ),N₀≤N→
      F.Setup s P Bs T pad Cf cf N→F.α≤t₁→t₁≤t₂→t₂≤F.α+scTau N→0<v→0<w→v≤(t₂-t₁)*w→
      ∀ (G : Finset (Set Phase)) (B : ℝ),G.card≤N^g→0≤B→
      (∀ U∈G,MeasurableSet U ∧ RepulsiveChaos.markLaw F.E.f s U≤ENNReal.ofReal B)→
      ∃ H : Set (Config N),SampleGood a 1 (productLaw F.E.f s N) H ∧
        ∀ Z∈H,∃ D : Finset (Fin N),(D.card:ℝ)≤C*logScale N*likelihoodScale N ∧
          ∀ U∈G,∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
          (∀ e,Z (M e 0)∈U ∧ w1NearPast F s t₁ t₂ v w (Z (M e 0)) (Z (M e 1)) ∧ ∀ i,M e i∉D)→
          (k:ℝ)≤C*logScale N*(1+(N:ℝ)^2*(t₂-t₁)*v^2*(w*min 1 (w^3))*B) := by
  obtain ⟨A,hA,N₁,hTail⟩ := w1_near_past_tail P hP Bs T pad Cf cf
  obtain ⟨C,hC,N₂,hBatch⟩ := arr_batch_test a A ha hA 0 g 2
  refine ⟨C,hC,N₁+N₂,?_⟩
  intro F N s t₁ t₂ v w hN hF ht₁ ht₂ htτ hv hw hvw G B hG hB hBG
  let M := (N:ℝ)^2*(t₂-t₁)*v^2*(w*min 1 (w^3))*B
  have hM : 0≤M := by unfold M; positivity
  let Q := fun (Z : Config N) (U : Set Phase) (I : Fin 2→Fin N)=>Z (I 0)∈U ∧
    w1NearPast F s t₁ t₂ v w (Z (I 0)) (Z (I 1))
  have H := hBatch N (by omega) hF.two (1+M) (by linarith) (Set Phase) G hG (productLaw F.E.f s N) Q
  have htest : ∀ U⊆G,∀ n : ℕ, (productLaw F.E.f s N) {Z | ∃ I : Fin n→Fin 2→Fin N,
      Function.Injective (Function.uncurry I) ∧ ∀ e,∃ E∈U,Q Z E (I e)}≤
      ENNReal.ofReal ((A*logScale N^0*(U.card:ℝ)*(1+M))^n/n.factorial) := by
    intro U hU n
    have h := hTail F N s t₁ t₂ v w (by omega) hF ht₁ ht₂ htτ hv hw hvw U B hB
      (fun E hE=>hBG E (hU hE)) n
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_zero,mul_one]
    have hEq : A*(U.card:ℝ)*(N:ℝ)^2*(t₂-t₁)*v^2*(w*min 1 (w^3))*B=A*(U.card:ℝ)*M := by unfold M; ring
    rw [hEq]
    gcongr
    linarith

  obtain ⟨H₀,hH₀,hg⟩ := H htest
  refine ⟨H₀,hH₀,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hd⟩ := hg Z hZ
  refine ⟨D,by simpa only [zero_add,pow_one] using hD,?_⟩
  intro U hU k I hI h
  simpa only [zero_add,pow_one,M] using hd U hU k I hI (fun e=>⟨⟨(h e).1,(h e).2.1⟩,(h e).2.2⟩)

end ChaosF.Proofs
