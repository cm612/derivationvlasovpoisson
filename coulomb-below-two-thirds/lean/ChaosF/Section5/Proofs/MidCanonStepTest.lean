module
public import ChaosF.Section5.Proofs.MidCanonGridLocal
public import ChaosF.Section5.Proofs.MidBTimeGrid


@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

theorem mid_B_grid_ends {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Inner) {T : ℝ} (ht : I.InTime T) :
    midBTime I ⟨0,by omega⟩=I.a ∧ midBTime I ⟨N^10,by omega⟩=I.b := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh := (future_step_scales N hN).2.2.2.2.2.2.2.1
  have hdist : I.b-I.a≤1 := by linarith [ht.length,hI.1]
  constructor
  · simp [midBTime,min_eq_right ht.order]
  · unfold midBTime
    simp only [Nat.cast_pow,div_self (pow_ne_zero _ hn.ne')]
    exact min_eq_left (by linarith)

theorem mid_grid_at_law {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (I : Step N) (ht : I.InTime E.T) (back : Bool) (t : ℝ) (ht' : t∈Icc I.a I.b) (a : ℝ)
    (G : Set (Config N)) (hG : SampleGood a 1 (productLaw E.f t N) G) :
    SampleGood a 1 (productLaw E.f (I.from' back) N) ((fun w : Config N=>fun i=>I.path E back t (w i)) ⁻¹' G) := by
  have hw (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
    ⟨by linarith [ht.start,hu.1,hE.data.pad_pos],by linarith [ht.stop,hu.2,hE.data.pad_pos]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',ht.order]
  let F := fun w : Config N=>fun i=>I.path E back t (w i)
  have hF : MeasurePreserving F (productLaw E.f (I.from' back) N) (productLaw E.f t N) :=
    characteristics_transport_proof hE.data hE.flow N (hw _ ht') (hw _ hf)
  refine ⟨hF.measurable hG.1,?_⟩
  rw [←preimage_compl]
  exact (le_of_eq (by rw [←hF.map_eq,Measure.map_apply hF.measurable hG.1.compl])).trans hG.2

theorem mid_sg_finite {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (Config N)) (a : ℝ) (H : ι→Set (Config N))
    (hH : ∀ j,SampleGood (a+1) 1 μ (H j)) (hcard : (Fintype.card ι:ℝ)≤Real.exp (likelihoodScale N)) :
    SampleGood a 1 μ (⋂ j∈(univ : Finset ι),H j) := by
  refine ⟨Finset.measurableSet_biInter _ (fun j _=>(hH j).1),?_⟩
  rw [show (⋂ j∈(univ : Finset ι),H j)ᶜ=⋃ j∈(univ : Finset ι),(H j)ᶜ by ext w; simp,one_mul]
  calc
    _ ≤ ∑ j∈(univ : Finset ι),μ (H j)ᶜ := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j∈(univ : Finset ι),ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) :=
      sum_le_sum fun j _=>by simpa only [one_mul] using (hH j).2
    _ = ENNReal.ofReal ((Fintype.card ι:ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by
      rw [sum_const,card_univ,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by rw [←Real.exp_add]; congr 2; ring

/-- All times in the time-average quadrature are tested at the
issuing product law; one unit of confidence pays the polynomial
number of quadrature nodes. -/
theorem mid_canon_step_test (a : ℝ) :
    ∃ N₀ : ℕ,∀ E : Env,∀ pad Cf cf : ℝ,E.Good pad Cf cf→∀ N≥N₀,2≤N→∀ I : Step N,I.Inner→I.InTime E.T→∀ back,
      ∀ Q : ℝ→Config N→Prop,
      (∀ t∈Icc I.a I.b,∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f t N) G ∧ ∀ w∈G,Q t w) →
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧
        ∀ w∈G,∀ j : Fin (N^10+1),Q (midBTime I j) (fun i=>I.path E back (midBTime I j) (w i)) := by
  obtain ⟨N₀,hN₀⟩ := polynomial_paid_by_confidence 11 1 (by norm_num)
  refine ⟨N₀,?_⟩
  intro E pad Cf cf hE N hNN hN I hI ht back Q hQ
  choose G hG hGQ using fun j : Fin (N^10+1)=>hQ (midBTime I j) (mid_B_grid_mem I hN ht.order j)
  let H := fun j : Fin (N^10+1)=>(fun w : Config N=>fun i=>I.path E back (midBTime I j) (w i)) ⁻¹' G j
  have hH (j : Fin (N^10+1)) : SampleGood (a+1) 1 (productLaw E.f (I.from' back) N) (H j) :=
    mid_grid_at_law hE I ht back _ (mid_B_grid_mem I hN ht.order j) (a+1) (G j) (hG j)
  have hcard : (univ : Finset (Fin (N^10+1))).card≤N^11 := by
    simp only [card_univ,Fintype.card_fin,pow_succ]
    have hn : 1≤N^10 := one_le_pow₀ (by omega)
    nlinarith only [Nat.mul_le_mul_left (N^10) hN,hn]
  have hcap : (((univ : Finset (Fin (N^10+1))).card:ℝ))≤Real.exp (likelihoodScale N) := by
    have h := hN₀ N hNN
    simp only [one_mul] at h
    exact (by exact_mod_cast hcard : (((univ : Finset (Fin (N^10+1))).card:ℝ))≤(N:ℝ)^11).trans h
  refine ⟨⋂ j∈(univ : Finset (Fin (N^10+1))),H j,mid_sg_finite _ a H hH (by simpa using hcap),?_⟩
  intro w hw j
  exact hGQ j _ (mem_iInter.mp (mem_iInter.mp hw j) (mem_univ _))

end ChaosF.Proofs
