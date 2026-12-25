module
public import ChaosF.Section5.Proofs.BallVisitFamilyTest
public import ChaosF.Section4.Proofs.FreeFlightMass
public import ChaosF.Section5.Proofs.VisitWeightAbstract

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

def ballVisitSet (y : ℝ) (Cs : Finset Pos) : Set Phase :=
  {z | InBalls y Cs z.1}

theorem ball_visit_set_meas (y : ℝ) (Cs : Finset Pos) : MeasurableSet (ballVisitSet y Cs) := by
  have he : ballVisitSet y Cs=⋃ c∈Cs,{z : Phase | ‖z.1-c‖≤y} := by
    ext z
    simp [ballVisitSet,InBalls]
  rw [he]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun c _=>measurableSet_le (by fun_prop) measurable_const)

/-- The union bound for the spatial marginal has the exact total
volume scale card(Cs) y³, with no velocity restriction. -/
theorem ball_visit_set_mass {T pad C c : ℝ} {f : ℝ→Phase→ℝ} (hf : ChaosData T pad C c f)
    {t y : ℝ} (ht : t∈paddedWindow T pad) (hy : 0<y) (Cs : Finset Pos) :
    (markLaw f t).real (ballVisitSet y Cs)≤coarseMassK C c*((Cs.card:ℝ)*y^3) := by
  have hK : 0≤coarseMassK C c := coarseMassK_nonneg C c hf.C_pos.le
  have he : ballVisitSet y Cs=⋃ c∈Cs,{z : Phase | ‖c-(z.1+(0:ℝ) • z.2)‖≤y} := by
    ext z
    simp [ballVisitSet,InBalls,zero_smul,add_zero,norm_sub_rev]
  have hh : markLaw f t (ballVisitSet y Cs)≤
      ENNReal.ofReal (coarseMassK C c*((Cs.card:ℝ)*y^3)) := by
    rw [he]
    calc
      _ ≤ ∑ x∈Cs,markLaw f t {z : Phase | ‖x-(z.1+(0:ℝ)•z.2)‖≤y} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _x∈Cs,ENNReal.ofReal (coarseMassK C c*y^3) := Finset.sum_le_sum fun x _=>free_ball_mass hf ht x 0 y hy
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by positivity))

/-- Occupancy estimates simultaneously for all prescribed unions. -/
theorem ball_visit_occupancy {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N K : ℕ} (hN : 2≤N) {a : ℝ} (ha : 0<a)
    (A : Finset Pos→Set α) (hA : ∀ Cs,MeasurableSet (A Cs)) :
    let P := Measure.pi (fun _ : Fin N=>μ)
    let n := ballVisitConfidence N K a
    ∃ G : Set (Fin N→α), MeasurableSet G ∧ P Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z∈G,∀ Cs∈ballVisitCatalogue N K,
        ((Finset.univ.filter (fun i=>Z i∈A Cs)).card:ℝ)≤2*Real.exp 1*(N:ℝ)*μ.real (A Cs)+2*(n:ℝ) := by
  intro P n
  let support := fun i : Fin N=>({i}:Finset (Fin N))
  let U := fun Cs (i : Fin N) (Z : Fin N→α)=>(A Cs).indicator (fun _=> (1:ℝ)) (Z i)
  have hm (Cs : Finset Pos) (i : Fin N) : Measurable (U Cs i) :=
    (measurable_const.indicator (hA Cs)).comp (measurable_pi_apply i)
  have hU (Cs : Finset Pos) (i : Fin N) (Z : Fin N→α) : 0≤U Cs i Z ∧ U Cs i Z≤1 := by
    unfold U
    by_cases h : Z i∈A Cs <;> simp [h]
  have hint (Cs : Finset Pos) (i : Fin N) : Integrable (U Cs i) P :=
    visit_integrable_bounded P _ (hm Cs i) 1 (hU Cs i)
  have hdep (Cs : Finset Pos) (i : Fin N) (Z Z' : Fin N→α) (h : ∀ j∈support i,Z j=Z' j) :
      U Cs i Z=U Cs i Z' := by unfold U; rw [h i (by simp [support])]
  obtain ⟨G,hGm,hGp,hG⟩ := ball_visit_family_test μ hN (d:=1) (K:=K) le_rfl ha support
    (fun i=>by simp [support]) U hm (fun Cs i Z=>(hU Cs i Z).1) hint hdep
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ Cs hCs
  have hsum (j : Fin N) : ∑ i∈Finset.univ.filter (fun i=>j∈support i),(1:ℝ)*U Cs i Z≤1 := by
    have he : Finset.univ.filter (fun i=>j∈support i)={j} := by ext i; simp [support,eq_comm]
    rw [he,Finset.sum_singleton,one_mul]
    exact (hU Cs j Z).2
  have h := hG Z hZ Cs hCs (fun _=>1) (by simp) 1 zero_le_one hsum
  have hi (i : Fin N) : ∫ X,U Cs i X ∂P=μ.real (A Cs) := by
    change (∫ X,(A Cs).indicator (fun _=>(1:ℝ)) (X i) ∂P)=_
    rw [CoulombCutoff.integral_pi_eval_real μ i _ (measurable_const.indicator (hA Cs))]
    simp [integral_indicator_const,hA Cs]
  dsimp only [P] at hi
  simp only [one_mul,hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have he : (∑ i,U Cs i Z)=((Finset.univ.filter (fun i=>Z i∈A Cs)).card:ℝ) := by
    simp [U,Set.indicator_apply,Finset.sum_filter]
  rw [he] at h
  norm_num at h
  dsimp only [n]
  linarith only [h]

end ChaosF.Proofs
