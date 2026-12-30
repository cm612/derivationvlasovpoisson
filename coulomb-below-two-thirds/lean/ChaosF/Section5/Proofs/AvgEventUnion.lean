module
public import ChaosF.Section5.Proofs.AvgShellEvent
public import ChaosF.Section5.Proofs.AvgShellFamily
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- Union the two weighted-shell tests at enlarged confidence. -/
theorem avg_event_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (p a T0 : ℝ) (hp : 0≤p) (hc : (Fintype.card ι:ℝ)≤p)
    (X : ι → Ω → ℝ) (hm : ∀ i,Measurable (X i))
    (hb : ∀ i,μ {z | T0≤|X i z|}≤ENNReal.ofReal (Real.exp (-(a+2)*p))) :
    ∃ G : Set Ω,MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-a*p)) ∧
      ∀ z∈G,∀ i,|X i z|≤T0 := by
  let Bad := fun i=>{z | T0≤|X i z|}
  have hBm (i : ι) : MeasurableSet (Bad i) := measurableSet_le measurable_const (hm i).abs
  refine ⟨(⋃ i,Bad i)ᶜ,(MeasurableSet.iUnion hBm).compl,?_,?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _=>hb i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _=>(Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hExp : p≤Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]
    have hEq : Real.exp (2*p)*Real.exp (-(a+2)*p)=Real.exp (-a*p) := by rw [← Real.exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right (hc.trans hExp) (Real.exp_pos _).le).trans_eq hEq
  · intro z hz i
    have h : z∉Bad i := fun hi=>hz (mem_iUnion.mpr ⟨i,hi⟩)
    exact (lt_of_not_ge h).le

/-- Exact scaled identity between the constant-weight primitive and B. -/
lemma avg_constant_weight_B {N : ℕ} (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (t τ : ℝ) (hτ : 0<τ) (Z : Config N) :
    pairSum Finset.univ (fun z z'=>charge N*gen_pcI s f φ K t τ (fun _=>1) z z') Z =
      τ*pairSum Finset.univ (primitiveBS s f φ K N τ t) Z := by
  unfold pairSum
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold primitiveBS gen_pcI
  simp only [one_mul,integral_const_mul]
  field_simp

end ChaosF.Proofs
