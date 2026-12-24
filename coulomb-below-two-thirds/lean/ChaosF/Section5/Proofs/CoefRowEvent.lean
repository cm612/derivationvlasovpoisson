module
public import ChaosF.Section5.Proofs.CoefPairBudget
public import ChaosF.Section5.Proofs.CoefScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

/-- Endpoint all-centre rows for the symmetric large-impulse mask.
The uniform conditional second moment is sufficient, regardless
of the size of the absolute velocity of a fixed receiving mark. -/
theorem coef_row_event (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ k N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (U : Phase→Phase→ℝ),
      Measurable (Function.uncurry U) →
      (∀ x y,0≤U x y ∧ U x y≤1) →
      (∀ x,(N:ℝ)*(∫ y,U x y ∂μ)≤1) →
      ∃ G : Set (Config N),SampleGood (a+2) 1 (Measure.pi fun _ : Fin N=>μ) G ∧
        ∀ w∈G,∃ D₀ : Finset (Fin N), (D₀.card:ℝ)≤C*logScale N^k*likelihoodScale N ∧
          ∀ i,∑ j∈univ.filter (fun j=>j≠i ∧ j∉D₀),U (w i) (w j)≤C*logScale N^k := by
  obtain ⟨C,hC,k,N₀,hO⟩ := RepulsiveChaos.omit_rows (α:=Phase) (100315*eta) (a+2) 1 0
    (by norm_num [eta]) (by linarith) one_pos
  refine ⟨C,hC,k,N₀,?_⟩
  intro N hN h2 μ hμ U hUm hUb hmean
  obtain ⟨D,_,G,hGm,hGp,hG⟩ := hO N hN h2 μ U hUm hUb (fun z=>by simpa using hmean z)
  refine ⟨G,⟨hGm,by simpa only [one_mul,likelihoodScale] using hGp⟩,?_⟩
  intro w hw
  obtain ⟨hD,hrow⟩ := hG w hw
  exact ⟨D w,by unfold logScale likelihoodScale; simpa only [mul_assoc,mul_left_comm,mul_comm] using hD,hrow⟩

/-- Convert the indicator row bound to the cardinal form needed
by the graph expansion. -/
theorem coef_card_row {N : ℕ} (D : Finset (Fin N)) (U : Phase→Phase→ℝ)
    (w : Config N) (s K : ℝ)
    (hrow : ∀ i,∑ j∈univ.filter (fun j=>j≠i ∧ j∉D),
      (if s<U (w i) (w j) then (1:ℝ) else 0)≤K) :
    ∀ i,((univ.filter fun j=>j∉D ∧ (i≠j ∧ s<U (w i) (w j))).card:ℝ)≤K := by
  intro i
  have he : (univ.filter fun j=>j∉D ∧ (i≠j ∧ s<U (w i) (w j)))=
      (univ.filter (fun j=>j≠i ∧ j∉D)).filter (fun j=>s<U (w i) (w j)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    tauto
  rw [he]
  simpa only [←sum_filter, sum_const,nsmul_eq_mul,mul_one] using hrow i

end ChaosF.Proofs
