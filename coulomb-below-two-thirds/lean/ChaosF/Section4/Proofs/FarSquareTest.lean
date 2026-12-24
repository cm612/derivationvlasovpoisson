module
public import ChaosF.Section4.Proofs.FarSquareAlgebra
public import ChaosF.Section4.Proofs.FarSquareScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Two disjoint tuple tests, for the diagonal and off-diagonal terms of
the squared row sum. This form allows any adaptive sublist. -/
theorem far_square_test (μ : Measure Phase) [IsProbabilityMeasure μ] (N n : ℕ) (hn : 1≤n)
    (f : Phase → Phase → ℝ) (hf : Measurable (Function.uncurry f))
    (B M₁ M₂ : ℝ) (hB : 0≤B) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (hcap : ∀ z z',0≤f z z' ∧ f z z'≤B)
    (hmean : ∀ z, ∫⁻ z', ENNReal.ofReal (f z z') ∂μ≤ENNReal.ofReal M₁)
    (hsecond : ∀ z, ∫⁻ z', ENNReal.ofReal ((f z z')^2) ∂μ≤ENNReal.ofReal M₂) :
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (2*Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ K : Fin N → Fin N → ℝ, (∀ i j,0≤K i j ∧ K i j≤f (Z i) (Z j)) →
      (∀ i j,K i j=K j i) → (∀ i,K i i=0) →
      ∀ A : ℝ,0≤A → (∀ i,∑ j,K i j≤A) →
        ∑ i,(∑ j,K i j)^2 ≤ 2*Real.exp 1*((N:ℝ)^2*M₂+(N:ℝ)^3*M₁^2)+26*(n:ℝ)*A^2 := by
  classical
  obtain ⟨G₁,hG₁,hP₁,hG₁'⟩ := coarse_chain_test μ N 1 n hn (fun _ z z' => (f z z')^2)
    (fun _ => hf.pow_const _) (fun _ => B^2) (fun _ => M₂) (fun _ => sq_nonneg _) (fun _ => hM₂)
    (fun _ z z' => ⟨sq_nonneg _,pow_le_pow_left₀ (hcap z z').1 (hcap z z').2 _⟩) (fun _ z => hsecond z)
  obtain ⟨G₂,hG₂,hP₂,hG₂'⟩ := coarse_chain_test μ N 2 n hn (fun _ => f)
    (fun _ => hf) (fun _ => B) (fun _ => M₁) (fun _ => hB) (fun _ => hM₁)
    (fun _ => hcap) (fun _ => hmean)
  refine ⟨G₁∩G₂,hG₁.inter hG₂,?_ ,?_⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hP₁ hP₂).trans_eq ?_)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro Z hZ K hK hsym hdiag A hA hr
  have hc (j : Fin N) : ∑ i,K i j≤A := by simp_rw [hsym _ j]; exact hr j
  have hr2 (i : Fin N) : ∑ j,K i j^2≤A^2 := far_square_row_cap K A (fun i j => (hK i j).1) hr hA i
  have hc2 (j : Fin N) : ∑ i,K i j^2≤A^2 := by simp_rw [hsym _ j]; exact hr2 j
  have h1 := hG₁' Z hZ.1 (fun _ i j => K i j^2)
    (fun _ i j => ⟨sq_nonneg _,pow_le_pow_left₀ (hK i j).1 (hK i j).2 _⟩)
    (fun _ => A^2) (fun _ => sq_nonneg _) (fun _ => hr2) (fun _ => hc2)
  have h2 := hG₂' Z hZ.2 (fun _ => K) (fun _ => hK)
    (fun _ => A) (fun _ => hA) (fun _ => hr) (fun _ => hc)
  simp only [prod_const,card_univ,Fintype.card_fin,pow_one,Nat.cast_one,Nat.cast_ofNat,pow_succ,pow_zero,mul_one] at h1 h2
  rw [far_square_expand K hsym hdiag]
  have hKseq : (![K,K] : Fin 2 → Fin N → Fin N → ℝ) = fun _ => K := by funext j; fin_cases j <;> rfl
  rw [hKseq]
  calc
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring
end ChaosF.Proofs
