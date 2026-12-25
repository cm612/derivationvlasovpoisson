module
public import ChaosF.Section7.Proofs.MatrixLocalData

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem matrix_sample_weaken_event {N : ℕ} {μ : Measure (Config N)} {G : Set (Config N)} {a b : ℝ}
    (hab : a≤b) (h : SampleGood b 1 μ G) : SampleGood a 1 μ G := by
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

theorem matrix_three_events {N : ℕ} (a : ℝ) (hp : 1≤likelihoodScale N)
    (μ : Measure (Config N)) (G₁ G₂ G₃ : Set (Config N))
    (h₁ : SampleGood (a+3) 1 μ G₁) (h₂ : SampleGood (a+3) 1 μ G₂)
    (h₃ : SampleGood (a+3) 1 μ G₃) :
    SampleGood (a+1) 1 μ ((G₁∩G₂)∩G₃) := by
  have he : a+2+1=a+3 := by ring
  have h₄ := tasm_sampleGood_inter (a+2) hp μ G₁ G₂ (he.symm ▸ h₁) (he.symm ▸ h₂)
  have h₅ : SampleGood (a+2) 1 μ G₃ := matrix_sample_weaken_event (by linarith only []) h₃
  have he' : a+1+1=a+2 := by ring
  exact tasm_sampleGood_inter (a+1) hp μ _ _ (he'.symm ▸ h₄) (he'.symm ▸ h₅)

theorem matrix_union_delete {V : Type*} [DecidableEq V] (Op Ob Og : Finset V)
    (K ℓ p ag Λ₀ : ℝ) (hK : 1≤K) (hℓ : 1≤ℓ) (hp : 0≤p) (hag : 0<ag)
    (hΛ₀ : 0≤Λ₀) (hΛ₀K : Λ₀≤K)
    (hOp : (Op.card:ℝ)≤K*p) (hOb : (Ob.card:ℝ)≤K*p)
    (hOg : (Og.card:ℝ)≤4*(ag+31)*matrixDelK*(1+(⌈Λ₀⌉₊:ℝ))^2*ℓ^2*p) :
    ((Op∪Ob∪Og).card:ℝ)≤(2+36*(ag+31)*matrixDelK)*K^2*ℓ^2*p := by
  have hcard : ((Op∪Ob∪Og).card:ℝ)≤(Op.card:ℝ)+Ob.card+Og.card :=
    (show ((Op∪Ob∪Og).card:ℝ)≤(Op∪Ob).card+Og.card by exact_mod_cast Finset.card_union_le _ _).trans
      (add_le_add_left (show ((Op∪Ob).card:ℝ)≤Op.card+Ob.card by exact_mod_cast Finset.card_union_le _ _) _)
  have hceil : 1+(⌈Λ₀⌉₊:ℝ)≤3*K := by
    have H := (Nat.ceil_lt_add_one hΛ₀).le
    linarith only [H,hΛ₀K,hK]
  have hDelK : 0≤matrixDelK := by unfold matrixDelK; positivity
  have hOg' : (Og.card:ℝ)≤36*(ag+31)*matrixDelK*K^2*ℓ^2*p := by
    refine hOg.trans ?_
    have H := pow_le_pow_left₀ (show 0≤1+(⌈Λ₀⌉₊:ℝ) by positivity) hceil 2
    have H' := mul_le_mul_of_nonneg_left H (show 0≤4*(ag+31)*matrixDelK*ℓ^2*p by positivity)
    nlinarith only [H']
  have hK2 : K≤K^2 := by nlinarith [sq_nonneg (K-1)]
  have hK2ℓ : K≤K^2*ℓ^2 := hK2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hℓ))
  have H := mul_le_mul_of_nonneg_right hK2ℓ hp
  nlinarith only [hcard,hOp,hOb,hOg',H]

end ChaosF.Proofs
