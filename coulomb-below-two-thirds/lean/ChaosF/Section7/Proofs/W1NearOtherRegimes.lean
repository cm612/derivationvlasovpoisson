module
public import ChaosF.Section7.Proofs.W1NearSparse
public import ChaosF.Section7.Proofs.W1NearFibreReal
public import ChaosF.Section7.Proofs.W1NearBudgets

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
variable {N : ℕ}

/-- Three-regime counting on distinct labels for a past edge based at
the other derivative endpoint. In the sparse case the degree is that
of participating fine/past endpoints, not the entire derivative tube. -/
theorem w1_near_other_regimes (S S₀ : Finset (Fin N)) (hS : S⊆S₀)
    (R H Q : Fin N→Fin N→Prop)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      R (x 0) (x 1) ∧ H (x 0) (x 2) ∧ Q (x 2) (x 3))
    (hHsym : ∀ i k,H i k→H k i)
    (τ s A θ B Y m lam C E F Ct : ℝ)
    (hτ : 0≤τ) (hs : 0≤s) (hA : 0≤A) (hθ : 0≤θ) (hB : 0≤B)
    (hY : 0≤Y) (hm : 0≤m) (hlam : 0≤lam) (hC : 0≤C) (hE : 0≤E) (hF : 0≤F) (hCt : 0≤Ct)
    (hAm : A*m≤τ) (hθY : θ*Y≤τ^2) (hBlam : B*lam≤s)
    (hFine : A*((S ×ˢ S).filter fun e=>R e.1 e.2).card≤F*N*τ)
    (hPast : B*((S ×ˢ S₀).filter fun e=>Q e.1 e.2).card≤E*N*s)
    (hFineTube : ∀ k∈S,(((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card:ℝ)≤C*(1+Y*m))
    (hPastTube : ∀ i∈S,(((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2).card:ℝ)≤C*(1+Y*lam))
    (D : ℕ) (hD : 2*C≤D)
    (hR₁ : ∀ i,(mkt_nf R S₀ i).card≤D) (hR₂ : ∀ i,(mkt_nb R S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf Q S₀ i).card≤D) (hQ₂ : ∀ i,(mkt_nb Q S₀ i).card≤D)
    (htree : ∀ d : ℕ,(∀ k,(𝒮.filter fun x=>∃ i,x i=k).card≤d)→
      (𝒮.card:ℝ)≤Ct*((N:ℝ)*m*Y*lam)*d) :
    A*θ*B*𝒮.card≤(2*C*(E+F)+4*Ct*(D:ℝ)^3)*((N:ℝ)*τ^3*s) := by
  let Pf := (S ×ˢ S).filter fun e=>R e.1 e.2
  let Pp := (S ×ˢ S₀).filter fun e=>Q e.1 e.2
  have hbase : 0≤(N:ℝ)*τ^3*s := by positivity
  by_cases ht : 1≤Y*m
  · let M := fun k=>(S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2
    have hcount := w1_near_target_card_real 𝒮 Pp M (fun x hx=>by
      obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₃⟩,hq⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨h₀,h₁⟩,hh,hr⟩⟩)
      (C*(1+Y*m)) (by positivity) (fun e he=>hFineTube e.1 (mem_product.mp (mem_filter.mp he).1).1)
    have hbound := w1_near_target_budget N τ s A θ B Y m Pp.card (E*N*s) C E
      (Nat.cast_nonneg _) hτ hs hA hθ hB hY hm (Nat.cast_nonneg _) (by positivity) hC hE
      hAm hθY hPast le_rfl ht 𝒮.card (Nat.cast_nonneg _) (by simpa only [mul_comm] using hcount)
    exact hbound.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC hF,mul_nonneg hCt (pow_nonneg (Nat.cast_nonneg D) 3)]) hbase)
  by_cases hp : 1≤Y*lam
  · let M := fun i=>(S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2
    have hcount := w1_near_past_card_real 𝒮 Pf M (fun x hx=>by
      obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₀,h₁⟩,hr⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₃⟩,hh,hq⟩⟩)
      (C*(1+Y*lam)) (by positivity) (fun e he=>hPastTube e.1 (mem_product.mp (mem_filter.mp he).1).1)
    have hbound := w1_near_past_regime_budget N τ s A θ B Y lam Pf.card C F
      (Nat.cast_nonneg _) hτ hs hA hθ hB hY hlam (Nat.cast_nonneg _) hC hF hFine hθY hBlam hp
      𝒮.card (Nat.cast_nonneg _) (by simpa only [mul_comm] using hcount)
    exact hbound.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hC hE,mul_nonneg hCt (pow_nonneg (Nat.cast_nonneg D) 3)]) hbase)
  let M := fun i k=>i∈S ∧ k∈S ∧ H i k ∧ (∃ j∈S,R i j) ∧ (∃ l∈S₀,Q k l)
  have hFt (k : Fin N) (hk : k∈S) : ((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card≤D := by
    have H : (((S ×ˢ S).filter fun e=>H e.1 k ∧ R e.1 e.2).card:ℝ)≤D := (hFineTube k hk).trans (by nlinarith only [hD,mul_le_mul_of_nonneg_left (show Y*m≤1 by linarith) hC])
    exact_mod_cast H
  have hPt (i : Fin N) (hi : i∈S) : ((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2).card≤D := by
    have H : (((S ×ˢ S₀).filter fun e=>H i e.1 ∧ Q e.1 e.2).card:ℝ)≤D := (hPastTube i hi).trans (by nlinarith only [hD,mul_le_mul_of_nonneg_left (show Y*lam≤1 by linarith) hC])
    exact_mod_cast H
  obtain ⟨hmf,hmb⟩ := w1_near_middle_degree S₀ S R Q H D hS hPt hFt
  have hd : MktBd S₀ R M Q D := ⟨hR₁,hR₂,(fun i=>by convert hmf i using 2 <;> congr),(fun i=>by convert hmb i using 2 <;> congr),hQ₁,hQ₂⟩
  have hdeg := w1_near_quad_sparse_degree D hd 𝒮 2 (Or.inr rfl) (fun x hx=>by
    obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
    refine ⟨?_ ,hr,⟨h₀,h₂,hh,⟨x 1,h₁,hr⟩,⟨x 3,h₃,hq⟩⟩,hq⟩
    intro i
    fin_cases i
    · exact hS h₀
    · exact hS h₁
    · exact hS h₂
    · exact h₃)
  have hcount := htree (4*D^3) hdeg
  have hcount' : (𝒮.card:ℝ)≤(4*Ct*(D:ℝ)^3)*((N:ℝ)*m*Y*lam) := by
    push_cast at hcount
    exact hcount.trans_eq (by ring)
  have hb := w1_near_regime_budget N m Y lam A θ B τ s (4*Ct*(D:ℝ)^3)
    (Nat.cast_nonneg _) hm hY hlam hA hθ hB hτ hs (by positivity) hAm hθY hBlam 𝒮.card (Nat.cast_nonneg _) hcount'
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hbase)

end ChaosF.Proofs
