module
public import ChaosF.Section7.Proofs.W1NearShared

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
variable {N : ℕ}

/-- Two regimes for the shared starting label. The dense ordinary
derivative tube uses the projected triple; the sparse one again uses
the four distinct marks. -/
theorem w1_near_shared_regimes (S S₀ : Finset (Fin N)) (hS : S⊆S₀)
    (R H Q : Fin N→Fin N→Prop)
    (𝒮 : Finset (Fin 4→Fin N))
    (h𝒮 : ∀ x∈𝒮,x 0∈S ∧ x 1∈S ∧ x 2∈S ∧ x 3∈S₀ ∧
      R (x 0) (x 1) ∧ H (x 0) (x 2) ∧ Q (x 0) (x 3))
    (hHsym : ∀ i k,H i k→H k i)
    (τ s A θ B Y m lam C Ct Cp : ℝ)
    (hτ : 0≤τ) (hs : 0≤s) (hA : 0≤A) (hθ : 0≤θ) (hB : 0≤B)
    (hY : 0≤Y) (hm : 0≤m) (hlam : 0≤lam) (hC : 0≤C) (hCt : 0≤Ct) (hCp : 0≤Cp)
    (hAm : A*m≤τ) (hθY : θ*Y≤τ^2) (hBlam : B*lam≤s)
    (hTube : ∀ i∈S,((S.filter (H i)).card:ℝ)≤C*(1+Y))
    (D : ℕ) (hD : 2*C≤D)
    (hR₁ : ∀ i,(mkt_nf R S₀ i).card≤D) (hR₂ : ∀ i,(mkt_nb R S₀ i).card≤D)
    (hQ₁ : ∀ i,(mkt_nf Q S₀ i).card≤D) (hQ₂ : ∀ i,(mkt_nb Q S₀ i).card≤D)
    (htree : ∀ d : ℕ,(∀ k,(𝒮.filter fun x=>∃ i,x i=k).card≤d)→
      (𝒮.card:ℝ)≤Ct*((N:ℝ)*m*Y*lam)*d)
    (htriple : ∀ d : ℕ,(∀ k,((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).filter fun x=>∃ i,x i=k).card≤d)→
      ((𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))).card:ℝ)≤Cp*((N:ℝ)*m*lam)*d) :
    A*θ*B*𝒮.card≤(6*C*Cp*(D:ℝ)^2+4*Ct*(D:ℝ)^3)*((N:ℝ)*τ^3*s) := by
  let P := 𝒮.image (fun x=>(![x 0,x 1,x 3] : Fin 3→Fin N))
  have hbase : 0≤(N:ℝ)*τ^3*s := by positivity
  have hdegP := w1_near_shared_triple_card S₀ S R Q D hR₁ hR₂ hQ₁ hQ₂ 𝒮 (fun x hx=>by
    obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
    refine ⟨?_ ,hr,hq⟩
    intro i
    fin_cases i
    · exact hS h₀
    · exact hS h₁
    · exact hS h₂
    · exact h₃)
  by_cases hdense : 1≤Y
  · have hcardP := htriple (3*D^2) hdegP
    let M := fun i=>S.filter (H i)
    have hcount := w1_near_row_card_real 𝒮 P M (fun x hx=>by
      obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
      exact ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_filter.mpr ⟨h₂,hh⟩⟩)
      (C*(1+Y)) (by positivity) (fun e he=>by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        exact hTube _ (h𝒮 x hx).1)
    have hP' : (P.card:ℝ)≤(3*Cp*(D:ℝ)^2)*N*m*lam := by
      push_cast at hcardP
      exact hcardP.trans_eq (by ring)
    have hcount' : (𝒮.card:ℝ)≤C*(1+Y)*((3*Cp*(D:ℝ)^2)*N*m*lam) :=
      (by simpa only [mul_comm] using hcount : (𝒮.card:ℝ)≤C*(1+Y)*P.card).trans
        (mul_le_mul_of_nonneg_left hP' (by positivity))
    have h := w1_near_row_budget N τ s A θ B Y m lam C (3*Cp*(D:ℝ)^2)
      (Nat.cast_nonneg _) hτ hs hA hθ hB hY hm hlam hC (by positivity) hAm hθY hBlam hdense
      𝒮.card (Nat.cast_nonneg _) hcount'
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ hbase
    nlinarith only [mul_nonneg hCt (pow_nonneg (Nat.cast_nonneg D) 3)]
  let M := fun i k=>i∈S ∧ k∈S ∧ H i k
  have hD' (i : Fin N) (hi : i∈S) : (S.filter (H i)).card≤D := by
    have H : ((S.filter (H i)).card:ℝ)≤D := (hTube i hi).trans (by
      nlinarith only [hD,mul_le_mul_of_nonneg_left (show Y≤1 by linarith) hC])
    exact_mod_cast H
  obtain ⟨hmf,hmb⟩ := w1_near_ordinary_degree S₀ S H hHsym D hD'
  have hd : MktBd S₀ R M Q D := ⟨hR₁,hR₂,(fun i=>by convert hmf i using 2 <;> congr),
    (fun i=>by convert hmb i using 2 <;> congr),hQ₁,hQ₂⟩
  have hdeg := w1_near_quad_sparse_degree D hd 𝒮 0 (Or.inl rfl) (fun x hx=>by
    obtain ⟨h₀,h₁,h₂,h₃,hr,hh,hq⟩ := h𝒮 x hx
    refine ⟨?_ ,hr,⟨h₀,h₂,hh⟩,hq⟩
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
