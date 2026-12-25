module
public import ChaosF.Section4.Proofs.FdiffPrune

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_prune_both {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (Cl Cp : ℝ) (hCl : 0≤Cl) (hCp : 0<Cp) (ml mp m₁ : ℕ) (hN : 2≤N)
    (S₀ S : Finset (Fin N)) (D : Bool → Finset (Fin N))
    (hS : I.IsList Z (Cl*logScale N^ml) m₁ S)
    (hprice : ∀ back,I.Prices E back (Cl*logScale N^ml) S₀ (Z (I.from' back)))
    (hD : ∀ back,((D back).card:ℝ)≤Cp*logScale N^mp*likelihoodScale N)
    (hP : likelihoodScale N≤I.P) :
    ∃ S'⊆S,I.IsList Z ((Cl+2*m₁*(1+Cl)*Cp)*logScale N^(ml+mp)) m₁ S' ∧
      ∀ back,∀ i∈S',i∉fdiffBad I E (Z (I.from' back)) back S₀ (D back) := by
  classical
  let L := logScale N
  let Λ := Cl*L^ml
  have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hP0 : 0≤I.P := hp.trans hP
  let Bad := fun back=>fdiffBad I E (Z (I.from' back)) back S₀ (D back)
  let B := Bad false∪Bad true
  have hB (back : Bool) : ((Bad back).card:ℝ)≤Cp*L^mp*likelihoodScale N*(1+Λ) :=
    (fdiff_bad_card I E _ back S₀ (D back) Λ hΛ (hprice back)).trans (mul_le_mul_of_nonneg_right (hD back) (by positivity))
  have hB' : (B.card:ℝ)≤2*Cp*L^mp*likelihoodScale N*(1+Λ) := by
    have hcard : (B.card:ℝ)≤((Bad false).card:ℝ)+((Bad true).card:ℝ) := by exact_mod_cast Finset.card_union_le _ _
    exact hcard.trans ((add_le_add (hB false) (hB true)).trans_eq (by ring))
  obtain ⟨S',hsub,havoid,hclosed,hbounded,hmiss⟩ := fdiff_prune_components I Z S B Λ m₁ hS
  refine ⟨S',hsub,⟨hclosed,hS.avoid.mono_left hsub,hbounded,fun i hi=>hS.speed i (hsub hi),?_⟩,?_⟩
  · have hΛ' : 1+Λ≤(1+Cl)*L^ml := by unfold Λ; nlinarith [one_le_pow₀ hL (n:=ml)]
    have hLpow : L^ml≤L^(ml+mp) := pow_le_pow_right₀ hL (by omega)
    calc
      _ ≤ Λ*I.P+(m₁:ℝ)*(2*Cp*L^mp*likelihoodScale N*(1+Λ)) := hmiss.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB' (by positivity)) _)
      _ ≤ Cl*L^(ml+mp)*I.P+(m₁:ℝ)*(2*Cp*L^mp*I.P*((1+Cl)*L^ml)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hCl) hP0
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hΛ' (by positivity) (by positivity)
      _ = _ := by rw [pow_add]; ring
  · intro back i hi hn
    apply havoid i hi
    cases back
    · exact mem_union_left _ hn
    · exact mem_union_right _ hn
end ChaosF.Proofs
