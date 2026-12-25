module
public import ChaosF.Section7.Proofs.SignedCatalogueEntropy
public import ChaosF.Section7.Proofs.SignedPrescribedCutSet

@[expose] public section
namespace ChaosF.S7
open scoped ENNReal

/-- The finite survivor choices and the independent list of grid
cuts contribute additively to the required concentration exponent. -/
theorem signed_cut_catalogue_entropy {ι : Type*} {N : ℕ}
    (I : Finset ι) (tests : Finset Phase) (pc ps : ℕ) :
    open Classical in
    let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
    let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
    let h := (ps:ℝ)*(1+Real.log ((N:ℝ)+1))+
      (I.card:ℝ)*((pc:ℝ)*(1+Real.log ((tests.card:ℝ)+1)))
    (Fintype.card Cs:ℝ≥0∞)*(Fintype.card (I → Cc):ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp h) := by
  classical
  let Cc := ↥(tests.powerset.filter fun Q => Q.card≤pc)
  let Cs := ↥((Finset.univ : Finset (Fin N)).powerset.filter fun Q => Q.card≤ps)
  let hS := (ps:ℝ)*(1+Real.log ((N:ℝ)+1))
  let hC := (pc:ℝ)*(1+Real.log ((tests.card:ℝ)+1))
  have hs : (Fintype.card Cs:ℝ≥0∞)≤ENNReal.ofReal (Real.exp hS) := by
    simpa only [Cs,Fintype.card_coe,Finset.card_univ,Fintype.card_fin,hS] using
      signed_catalogue_entropy (Finset.univ : Finset (Fin N)) ps
  have hc : (Fintype.card Cc:ℝ≥0∞)≤ENNReal.ofReal (Real.exp hC) := by
    simpa only [Cc,Fintype.card_coe,hC] using signed_catalogue_entropy tests pc
  have hf : (Fintype.card (I → Cc):ℝ≥0∞)≤ENNReal.ofReal (Real.exp ((I.card:ℝ)*hC)) := by
    rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_nonneg _)]
    simpa only [Cc,Fintype.card_coe] using (pow_le_pow_left' hc I.card)
  change (Fintype.card Cs:ℝ≥0∞)*(Fintype.card (I → Cc):ℝ≥0∞) ≤
    ENNReal.ofReal (Real.exp (hS+(I.card:ℝ)*hC))
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  gcongr

/-- The factor three for the three near objectives and reciprocal
averaging tolerance are likewise explicit logarithmic costs. -/
theorem signed_three_cost_catalogue_tail
    (c : ℝ≥0∞) (h a t δ : ℝ) (hδ : 0<δ)
    (hc : c≤ENNReal.ofReal (Real.exp h))
    (ht : a+h+Real.log 3-Real.log δ≤t) :
    c*(3*(ENNReal.ofReal (Real.exp (-t))/ENNReal.ofReal δ)) ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  have hδ₀ : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have he₀ : ENNReal.ofReal (Real.exp (Real.log 3))=(3:ℝ≥0∞) := by
    rw [Real.exp_log (by norm_num)]
    norm_num
  have he₁ : (ENNReal.ofReal δ)⁻¹=ENNReal.ofReal (Real.exp (-Real.log δ)) := by
    rw [Real.exp_neg,Real.exp_log hδ,ENNReal.ofReal_inv_of_pos hδ]
  rw [div_eq_mul_inv,he₁,←he₀]
  calc
    _ ≤ ENNReal.ofReal (Real.exp h)*
        (ENNReal.ofReal (Real.exp (Real.log 3))*
          (ENNReal.ofReal (Real.exp (-t))*ENNReal.ofReal (Real.exp (-Real.log δ)))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (h+Real.log 3-Real.log δ-t)) := by
      rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←ENNReal.ofReal_mul (Real.exp_nonneg _),
        ←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add,←Real.exp_add,←Real.exp_add]
      congr 2
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end ChaosF.S7
