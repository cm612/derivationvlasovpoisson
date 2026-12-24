module
public import ChaosF.Section4.Proofs.PriceColourAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem price_exterior_fraction {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ]
    (a : ℝ) (Gc : (Fin N → Bool) → Set (Config N))
    (hGc : ∀ c,SampleGood (a+6) 1 μ (Gc c)) :
    ∃ G : Set (Config N),SampleGood (a+5) 1 μ G ∧
      ∀ Z∈G,(((univ : Finset (Fin N → Bool)).filter fun c => Z∉Gc c).card:ℝ) <
        Real.exp (-likelihoodScale N)*(2:ℝ)^N := by
  obtain ⟨G,hm,hp,hf⟩ := price_union_colours μ N 0
    (fun c _ => (Gc c)ᶜ) (fun c _ => (hGc c).1.compl)
    (Real.exp (-(a+6)*likelihoodScale N)) (Real.exp (-likelihoodScale N))
    (Real.exp_pos _).le (Real.exp_pos _) (fun c _ _ => by simpa using (hGc c).2)
  refine ⟨G,⟨hm,hp.trans_eq ?_⟩,?_⟩
  · rw [pow_zero,one_mul,←Real.exp_sub,one_mul]
    congr 1
    congr 1
    ring
  · intro Z hZ
    have he : (univ.filter fun c => ∃ S : Finset (Fin N), S.card≤0 ∧ Z∈(Gc c)ᶜ) =
        (univ.filter fun c => Z∉Gc c) := by
      ext c
      simp only [mem_filter,Finset.mem_univ,true_and,mem_compl_iff]
      exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨∅,by simp,h⟩⟩
    convert hf Z hZ using 3
    ext c
    simp only [mem_filter,Finset.mem_univ,true_and,mem_compl_iff]
    exact ⟨fun h => ⟨∅,by simp,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem price_five_events {N : ℕ} (hN : 2≤N) (μ : Measure (Config N)) (a : ℝ)
    (G : Fin 5 → Set (Config N)) (hG : ∀ k,SampleGood (a+5) 1 μ (G k)) :
    SampleGood a 1 μ (⋂ k,G k) := by
  refine ⟨MeasurableSet.iInter fun k => (hG k).1,?_⟩
  rw [compl_iInter]
  refine (measure_iUnion_le Gᶜ).trans ?_
  calc
    _ ≤ ∑' _k : Fin 5,ENNReal.ofReal (Real.exp (-(a+5)*likelihoodScale N)) := ENNReal.tsum_le_tsum fun k => by simpa using (hG k).2
    _ = ENNReal.ofReal (5*Real.exp (-(a+5)*likelihoodScale N)) := by
      rw [tsum_fintype,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
      have he : 5≤Real.exp (5*likelihoodScale N) := by linarith [Real.add_one_le_exp (5*likelihoodScale N)]
      rw [one_mul,show -(a+5)*likelihoodScale N=(-a*likelihoodScale N)-(5*likelihoodScale N) by ring,Real.exp_sub]
      rw [←mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (-a*likelihoodScale N)).le])

end ChaosF.Proofs
