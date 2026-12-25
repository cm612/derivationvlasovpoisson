module
public import ChaosF.Section7.Proofs.MatrixRadiusGrid
public import ChaosF.Section7.Proofs.ArrGridCombine
public import ChaosF.Section7.Proofs.MatrixGridConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical
open scoped ENNReal

/-- Finite-radius confidence union, before choosing the adaptive source
list. The confidence parameter is O(p log N) and each radius may
combine six separate tests. -/
theorem out_o_hat_five_grid_confidence {N : ℕ} (hN : 2≤N) (a : ℝ) (ha : 0<a)
    (R : Finset ℝ) (hR : (R.card:ℝ)≤4*logScale N)
    (μ : Measure ((Config N×(Fin N→Pos)))) (Q : ℕ→ℝ→(Config N×(Fin N→Pos))→Prop)
    (h : ∀ k : ℕ,1≤k→∀ z∈R,∃ G : Set ((Config N×(Fin N→Pos))),MeasurableSet G ∧
      μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧ ∀ Z∈G,Q k z Z) :
    ∃ k : ℕ,1≤k ∧ (k:ℝ)≤(a+31)*likelihoodScale N*logScale N ∧
      ∃ G : Set ((Config N×(Fin N→Pos))),(MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧ ∀ Z∈G,∀ z∈R,Q k z Z := by
  have hlog := prc_logScale_ge_one hN
  have hp : 1≤likelihoodScale N := by unfold likelihoodScale; exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  let x := (a+30)*likelihoodScale N*logScale N
  let k := ⌈x⌉₊
  have hx : 0<x := by unfold x; positivity [show 0<likelihoodScale N by linarith,show 0<logScale N by linarith]
  have hk : 1≤k := Nat.one_le_iff_ne_zero.mpr (fun H=>by have := Nat.le_ceil x; rw [←show k=⌈x⌉₊ from rfl,H] at this; norm_num at this; linarith)
  have hk' : (k:ℝ)≤(a+31)*likelihoodScale N*logScale N := by
    have H := (Nat.ceil_lt_add_one hx.le).le
    have hPL : 1≤likelihoodScale N*logScale N := one_le_mul_of_one_le_of_one_le hp hlog
    change (k:ℝ)≤_ at H
    unfold x at H
    nlinarith only [H,hPL]
  choose G hGm hGp hG using fun z : ↥R=>h k hk z z.property
  let H := ⋂ z∈R.attach,G z
  refine ⟨k,hk,hk',H,⟨Finset.measurableSet_biInter _ (fun z _=>hGm z),?_⟩,?_⟩
  · dsimp only [H]
    rw [Set.compl_iInter₂]
    calc
      _≤∑ z∈R.attach,μ (G z)ᶜ := measure_biUnion_finset_le _ _
      _≤∑ _z∈R.attach,ENNReal.ofReal (6*Real.exp (-(k:ℝ))) := Finset.sum_le_sum fun z _=>hGp z
      _=ENNReal.ofReal ((R.card:ℝ)*(6*Real.exp (-(k:ℝ)))) := by
        rw [Finset.sum_const,Finset.card_attach,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      _≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
        apply ENNReal.ofReal_le_ofReal
        have he : (R.card:ℝ)*6≤Real.exp (30*likelihoodScale N*logScale N) := by
          have H₁ := mul_le_mul_of_nonneg_right hR (by norm_num : 0≤(6:ℝ))
          have H₂ := Real.add_one_le_exp (30*likelihoodScale N*logScale N)
          have H₃ := mul_le_mul_of_nonneg_right hp (show 0≤30*logScale N by positivity)
          linarith
        have hkx : x≤(k:ℝ) := Nat.le_ceil _
        calc
          _=((R.card:ℝ)*6)*Real.exp (-(k:ℝ)) := by ring
          _≤Real.exp (30*likelihoodScale N*logScale N)*Real.exp (-(k:ℝ)) :=
            mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
          _≤Real.exp (-a*likelihoodScale N) := by
            rw [←Real.exp_add]
            apply Real.exp_le_exp.mpr
            have H₁ := mul_le_mul_of_nonneg_left hlog (show 0≤a*likelihoodScale N by positivity)
            unfold x at hkx
            nlinarith only [hkx,H₁]
  · intro Z hZ z hz
    exact hG ⟨z,hz⟩ Z (Set.mem_iInter₂.mp hZ ⟨z,hz⟩ (Finset.mem_attach _ _))


end ChaosF.Proofs
