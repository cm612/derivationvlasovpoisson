module
public import ChaosF.Section7.Proofs.MatrixRadiusGrid
public import ChaosF.Section7.Proofs.ArrGridCombine

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical
open scoped ENNReal

/-- Finite-radius confidence union, before choosing the adaptive source
list. The confidence parameter is O(p log N) and each radius may
combine six separate tests. -/
theorem matrix_grid_confidence {N : ℕ} (hN : 2≤N) (a : ℝ) (ha : 0<a)
    (R : Finset ℝ) (hR : (R.card:ℝ)≤4*logScale N)
    (μ : Measure (Config N)) (Q : ℕ→ℝ→Config N→Prop)
    (h : ∀ k : ℕ,1≤k→∀ z∈R,∃ G : Set (Config N),MeasurableSet G ∧
      μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧ ∀ Z∈G,Q k z Z) :
    ∃ k : ℕ,1≤k ∧ (k:ℝ)≤(a+31)*likelihoodScale N*logScale N ∧
      ∃ G : Set (Config N),SampleGood a 1 μ G ∧ ∀ Z∈G,∀ z∈R,Q k z Z := by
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
    rw [Set.compl_iInter₂,one_mul]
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

theorem matrix_grid_deletion {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (R : Finset ι) (B : ℝ) (Q : ι→Finset V→Prop)
    (h : ∀ y∈R,∃ O : Finset V,(O.card:ℝ)≤B ∧ Q y O) :
    ∃ O : Finset V,(O.card:ℝ)≤R.card*B ∧ ∀ y∈R,∃ D⊆O,Q y D := by
  choose O hO hQ using fun y : ↥R=>h y y.property
  refine ⟨R.attach.biUnion O,?_,?_⟩
  · calc
      _≤∑ y∈R.attach,((O y).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _≤∑ _y∈R.attach,B := Finset.sum_le_sum fun y _=>hO y
      _=_ := by simp [nsmul_eq_mul]
  · intro y hy
    exact ⟨O ⟨y,hy⟩,fun _ hj=>Finset.mem_biUnion.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,hj⟩,hQ ⟨y,hy⟩⟩

/-- Combine six measurable tests at a fixed radius. -/
theorem matrix_six_tests {N : ℕ} (μ : Measure (Config N)) (k : ℕ)
    (Q : Fin 6→Config N→Prop)
    (h : ∀ i,∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧ ∀ Z∈G,Q i Z) :
    ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (6*Real.exp (-(k:ℝ))) ∧
      ∀ Z∈G,∀ i,Q i Z := by
  choose G hGm hGp hG using h
  let H := ⋂ i,G i
  refine ⟨H,MeasurableSet.iInter hGm,?_,?_⟩
  · dsimp only [H]
    rw [Set.compl_iInter]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      _≤∑ _i : Fin 6,ENNReal.ofReal (Real.exp (-(k:ℝ))) := Finset.sum_le_sum fun i _=>hGp i
      _=_ := by simp [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by norm_num : 0≤(6:ℝ)),nsmul_eq_mul]
  · intro Z hZ i
    exact hG i Z (Set.mem_iInter.mp hZ i)

end ChaosF.Proofs
