module
public import ChaosF.Section7.Proofs.CurShiftJointMaps

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The three high-confidence events are intersected on the exact
joint law, plus the unit support event of probability one. No
independence of events is asserted. -/
theorem cur_shift_good_assembly {F : Pred} {N : ℕ} (s a : ℝ) (ha : 0<a)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z)) (hD : ∀ z,0<F.hatDens N s z)
    (hunit : ∀ z,F.offLaw N s z {ξ | 1<‖ξ‖}=0)
    (G Gh : Set (Config N))
    (hG : SampleGood (2*a+2) 1 (productLaw F.E.f s N) G)
    (hGh : SampleGood (2*a+2) 1 (Measure.pi fun _ : Fin N=>F.hatLaw N s) Gh)
    (J : Set (Config N×(Fin N→Pos))) (hJ : MeasurableSet J)
    (hJp : curJointLaw F N s Jᶜ≤ENNReal.ofReal (Real.exp (-(2*a+2)*likelihoodScale N)))
    (Q : Config N→(Fin N→Pos)→Prop)
    (hQ : ∀ Zh ξ,shift Zh ξ∈G→Zh∈Gh→(Zh,ξ)∈J→(∀ k,‖ξ k‖≤1)→Q Zh ξ) :
    F.OffGood N s a Q := by
  let μ := curJointLaw F N s
  let x := fun p : Config N×(Fin N→Pos)=>p.1
  let y := fun p : Config N×(Fin N→Pos)=>shift p.1 p.2
  let U := {p : Config N×(Fin N→Pos) | ¬∀ k,‖p.2 k‖≤1}
  let B := (y ⁻¹' Gᶜ ∪ x ⁻¹' Ghᶜ) ∪ Jᶜ ∪ U
  have hx : Measurable x := measurable_fst
  have hy : Measurable y := by unfold y shift; fun_prop
  obtain ⟨hmapx,hmapy⟩ := cur_joint_array_maps s P hP Bs T pad Cf cf hF hhat hprob hD
  have hBm : MeasurableSet B := by
    have hUm : MeasurableSet U := by
      have he : U=(⋂ k : Fin N,{p : Config N×(Fin N→Pos) | ‖p.2 k‖≤1})ᶜ := by ext p; simp [U]
      rw [he]
      exact (MeasurableSet.iInter fun k=>measurableSet_le ((measurable_pi_apply k).comp measurable_snd).norm measurable_const).compl
    exact (((hy hG.1.compl).union (hx hGh.1.compl)).union hJ.compl).union hUm
  have hGy : μ (y ⁻¹' Gᶜ)≤ENNReal.ofReal (Real.exp (-(2*a+2)*likelihoodScale N)) := by
    rw [←Measure.map_apply hy hG.1.compl]
    change (curJointLaw F N s).map (fun p=>shift p.1 p.2) Gᶜ≤_
    rw [hmapy]
    simpa only [one_mul] using hG.2
  have hGx : μ (x ⁻¹' Ghᶜ)≤ENNReal.ofReal (Real.exp (-(2*a+2)*likelihoodScale N)) := by
    rw [←Measure.map_apply hx hGh.1.compl]
    change (curJointLaw F N s).map Prod.fst Ghᶜ≤_
    rw [hmapx]
    simpa only [one_mul] using hGh.2
  have hu : μ U=0 := cur_joint_unit s P hP Bs T pad Cf cf hF hhat hprob hunit
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by have := hF.two; omega)) (by norm_num [eta])
  have hB : μ B≤ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N)) := by
    unfold B
    refine (measure_union_le _ _).trans ?_
    rw [hu,add_zero]
    refine (measure_union_le _ _).trans ?_
    have H := (measure_union_le (μ:=μ) (y ⁻¹' Gᶜ) (x ⁻¹' Ghᶜ)).trans (add_le_add hGy hGx)
    refine (add_le_add H hJp).trans ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-(2*a+2)*likelihoodScale N)=Real.exp (-2*a*likelihoodScale N)/Real.exp (2*likelihoodScale N) := by
      rw [←Real.exp_sub]; congr 1; ring
    rw [he]
    have H' : 3≤Real.exp (2*likelihoodScale N) := by linarith [Real.add_one_le_exp (2*likelihoodScale N)]
    have hpos := Real.exp_pos (2*likelihoodScale N)
    calc
      _ = Real.exp (-2*a*likelihoodScale N)*(3/Real.exp (2*likelihoodScale N)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le ((div_le_one hpos).mpr H')
  exact cur_offgood_of_joint s a P hP Bs T pad Cf cf hF hhat hprob B hBm Q
    (fun Zh ξ h=>by
      have he : (Zh,ξ)∉y ⁻¹' Gᶜ ∧ (Zh,ξ)∉x ⁻¹' Ghᶜ ∧ (Zh,ξ)∈J ∧ (Zh,ξ)∉U := by
        simpa only [B,mem_union,not_or,notMem_compl_iff,and_assoc] using h
      exact hQ Zh ξ (by simpa [y] using he.1) (by simpa [x] using he.2.1) he.2.2.1 (by simpa [U] using he.2.2.2)) hB

end ChaosF.Proofs
