module
public import RepulsiveChaos.Step.Rest.ExteriorAbsRows

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT5 with the necessary whole-components premise; in fact no restriction
on the size of the union is needed. -/
theorem exterior_abs_row_integral_whole (δ σ T pad Cdata cdata : ℝ) (tuning : StepTuning)
    (ht : tuning.Valid) (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (B : ℝ) (hB : 0<B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ steps : Finset (ℝ × ℝ), steps.card≤N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2≤stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ J : Finset (Fin N), WholeComponents (physical s) s.a s.b (stepSide tuning N) J →
            physicalExterior δ σ (physical s) (fun _ => J) s.a s.b≤C*(J.card:ℝ)*spacingD N := by
  obtain ⟨χ,hχ⟩ := radialCutoff_exists
  let conf := B+4
  have hconf : 0<conf := by dsimp [conf]; positivity
  have hσ1 : σ<1 := by linarith
  obtain ⟨Ct,hCt,K,N₁,hTest⟩ := exterior_step_test δ σ T pad Cdata cdata conf tuning.c₀ χ hχ
    hδ hδ' hσ hσ' hconf ht.1
  obtain ⟨N₂,hN₂⟩ := stop_grid_absorb δ hδ' 3
  obtain ⟨Cg,c,hCg,hc,N₃,htr⟩ := transferred_tests δ σ T pad Cdata cdata B conf 0
    hδ hδ' hσ hσ1 hB (by dsimp [conf]; linarith)
  let C := max Cg (Ct+1)
  refine ⟨C,c,hCg.trans_le (le_max_left _ _),hc,max N₁ (max N₂ N₃),?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNN₁ : N₁≤N := (le_max_left _ _).trans hN
  have hNN₂ : N₂≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN₃ : N₃≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNn : 1≤N := by omega
  let d := stepSide tuning N
  let p := likelihoodScale δ N
  have hd : 0<d := by unfold d stepSide; exact mul_pos ht.1 (spacingD_pos (by omega))
  have hD : 0<spacingD N := spacingD_pos (by omega)
  let Bad : Set (Config N) := {Z | ∃ i, Ct<exteriorAbsRow χ δ σ d Z i}
  let A : Set (ℝ × Config N) := univ ×ˢ Bad
  have hBad : MeasurableSet Bad := by
    have he : Bad = ⋃ i : Fin N, {Z | Ct<exteriorAbsRow χ δ σ d Z i} := by ext Z; simp [Bad]
    rw [he]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (exteriorAbsRow_continuous hNn χ hχ δ σ d hσ hσ1 i).measurable
  have hA : MeasurableSet A := MeasurableSet.univ.prod hBad
  have hprob (t : ℝ) (htm : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-conf*p)) := by
    obtain ⟨G,hG,h⟩ := hTest f hf N hNN₁ hN2 t htm Finset.univ
    have hsub : {Z | (t,Z)∈A}⊆Gᶜ := by
      intro Z hZ hZG
      obtain ⟨i,hi⟩ := hZ.2
      exact (not_lt_of_ge ((h Z hZG).2.2 i)) hi
    exact (measure_mono hsub).trans (by simpa using hG.2)
  obtain ⟨G,hG,hTr⟩ := htr f hf N hNN₃ hN2 ∅ (by simp) (by simp) A hA hprob
  have hG' := sampleGood_inter_goodInitial hNn hσ hσ1 hf hG
  refine ⟨G∩goodInitial δ σ,⟨hG'.1,hG'.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩,inter_subset_right,?_⟩
  intro Z hZ ab hab hstop
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  let γ := fun t => particleFlow δ σ t Z
  let Ebad := {t : ℝ | γ t∈Bad}
  have hcγ : Continuous γ := particleFlow_cont_all δ σ Z
  have hEb : MeasurableSet Ebad := hcγ.measurable hBad
  have hvol : volume (Icc ab.1 ab.2 ∩ Ebad) ≤ ENNReal.ofReal (Real.exp (-p)) := by
    refine (measure_mono (fun t h => ?_)).trans (hTr Z hZ.1).2
    exact ⟨⟨ha.1.trans h.1.1,h.1.2.trans hstop⟩,mem_univ _,h.2⟩
  have hlen' : ab.2-ab.1≤spacingD N := by
    refine hlen.trans ?_
    unfold stepLength stepSide
    exact (mul_le_mul_of_nonneg_right ht.2.2.2.1 (hd.le)).trans
      (by simpa [d,stepSide] using mul_le_mul_of_nonneg_right ht.2.1 hD.le)
  have hpoly : (N:ℝ)^2*Real.exp (-p)≤spacingD N := by
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hp := hN₂ N hNN₂
    have h1 : (N:ℝ)^2*Real.exp (-p)≤(N:ℝ)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hn).mpr
      simpa [one_div, mul_assoc, mul_comm, mul_left_comm, pow_succ] using hp
    refine h1.trans ?_
    unfold spacingD
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNn) (by norm_num)
  have hrow (i : Fin N) : (∫ t in Icc ab.1 ab.2,exteriorAbsRow χ δ σ d (γ t) i)≤(Ct+1)*spacingD N := by
    have hc := (exteriorAbsRow_continuous hNn χ hχ δ σ d hσ hσ1 i).comp hcγ
    have hh := exceptional_integral_bound ab.1 ab.2 hb.1 _ hc Ebad hEb Ct ((N:ℝ)^2)
      (Real.exp (-p)) (by positivity) (Real.exp_pos _).le hvol
      (fun t ht h => le_of_not_gt (fun hp => h ⟨i,hp⟩))
      (fun t ht => (exteriorAbsRow_cap hNn χ hχ δ σ d hδ hσ hσ1 (γ t) i).2.trans (by linarith))
    rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc] at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hlen' hCt.le])
  dsimp
  intro J hJ
  have hK := (coreForce_bound (coreRadius_pos hNn δ) hσ hσ1).1
  have hcont (i : Fin N) : Continuous (fun t => ∑ j ∈ Finset.univ.filter (fun j => j∉J),
      physicalPairForce δ σ (γ t) i j) := by
    apply continuous_finsetSum
    intro j _
    unfold physicalPairForce
    exact continuous_const.mul (hK.comp ((continuous_fst.comp ((continuous_apply i).comp hcγ)).sub
      (continuous_fst.comp ((continuous_apply j).comp hcγ)))).norm
  have hint (i : Fin N) := (hcont i).continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=ab.1) (b:=ab.2))
  have hs (i : Fin N) (hi : i∈J) : (∫ t in Icc ab.1 ab.2,∑ j∈Finset.univ.filter (fun j => j∉J),
      physicalPairForce δ σ (γ t) i j)≤(Ct+1)*spacingD N := by
    refine (setIntegral_mono_on (hint i)
      (((exteriorAbsRow_continuous hNn χ hχ δ σ d hσ hσ1 i).comp hcγ).continuousOn.integrableOn_compact isCompact_Icc)
      isClosed_Icc.measurableSet
      (fun t ht => whole_component_exterior_le hNn χ hχ δ σ d ab.1 ab.2 hd γ J hJ t ht i hi)).trans (hrow i)
  unfold physicalExterior
  change (∫ t in Icc ab.1 ab.2,∑ i∈J,∑ j∈Finset.univ.filter (fun j => j∉J),
      physicalPairForce δ σ (γ t) i j)≤_
  rw [integral_finsetSum _ (fun i _ => hint i)]
  calc
    _ ≤ ∑ i∈J,(Ct+1)*spacingD N := Finset.sum_le_sum hs
    _ = (Ct+1)*(J.card:ℝ)*spacingD N := by simp [nsmul_eq_mul];ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end RepulsiveChaos.StepRest
