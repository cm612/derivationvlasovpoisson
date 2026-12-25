module
public import RepulsiveChaos.Fast.Metric
public import RepulsiveChaos.Fast.Impact.ImpactScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- P7.1: integrated frame path, with only H>0 (no speed-level restriction). -/
theorem frameZ_integral_repr {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (b : Frame) (l : Fin n) :
    IntegrableOn (fun τ => frameH a P H τ b l) (Icc 0 (H*s)) ∧
    ∀ τ ∈ Icc 0 (H*s), frameZ a P H τ b l = frameZ a P H 0 b l + ∫ σ in Icc 0 τ, frameH a P H σ b l := by
  have hmap : MapsTo (fun t : ℝ => t/H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hH.le,((div_le_iff₀ hH).2 (by linarith [ht.2])).trans hs.2⟩
  have hx := (ha.continuous_x l).comp (continuousOn_id.div_const H) hmap
  have hv : ContinuousOn (fun t => scaledV a H t l) (Icc 0 (H*s)) := by
    unfold scaledV
    exact (continuousOn_const (c := H⁻¹)).smul ((ha.continuous_v l).comp (continuousOn_id.div_const H) hmap)
  have hfZ : ∀ t, frameZ a P H t b l = StressChord.chordProjST P (a.x (t/H) l-t • frameVec b)+
      t • spaceTimeVector 1 0 := by
    intro t
    unfold frameZ
    rw [StressChord.chord_spaceTimeVector_add,StressChord.chordProjST_apply]
  have hfH : ∀ t, frameH a P H t b l = StressChord.chordProjST P (scaledV a H t l-frameVec b)+spaceTimeVector 1 0 := by
    intro t
    unfold frameH
    rw [StressChord.chord_spaceTimeVector_add,one_smul,StressChord.chordProjST_apply]
  have hZc : ContinuousOn (fun t => frameZ a P H t b l) (Icc 0 (H*s)) := by
    simp_rw [hfZ]
    exact ((StressChord.chordProjST P).continuous.comp_continuousOn
        (hx.sub (continuousOn_id.smul continuousOn_const))).add (continuousOn_id.smul continuousOn_const)
  have hHc : ContinuousOn (fun t => frameH a P H t b l) (Icc 0 (H*s)) := by
    simp_rw [hfH]
    exact ((StressChord.chordProjST P).continuous.comp_continuousOn (hv.sub continuousOn_const)).add continuousOn_const
  have hZd : ∀ t ∈ Ioo 0 (H*s), HasDerivAt (fun τ => frameZ a P H τ b l) (frameH a P H t b l) t := by
    intro t ht
    have ht0 : 0 < t/H := div_pos ht.1 hH
    have htT : t/H < p.T := ((div_lt_iff₀ hH).2 (by linarith [ht.2])).trans_le hs.2
    have hx0 := (ha.pos_ode l (t/H) ⟨ht0.le,htT.le⟩).hasDerivAt (Icc_mem_nhds ht0 htT)
    have hdiv : HasDerivAt (fun u : ℝ => u/H) (1/H) t := (hasDerivAt_id' t).div_const H
    have hxd : HasDerivAt (fun u => a.x (u/H) l) (scaledV a H t l) t := by
      simpa [scaledV,one_div,Function.comp_def] using hx0.scomp t hdiv
    have h2 : HasDerivAt (fun u : ℝ => u • frameVec b) (frameVec b) t := by
      simpa using (hasDerivAt_id t).smul_const (frameVec b)
    have hP := (StressChord.chordProjST P).hasFDerivAt.comp_hasDerivAt t (hxd.sub h2)
    have hT : HasDerivAt (fun u : ℝ => u • (spaceTimeVector 1 0 : Space (d+1))) (spaceTimeVector 1 0) t := by
      simpa using (hasDerivAt_id t).smul_const (spaceTimeVector 1 0 : Space (d+1))
    simp_rw [hfZ,hfH]
    exact hP.add hT
  refine ⟨hHc.integrableOn_Icc,?_⟩
  intro t ht
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  have hI : IntervalIntegrable (fun τ => frameH a P H τ b l) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hHc.mono hsub).integrableOn_Icc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hZc.mono hsub)
    (fun τ hτ => hZd τ ⟨hτ.1,hτ.2.trans_le ht.2⟩) hI
  rw [intervalIntegral.integral_of_le ht.1,restrict_Ioc_eq_restrict_Icc] at h
  rw [h]
  abel

/-- P7.2: exact partition by exterior quality. -/
theorem levelBudget_split {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho c : ℝ) (tests : FrameTests d) :
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ ¬ fastExteriorGood a H c i j e) +
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) := by
  classical
  unfold levelBudget
  simp only [← mul_add,← Finset.sum_add_distrib,← ENNReal.tsum_add]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases he : retainedExcursion a H s rho i j e <;>
    by_cases hf : fastPassage p a H c i j e <;>
    by_cases hg : fastExteriorGood a H c i j e <;> simp [he,hf,hg]

/-- P7.3 from the already-proved exterior scalar reduction. -/
theorem exterior_discard_final (D Delta sigma B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → StressData p a → ∀ H s, speedScale p H → s ∈ Icc 0 p.T →
      stressJ p a s < ⊤ →
      Real.sqrt (ell p H * p.k) * budgetE a s / H ≤ C * Real.sqrt p.lam * (stressJReal p a s) ^ (3 / 2 : ℝ) := by
  refine ⟨B+1,by linarith,?_⟩
  intro n p a hp ha H s hH hs hJ
  refine (impact_exterior_scalar p a ha H s hH.choose_spec.2.1 hs hJ).trans ?_
  rw [hp.2.2.2]
  have hJ' : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  gcongr
  linarith

theorem velocityWeight_shift (w w' : Pos) : velocityWeight w ≤ Real.exp ‖w' - w‖ * velocityWeight w' := by
  have h := StressChord.velocityWeight_harnack w' (w-w')
  rw [show w'+(w-w')=w by abel,norm_sub_rev] at h
  exact h

theorem slope_gap_at_min {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d) {R : ℝ}
    {z₀ z₁ ξ : Space d} (hz₀ : z₀ ∈ Metric.closedBall center R) (hz₁ : z₁ ∈ Metric.closedBall center R)
    (hξ : ξ ∈ supportSlopes φ z₀) :
    supportGap φ center ξ z₀ R = 0 ∧ supportGap φ center ξ z₁ R ≤ 2 * ‖z₁-z₀‖ := by
  have hR : 0 ≤ R := (dist_nonneg (x:=z₀) (y:=center)).trans hz₀
  have h0 := (supportGap_facts hφ center hR hz₀).2.1 ξ hξ
  refine ⟨h0,?_⟩
  have hξnorm : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using ConvexProof.supportSlopes_subset_ball hφ z₀ hξ
  have hφlip := hφ.2.dist_le_mul z₁ z₀
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at hφlip
  have hinner := (real_inner_le_norm ξ (z₀-z₁)).trans (mul_le_of_le_one_left (norm_nonneg _) hξnorm)
  rw [inner_sub_right,norm_sub_rev] at hinner
  unfold supportGap at *
  linarith [(abs_le.mp hφlip).2]

end RepulsiveChaos
