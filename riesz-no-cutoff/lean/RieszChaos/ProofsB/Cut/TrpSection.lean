module

public import RieszChaos.ProofsB.Cut.TrpJoint
public import RieszChaos.ProofsB.Cut.CutSymbolMeas
public import RieszChaos.ProofsB.S5.S5OneStepCore
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.S11DetForce01
public import RieszChaos.Proofs.PulledBackContinuity

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped InnerProductSpace

theorem cut_triple_raw_measurable (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (ha : Measurable (Function.uncurry (fun t => D.a N (flowClamp D.T t))))
    (i j : Fin N) :
    Measurable (fun p : Config N × ℝ => cut_raw D n N s i j p.2 p.1) := by
  let a : ℝ → Phase → Pos := fun t => D.a N (flowClamp D.T t)
  have hm := cut_meas_predictedSymbol (a := a) ha D.hχ D.row D.flow n hN i j
  let e : Config N × ℝ → (ℝ × Config N) × ℝ := fun p => ((s, p.1), p.2)
  have he : Measurable e :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hh := hm.comp he
  simpa only [e, Function.comp_def, cut_raw, a] using hh

theorem cut_triple_symbol_clamp_continuous (D : CutTrial) (N : ℕ)
    (ha : ContinuousOn (Function.uncurry (D.a N))
      (profileTimeInterval D.T ×ˢ (univ : Set Phase))) :
    Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t))) := by
  let C : ℝ × Phase → ℝ × Phase := fun p => (flowClamp D.T p.1, p.2)
  have hc : Continuous C := ((continuous_flowClamp _).comp continuous_fst).prodMk continuous_snd
  exact continuousOn_univ.mp (ha.comp hc.continuousOn fun p _ =>
    ⟨flowClamp_mem D.hT p.1, mem_univ p.2⟩)

private theorem cut_triple_tested_cont (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun u => testedPath D.α D.χ D.row D.flow.Φ n s N i j k n u Z)
      (Icc 0 (signH D.row N)) := by
  let h := signH D.row N
  have hh : 0 ≤ h := (lengthScale_pos D.row.h hN).le
  have hh1 : h ≤ 1 := signH_le_one'' D.row D.hrow hN
  let B := fun t k u => backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t k u Z
  let P := fun k t u => testedPath D.α D.χ D.row D.flow.Φ n s N i j k t u Z
  have hind (k : Fin N) : ContinuousOn (fun u => independentPath D.flow.Φ s u (Z k))
      (Icc 0 h) :=
    continuousOn_independentPath D.flow.characteristic hs D.hT.le hh1 (Z k)
  have hB (t : ℕ) (k : Fin N) : ContinuousOn (B t k) (Icc 0 h) := by
    induction t generalizing k with
    | zero => exact hind k
    | succ t ih =>
      by_cases hk : k = i ∨ k = j
      · simpa [B, backgroundPath, hk] using hind k
      · simp only [B, backgroundPath, dite_eq_right hk]
        refine continuousOn_integralUpdate _ _ hh (continuousOn_smul_const_fun ?_ _)
        refine continuousOn_finsetSum _ fun l _ => ?_
        exact continuousOn_predictionQ_comp D.hχ ((ih k).sub (ih l))
  have hP (t : ℕ) : ContinuousOn (P k t) (Icc 0 h) := by
    induction t with
    | zero => exact hind k
    | succ t ih =>
      simp only [P, testedPath]
      refine continuousOn_integralUpdate _ _ hh (continuousOn_smul_const_fun ?_ _)
      refine continuousOn_finsetSum _ fun l _ => ?_
      exact continuousOn_predictionQ_comp D.hχ (ih.sub (hB n l))
  exact hP n

theorem cut_triple_raw_continuousOn (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hs : s ∈ Icc 0 D.T) (i j : Fin N) (hij : i ≠ j) (Z : Config N)
    (ha : Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t)))) :
    ContinuousOn (fun u => cut_raw D n N s i j u Z) (Icc 0 (signH D.row N)) := by
  let I := Icc (0 : ℝ) (signH D.row N)
  let P := fun k u => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
  have hi : ContinuousOn (P i) I := by
    simpa [P, predictedPath, hij] using cut_triple_tested_cont D n N hN s hs i j i Z
  have hj : ContinuousOn (P j) I := by
    simpa [P, predictedPath, hij, hij.symm] using cut_triple_tested_cont D n N hN s hs i j j Z
  have ht : ContinuousOn (fun u : ℝ => s + u) I :=
    (continuous_const.add continuous_id).continuousOn
  have hai := ha.comp_continuousOn (ht.prodMk hi)
  have haj := ha.comp_continuousOn (ht.prodMk hj)
  have hF : Continuous (predictionForce D.α D.χ D.row N) :=
    continuous_iff_continuousAt.mpr fun Y =>
      (S11.differentiableAt_predictionForce D.hχ D.hrow hN Y).continuousAt
  have hpos := (continuous_fst.comp_continuousOn hi).sub (continuous_fst.comp_continuousOn hj)
  have hvel := (continuous_snd.comp_continuousOn hi).sub (continuous_snd.comp_continuousOn hj)
  have hW := signW_pos D.row hN
  have hc : ContinuousOn (fun u => D.χ (‖velocity (P i u) - velocity (P j u)‖ / signW D.row N)) I := by
    refine ((contDiff_smoothExtend D.hχ).continuous.comp_continuousOn (hvel.norm.div_const (signW D.row N))).congr ?_
    intro u _
    exact (smoothExtend_eq_chi_of_nonneg D.hχ
      (div_nonneg (norm_nonneg (velocity (P i u) - velocity (P j u))) hW.le)).symm
  exact ((hai.sub haj).inner (hF.comp_continuousOn hpos)).mul (continuousOn_const.sub hc)

/-- The original density and the polynomial-symbol trials supply continuous
clamped symbols through their profile hypotheses. -/
theorem cut_triple_symbol_of_base (D : CutTrial) (N : ℕ)
    (hg : BaseProfile D.α D.T D.g)
    (ha : D.a N = velocityScore D.g ∨ UniformPolynomialSymbolBounds D.T (D.a N)) :
    Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t))) := by
  apply cut_triple_symbol_clamp_continuous
  rcases ha with h | h
  · rw [h]
    exact RieszChaos.Proofs.pr_score_continuousOn hg.toC2
  · exact h.continuous

end RieszChaos.ProofsB
