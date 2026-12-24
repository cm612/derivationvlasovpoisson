module
public import RepulsiveChaos.Likelihood.Outer.ChainRaw

/-! A05: differentiate the triangular time average along the reference
characteristics. The time derivative uses the translated interval identity,
not a bound on temporal score derivatives. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable def outerRoll (U : ℝ → PairPhase → ℝ) (q τ : ℝ) (s : ℝ) (p : PairPhase) :=
  q * ∫ r in Icc 0 τ, (1-r/τ)*U (s+r) p

noncomputable def outerRollD (D : ℝ → PairPhase → PairDual) (q τ : ℝ) (s : ℝ) (p : PairPhase) :=
  q • ∫ r in Icc 0 τ, (1-r/τ) • D (s+r) p

noncomputable def outerRollTime (U : ℝ → PairPhase → ℝ) (q τ : ℝ) (s : ℝ) (p : PairPhase) :=
  q * (-U s p + τ⁻¹ * ∫ r in Icc 0 τ, U (s+r) p)

theorem outer_roll_diff (U : ℝ → PairPhase → ℝ) (D : ℝ → PairPhase → PairDual)
    (hU : Continuous (Function.uncurry U)) (hD : Continuous (Function.uncurry D))
    {M B : ℝ} (hM : ∀ s p, ‖U s p‖ ≤ M) (hB : ∀ s p, ‖D s p‖ ≤ B)
    (hderiv : ∀ s p, HasFDerivAt (U s) (D s p) p) (q : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (∀ s p, HasFDerivAt (outerRoll U q τ s) (outerRollD D q τ s p) p) ∧
    Continuous (Function.uncurry (outerRollD D q τ)) ∧
    (∀ s p, HasDerivAt (fun u => outerRoll U q τ u p) (outerRollTime U q τ s p) s) ∧
    Continuous (Function.uncurry (outerRollTime U q τ)) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 τ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let F : ℝ → PairPhase → ℝ → ℝ := fun s p r =>
    (1-tpClamp τ r/τ)*U (s+tpClamp τ r) p
  let A : ℝ → PairPhase → ℝ → PairDual := fun s p r =>
    (1-tpClamp τ r/τ) • D (s+tpClamp τ r) p
  have hm : Continuous (fun p : (ℝ × PairPhase) × ℝ => (p.1.1+tpClamp τ p.2,p.1.2)) := by
    exact ((continuous_fst.comp continuous_fst).add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hw : Continuous (fun p : (ℝ × PairPhase) × ℝ => 1-tpClamp τ p.2/τ) :=
    continuous_const.sub (((tpClamp_continuous τ).comp continuous_snd).div_const _)
  have hFc : Continuous (fun p : (ℝ × PairPhase) × ℝ => F p.1.1 p.1.2 p.2) :=
    hw.mul (hU.comp hm)
  have hAc : Continuous (fun p : (ℝ × PairPhase) × ℝ => A p.1.1 p.1.2 p.2) :=
    hw.smul (hD.comp hm)
  have hwB (r : ℝ) : ‖1-tpClamp τ r/τ‖ ≤ 1 := by
    have hr := tpClamp_mem hτ.le r
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(div_le_one hτ).mpr hr.2,div_nonneg hr.1 hτ.le]
  have hFb (s : ℝ) (p : PairPhase) (r : ℝ) : ‖F s p r‖ ≤ M := by
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwB r)).trans (hM _ _)
  have hAb (s : ℝ) (p : PairPhase) (r : ℝ) : ‖A s p r‖ ≤ B := by
    unfold A
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwB r)).trans (hB _ _)
  have hd (s : ℝ) (p : PairPhase) (r : ℝ) :
      HasFDerivAt (fun x => F s x r) (A s p r) p :=
    (hderiv _ p).const_mul _
  obtain ⟨h1,h2,h3⟩ := outer_pair_integral ν F A hFc hAc hFb hAb hd
  have heF (s : ℝ) (p : PairPhase) :
      outerRoll U q τ s p = q*∫ r, F s p r ∂ν := by
    unfold outerRoll
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    simp [F,tpClamp_of_mem hr]
  have heA (s : ℝ) (p : PairPhase) :
      outerRollD D q τ s p = q • ∫ r, A s p r ∂ν := by
    unfold outerRollD
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    simp [A,tpClamp_of_mem hr]
  refine ⟨?_,?_,?_,?_⟩
  · intro s p
    have he : outerRoll U q τ s = fun x => q*∫ r, F s x r ∂ν := funext (heF s)
    rw [he,heA]
    exact (h3 s p).const_mul q
  · have hh := (show Continuous (fun _ : ℝ × PairPhase => q) from continuous_const).smul h2
    convert hh using 1
    funext p
    exact heA p.1 p.2
  · intro s p
    have hG : Continuous (fun u => U u p) := hU.comp (continuous_id.prodMk continuous_const)
    have hd := tp_deriv_avg (a:=s-1) (b:=s+τ+1) hG.continuousOn hτ
      (show s-1<s by linarith) (show s+τ<s+τ+1 by linarith)
    exact hd.const_mul q
  · have hJ : Continuous (fun p : ℝ × PairPhase => ∫ r, U (p.1+tpClamp τ r) p.2 ∂ν) := by
      apply continuous_of_dominated (bound:=fun _ => M)
      · intro p
        have hmp : Continuous (fun r : ℝ => (p.1+tpClamp τ r,p.2)) :=
          (continuous_const.add (tpClamp_continuous τ)).prodMk continuous_const
        exact (hU.comp hmp).aestronglyMeasurable
      · exact fun p => ae_of_all _ fun r => hM _ _
      · exact integrable_const _
      · refine ae_of_all _ fun r => ?_
        have hmp : Continuous (fun p : ℝ × PairPhase => (p.1+tpClamp τ r,p.2)) := by fun_prop
        exact hU.comp hmp
    have he (p : ℝ × PairPhase) : (∫ r in Icc 0 τ, U (p.1+r) p.2) =
        ∫ r, U (p.1+tpClamp τ r) p.2 ∂ν := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change U (p.1+r) p.2 = U (p.1+tpClamp τ r) p.2
      rw [tpClamp_of_mem hr]
    have hh := (show Continuous (fun _ : ℝ × PairPhase => q) from continuous_const).mul
      (hU.neg.add ((show Continuous (fun _ : ℝ × PairPhase => τ⁻¹) from continuous_const).mul hJ))
    convert hh using 1
    funext p
    change q*(-U p.1 p.2+τ⁻¹*(∫ r in Icc 0 τ, U (p.1+r) p.2)) =
      q*(-U p.1 p.2+τ⁻¹*(∫ r, U (p.1+tpClamp τ r) p.2 ∂ν))
    rw [he p]

end RepulsiveChaos
