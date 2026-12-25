module
public import RepulsiveChaos.Stress.Rest.Removable.TransitionGatedPair
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDensityBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

set_option maxHeartbeats 3000000 in
/-- G9: the transition budget for the velocity-Hessian scalar, including a
growing list. The endpoint direction budget is read froM the empty frame test
at H = 1. -/
theorem jump_transition (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    JumpTransition sigma B := by
  unfold JumpTransition
  obtain ⟨Cθ,hCθ,hθsmooth,hθ,_,_⟩ := theta_facts
  obtain ⟨_,_,_,_,_,Cψ,hCψ0,hCψ⟩ := stressPsi_facts
  obtain ⟨CD,hCD,hDbd⟩ := growingTransitionDensity_budget hCψ0
  obtain ⟨CF,hCF,hFbd⟩ := fast_endpoint_excursions
  obtain ⟨CE,hCE,hEfin⟩ := excursionBudget_lt_top
  refine ⟨ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4+1)),by have := zero_lt_one.trans_le (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg); positivity,?_⟩
  intro n p a _ _ ha M hm m Tn c ρ β Cs Jc hρ hP
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl,hT⟩ 0)
  have hH := pressure_speed_one p ha.valid
  obtain ⟨hW,hTr,hB',hE'⟩ := (budgets_continuous_nonneg p a ha).2.2.2.1 p.T hTmem
  let E := (excursionBudget p a p.T).toReal
  let L := p.lam*(p.k:ℝ)^2
  let U := budgetT p a p.T+budgetW p a p.T
  let V := p.lam*(budgetB p a p.T+p.k*budgetE a p.T)
  have hL : 0 ≤ L := by unfold L; positivity
  have hU : 0 ≤ U := add_nonneg hTr hW
  have hV : 0 ≤ V := by unfold V; positivity
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  let Jp := fun (i j : Fin n) => ∑ α, if i ∈ M (ρ α) ∧ j ∈ M (ρ α) then
    stressMu (relR a (ρ α) i j)*bumpHessSize Tn (c α) (β α) a (ρ α) i j else 0
  let J := ∑ α, ∑ i ∈ M (ρ α), ∑ j ∈ (M (ρ α)).filter (fun j => i < j),
    stressMu (relR a (ρ α) i j)*bumpHessSize Tn (c α) (β α) a (ρ α) i j
  have hJp (i j : Fin n) : 0 ≤ Jp i j := by
    apply Finset.sum_nonneg
    intro α _
    split_ifs
    · exact mul_nonneg (stressMu_pos_le_one _).1.le (bumpHessSize_nonneg _ _ _ _ _ _ _)
    · exact le_rfl
  have hJeq : (∑ i,∑ j ∈ Finset.Ioi i,Jp i j) = J := by
    let w := fun (α : Fin m) (i j : Fin n) =>
      if i ∈ M (ρ α) ∧ j ∈ M (ρ α) then
        stressMu (relR a (ρ α) i j)*bumpHessSize Tn (c α) (β α) a (ρ α) i j else 0
    change (∑ i,∑ j ∈ Finset.Ioi i,∑ α,w α i j) = _
    have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i,∑ α,w α i j) = ∑ α,∑ j ∈ Finset.Ioi i,w α i j := Finset.sum_comm
    simp_rw [hrow]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun α _ => sum_Ioi_ite _ _)
  have hJ0 : 0 ≤ J := by rw [← hJeq]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hJp i j))
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let F := fun (i j : Fin n) ρ => fastLevel a 1 p.T ρ i j
  let R := fun (i j : Fin n) ρ => pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  let D := fun i j : Fin n => ∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t
  let K := fun (i j : Fin n) t => deriv stressTheta (relR a t i j) *
    inner ℝ (relN a t i j) (relV a t i j)*scalarK (gatedSum Tn c ρ β) a t i j
  let Z := fun i j => ∫ t in Icc 0 p.T,(growingPairSet M p.T i j).indicator (K i j) t
  have hD0 (i j : Fin n) : 0 ≤ D i j :=
    integral_nonneg (growingTransitionDensity_nonneg a ha.valid hCs hCψ0 i j)
  have hK (i j : Fin n) (hj : j ∈ Finset.Ioi i) : IntegrableOn
      ((growingPairSet M p.T i j).indicator (K i j)) (Icc 0 p.T) := by
    have hij := (Finset.mem_Ioi.mp hj).ne
    have hr := theta_pair_continuousOn a ha hij
    have hn := scaledN_cont ha (le_refl (1:ℝ)) hTmem hij
    have hn' : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by simpa [scaledN] using hn
    have hv : ContinuousOn (fun t => relV a t i j) (Icc 0 p.T) := (ha.continuous_v i).sub (ha.continuous_v j)
    let Lα := fun α t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j)*scalarK (bumpIn Tn (c α) (β α)) a t i j
    have hα (α : Fin m) : IntegrableOn (Lα α) (Icc 0 p.T) :=
      ((hr.mul (hn'.inner hv)).mul (scalarK_continuousOn a ha _ (packed_score_single hP α) hij)).integrableOn_compact isCompact_Icc
    have hEq : K i j = fun t => ∑ α,(Iio (ρ α)).indicator (Lα α) t := by
      funext t
      unfold K Lα
      rw [scalarK_gated_indicator Tn c ρ β hP.1,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      by_cases h : t < ρ α <;> simp [Set.indicator_apply,h]
    rw [hEq]
    exact (integrable_finsetSum _ (fun α _ => (hα α).indicator measurableSet_Iio)).indicator (growingPairSet_measurable hm i j)
  have hZ : (∫ t in Icc 0 p.T,∑ i ∈ M t,∑ j ∈ (M t).filter (fun j => i < j),K i j t) =
      ∑ i,∑ j ∈ Finset.Ioi i,Z i j := by
    calc
      _ = ∫ t in Icc 0 p.T,∑ i,∑ j ∈ Finset.Ioi i,(growingPairSet M p.T i j).indicator (K i j) t :=
        setIntegral_congr_fun measurableSet_Icc (fun t ht => memSum_eq_indicator K ht)
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hK i))]
        exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (hK i))
  have hFm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (F i j) μ :=
    fastLevel_aemeasurable p a ha hH hTmem i j (Finset.mem_Ioi.mp hj).ne
  have hRm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (R i j) μ :=
    pairBudget_aemeasurable p a ha hH hTmem growingProj growingEmptyFrames growingEmptyFrames_valid i j (Finset.mem_Ioi.mp hj).ne
  have hsumint (X : Fin n → Fin n → ℝ → ℝ≥0∞)
      (hX : ∀ i j, j ∈ Finset.Ioi i → AEMeasurable (X i j) μ) :
      (∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,X i j ρ ∂μ) =
        ∫⁻ ρ,∑ i,∑ j ∈ Finset.Ioi i,X i j ρ ∂μ := by
    have hrow (i : Fin n) : AEMeasurable (fun ρ => ∑ j ∈ Finset.Ioi i,X i j ρ) μ := by
      have hh := Finset.aemeasurable_sum (Finset.Ioi i) (f:=fun j ρ => X i j ρ) (hX i)
      convert hh using 1
      funext ρ
      rw [Finset.sum_apply]
    rw [lintegral_finsetSum' _ (fun i _ => hrow i)]
    exact Finset.sum_congr rfl (fun i _ => (lintegral_finsetSum' _ (hX i)).symm)
  have hFsum : ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,F i j ρ ∂μ) ≤
      ENNReal.ofReal (CF*budgetW p a p.T) := by
    rw [hsumint F hFm]
    simpa [F,μ,fastLevel,ell] using hFbd p a ha hH hTmem
  have hRsum : ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,R i j ρ ∂μ) ≤
      ENNReal.ofReal E := by
    rw [hsumint R hRm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hEq (ρ : ℝ) : ENNReal.ofReal p.lam*∑ i,∑ j ∈ Finset.Ioi i,R i j ρ =
        levelBudget p a growingProj 1 p.T ρ growingEmptyFrames (fun _ _ _ => True) := by
      simp [R,levelBudget,pairLevel,ell]
    simp only [hEq]
    have hfin : excursionBudget p a p.T ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEfin p a ha p.T hTmem)
    unfold E
    rw [ENNReal.ofReal_toReal hfin]
    apply le_sSup
    exact ⟨1,Or.inl rfl,growingProj,1,growingEmptyFrames,hH,growingEmptyFrames_valid,rfl⟩
  have hDsum : ENNReal.ofReal p.lam * (∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j)) ≤
      ENNReal.ofReal (CD*Cs*(L+U+V)) := by
    have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j)) =
        ENNReal.ofReal (∑ j ∈ Finset.Ioi i,D i j) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => hD0 i j)).symm
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD0 i j)),
      ← ENNReal.ofReal_mul hlam.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := hDbd p a ha hCs
    unfold D L U V
    convert hh using 1 <;> ring
  have hCsum : ENNReal.ofReal p.lam*(∑ i : Fin n,∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) ≤
      ENNReal.ofReal (2*Cθ*Cs*L) := by
    have hrow (i : Fin n) : (∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) =
        ENNReal.ofReal (∑ _j ∈ Finset.Ioi i,2*Cθ*Cs) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)).symm
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => by positivity)),
      ← ENNReal.ofReal_mul hlam.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_left (pair_constants_sum_le ha.count (show 0 ≤ 2*Cθ*Cs by positivity)) hlam.le
    unfold L
    convert hh using 1 <;> ring
  have hJsum : ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (Jp i j)) ≤
      ENNReal.ofReal (p.lam*J) := by
    have hrow (i : Fin n) : (∑ j ∈ Finset.Ioi i,ENNReal.ofReal (Jp i j)) =
        ENNReal.ofReal (∑ j ∈ Finset.Ioi i,Jp i j) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => hJp i j)).symm
    simp_rw [hrow]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hJp i j)),
      ← ENNReal.ofReal_mul hlam.le,hJeq]
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      ENNReal.ofReal |Z i j| ≤ ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (D i j)+ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)+ENNReal.ofReal (Jp i j)) :=
    gated_transition_pair a ha ρ hρ hP hCψ hθ (Finset.mem_Ioi.mp hj).ne hm
  have htotal : ENNReal.ofReal (p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) ≤
      ENNReal.ofReal (2*Cθ*Cs*L)+ENNReal.ofReal Cθ*(ENNReal.ofReal (CD*Cs*(L+U+V))+
        ENNReal.ofReal (2*Cs)*ENNReal.ofReal (CF*budgetW p a p.T)+ENNReal.ofReal (4*Cs)*ENNReal.ofReal E+ENNReal.ofReal (p.lam*J)) := by
    rw [ENNReal.ofReal_mul hlam.le]
    have htri : |∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤ ∑ i,∑ j ∈ Finset.Ioi i,|Z i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (Z i) (Finset.Ioi i)))
    calc
      _ ≤ ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal |Z i j|) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        refine (ENNReal.ofReal_le_ofReal htri).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))]
        exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _))
      _ ≤ ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,
        (ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*(ENNReal.ofReal (D i j)+
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)+ENNReal.ofReal (Jp i j)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (hpair i))) bot_le
      _ = ENNReal.ofReal p.lam*(∑ i : Fin n,∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) +
        ENNReal.ofReal Cθ*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j))+
          ENNReal.ofReal (2*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,F i j ρ ∂μ))+
          ENNReal.ofReal (4*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,R i j ρ ∂μ))+
          ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (Jp i j))) := by
        simp_rw [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
        simp_rw [Finset.mul_sum]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ ≤ _ := add_le_add hCsum (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hDsum (mul_le_mul_of_nonneg_left hFsum bot_le))
          (mul_le_mul_of_nonneg_left hRsum bot_le)) hJsum) bot_le)
  have hreal : p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤
      2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E+p.lam*J) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hCθ.le,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Cs),ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
    exact htotal
  have hσ := ha.valid.2.2.2.2.2.2.1
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  have hspec := ProfileFamily.spec p.N p.sigma ha.valid.2.2.2.2.2.1 hσ
  have hc : 0 ≤ corrC0 p := by
    unfold corrC0 profC0
    linarith [hspec.prim_nonneg (zero_le_one : (0:ℝ) ≤ 1)]
  have hc' : corrC0 p ≤ 2*ProfileFamily.Cg := by
    unfold corrC0 profC0
    have h1 := hspec.prim_le hCg.le hσ (zero_le_one : (0:ℝ) ≤ 1)
    have h2 : (1:ℝ)^(2-p.sigma)/(2-p.sigma) ≤ 1 := by
      rw [Real.one_rpow]; exact (div_le_one (by linarith)).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hCg.le]
  change |(corrC0 p)*p.lam*(∫ t in Icc 0 p.T,∑ i ∈ M t,∑ j ∈ (M t).filter (fun j => i < j),K i j t)| ≤ _
  rw [hZ,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hlam.le]
  calc
    _ ≤ (2*ProfileFamily.Cg)*(p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ (2*ProfileFamily.Cg)*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E+p.lam*J)) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ ≤ (ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4+1)))*Cs*(L+U+V+E) +
        (ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4+1)))*p.lam*J := by
      suffices key : 2*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E+p.lam*J)) ≤
          (2*Cθ*(2+CD+2*CF+4+1))*Cs*(L+U+V+E) + (2*Cθ*(2+CD+2*CF+4+1))*p.lam*J by
        have := mul_le_mul_of_nonneg_left key hCg.le
        nlinarith [this]
      have hWU : budgetW p a p.T ≤ U := by unfold U; linarith
      have h1 := mul_le_mul_of_nonneg_left (show L ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_left (show L+U+V ≤ L+U+V+E by linarith) hCD.le
      have h3 := mul_le_mul_of_nonneg_left (show budgetW p a p.T ≤ L+U+V+E by linarith) (show 0 ≤ 2*CF by positivity)
      have h4 := mul_le_mul_of_nonneg_left (show E ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 4)
      have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
        (show 0 ≤ 2*Cθ*Cs by positivity)
      have hCbd : 2*Cθ ≤ 2*Cθ*(2+CD+2*CF+4+1) := by nlinarith
      have hJbd := mul_le_mul_of_nonneg_right hCbd (show 0 ≤ p.lam*J by positivity)
      have hmargin : 0 ≤ 2*Cθ*Cs*(L+U+V+E) := by positivity
      nlinarith [hh,hJbd,hmargin]
    _ = _ := by unfold L U V E J; ring

end RepulsiveChaos.StressRest
