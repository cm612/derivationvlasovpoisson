module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionPair
public import RepulsiveChaos.Stress.Rest.Growing.TransitionDensityBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord StressRest

set_option maxHeartbeats 3000000 in
/-- G9: the transition budget for the velocity-Hessian scalar, including a
growing list. The endpoint direction budget is read from the empty frame test
at H = 1. -/
theorem growing_transition_budget (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ), StressScore p Cs g →
      |(corrC0 p) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j| ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) := by
  obtain ⟨Cθ,hCθ,hθsmooth,hθ,_,_⟩ := theta_facts
  obtain ⟨_,_,_,_,_,Cψ,hCψ0,hCψ⟩ := stressPsi_facts
  obtain ⟨CD,hCD,hDbd⟩ := growingTransitionDensity_budget hCψ0
  obtain ⟨CF,hCF,hFbd⟩ := fast_endpoint_excursions
  obtain ⟨CE,hCE,hEfin⟩ := excursionBudget_lt_top
  have hCg1 : (1:ℝ) ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le hCg1
  refine ⟨ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4)),by positivity,?_⟩
  intro n p a _ _ ha m hm Cs g hg
  have hT := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT,le_rfl⟩
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl,hT⟩ 0)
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
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let F := fun (i j : Fin n) ρ => fastLevel a 1 p.T ρ i j
  let R := fun (i j : Fin n) ρ => pairLevel a growingProj 1 p.T ρ growingEmptyFrames i j
  let D := fun i j : Fin n => ∫ t in Icc 0 p.T,growingTransitionDensity p a Cs Cψ i j t
  let K := fun (i j : Fin n) t => deriv stressTheta (relR a t i j) *
    inner ℝ (relN a t i j) (relV a t i j)*scalarK g a t i j
  let Z := fun i j => ∫ t in Icc 0 p.T,(growingPairSet m p.T i j).indicator (K i j) t
  have hD0 (i j : Fin n) : 0 ≤ D i j :=
    integral_nonneg (growingTransitionDensity_nonneg a ha.valid hCs hCψ0 i j)
  have hK (i j : Fin n) (hj : j ∈ Finset.Ioi i) : IntegrableOn
      ((growingPairSet m p.T i j).indicator (K i j)) (Icc 0 p.T) := by
    have hij := (Finset.mem_Ioi.mp hj).ne
    have hr := theta_pair_continuousOn a ha hij
    have hn := scaledN_cont ha (le_refl (1:ℝ)) hTmem hij
    have hn' : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by simpa [scaledN] using hn
    have hv : ContinuousOn (fun t => relV a t i j) (Icc 0 p.T) := (ha.continuous_v i).sub (ha.continuous_v j)
    have hk : ContinuousOn (K i j) (Icc 0 p.T) :=
      (hr.mul (hn'.inner hv)).mul (scalarK_continuousOn a ha g hg hij)
    exact (hk.integrableOn_compact isCompact_Icc).indicator (growingPairSet_measurable hm i j)
  have hZ : (∫ t in Icc 0 p.T,∑ i ∈ m t,∑ j ∈ (m t).filter (fun j => i < j),K i j t) =
      ∑ i,∑ j ∈ Finset.Ioi i,Z i j := by
    calc
      _ = ∫ t in Icc 0 p.T,∑ i,∑ j ∈ Finset.Ioi i,(growingPairSet m p.T i j).indicator (K i j) t :=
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
  have hpair (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      ENNReal.ofReal |Z i j| ≤ ENNReal.ofReal (2*Cθ*Cs)+ENNReal.ofReal Cθ*
        (ENNReal.ofReal (D i j)+ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+
          ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)) :=
    growing_transition_pair hg a ha hCψ hθ (Finset.mem_Ioi.mp hj).ne hm
  have htotal : ENNReal.ofReal (p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) ≤
      ENNReal.ofReal (2*Cθ*Cs*L)+ENNReal.ofReal Cθ*(ENNReal.ofReal (CD*Cs*(L+U+V))+
        ENNReal.ofReal (2*Cs)*ENNReal.ofReal (CF*budgetW p a p.T)+ENNReal.ofReal (4*Cs)*ENNReal.ofReal E) := by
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
          ENNReal.ofReal (2*Cs)*(∫⁻ ρ,F i j ρ ∂μ)+ENNReal.ofReal (4*Cs)*(∫⁻ ρ,R i j ρ ∂μ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (hpair i))) bot_le
      _ = ENNReal.ofReal p.lam*(∑ i : Fin n,∑ _j ∈ Finset.Ioi i,ENNReal.ofReal (2*Cθ*Cs)) +
        ENNReal.ofReal Cθ*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (D i j))+
          ENNReal.ofReal (2*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,F i j ρ ∂μ))+
          ENNReal.ofReal (4*Cs)*(ENNReal.ofReal p.lam*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ ρ,R i j ρ ∂μ))) := by
        simp_rw [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
        simp_rw [Finset.mul_sum]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ ≤ _ := add_le_add hCsum (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hDsum (mul_le_mul_of_nonneg_left hFsum bot_le))
          (mul_le_mul_of_nonneg_left hRsum bot_le)) bot_le)
  have hreal : p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤
      2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hCθ.le,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Cs),ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Cs)]
    exact htotal
  have hσ := ha.valid.2.2.2.2.2.2.1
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
  change |(corrC0 p)*p.lam*(∫ t in Icc 0 p.T,∑ i ∈ m t,∑ j ∈ (m t).filter (fun j => i < j),K i j t)| ≤ _
  rw [hZ,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hlam.le]
  calc
    _ ≤ (2*ProfileFamily.Cg)*(p.lam*|∑ i,∑ j ∈ Finset.Ioi i,Z i j|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ (2*ProfileFamily.Cg)*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E)) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ ≤ (2*ProfileFamily.Cg)*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E)) := le_rfl
    _ ≤ ProfileFamily.Cg*(2*Cθ*(2+CD+2*CF+4))*Cs*(L+U+V+E) := by
      have key : 2*(2*Cθ*Cs*L+Cθ*(CD*Cs*(L+U+V)+2*Cs*(CF*budgetW p a p.T)+4*Cs*E)) ≤ 2*Cθ*(2+CD+2*CF+4)*Cs*(L+U+V+E) := by
        have hWU : budgetW p a p.T ≤ U := by unfold U; linarith
        have hS : 0 ≤ L+U+V+E := by positivity
        have h1 := mul_le_mul_of_nonneg_left (show L ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_left (show L+U+V ≤ L+U+V+E by linarith) hCD.le
        have h3 := mul_le_mul_of_nonneg_left (show budgetW p a p.T ≤ L+U+V+E by linarith) (show 0 ≤ 2*CF by positivity)
        have h4 := mul_le_mul_of_nonneg_left (show E ≤ L+U+V+E by linarith) (by norm_num : (0:ℝ) ≤ 4)
        have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
          (show 0 ≤ 2*Cθ*Cs by positivity)
        convert hh using 1 <;> ring
      have := mul_le_mul_of_nonneg_left key hCg.le
      nlinarith [this]
    _ = _ := by unfold L U V E; ring

end RepulsiveChaos
