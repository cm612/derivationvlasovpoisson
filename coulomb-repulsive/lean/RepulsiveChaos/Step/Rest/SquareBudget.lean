module
public import RepulsiveChaos.Step.Rest.InternalBudget
public import RepulsiveChaos.Step.Rest.ScaledError
public import RepulsiveChaos.Step.Rest.RowL2
public import RepulsiveChaos.Step.Rest.RowColumn

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Square part of CP8. Internal physical rows cost incident b_e; the
degree bound and prices yield their square budget. -/
theorem scaled_error_square_budget (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom →
      (∫ t in Icc s.a s.b,∑ i,‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3 →
      ∀ back : Bool, (∑ i ∈ S,(maxStepError s back i)^2) ≤ C*logScale N^K*spacingD N := by
  obtain ⟨Cg,hCg,N₁,hgr⟩ := scaled_error_gronwall δ σ T pad Cdata cdata hδ hδ' hσ hσ'
  obtain ⟨Ci,hCi,N₂,hint⟩ := internal_physical_rows_bound δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₀,hC₀,N₃,hprice⟩ := edge_price_consequences δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  let C := 2*Cg^2*(Cgeom+Ci^2*2*Cgeom^2*C₀)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,Kgeom+2,max (max N₁ (max N₂ N₃)) 2,?_⟩
  intro N hN s hs hδs hσs S hS hExt back
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let L := logScale N
  let I := Icc s.a s.b
  let E := internalEdges s S
  let b := edgeImpulse s back
  let u := edgeSpeed s back
  let H (i : Fin N) := E.filter (fun e => e.1=i ∨ e.2=i)
  let a (i : Fin N) := ∫ t in I,‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖
  let v (i : Fin N) := ∫ t in I,‖smallInternalRow χ δ σ s (physical s) t i‖
  let d := maxStepError s back
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hD3 : (N:ℝ)*D^3=1 := by
    unfold D spacingD
    rw [← Real.rpow_mul_natCast hp.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hp.ne']
  have hb (e : EdgeLabel N) : 0 ≤ b e := edgeImpulse_nn s back e
  have hr (e : EdgeLabel N) : 0 ≤ edgeRadius s back e := edgeRadius_nn s back e
  have hu (e : EdgeLabel N) (he : e ∈ E) : 0 < u e :=
    (step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne).2.2.1
  have hu' (e : EdgeLabel N) (he : e ∈ E) : u e ≤ C₀*L :=
    (hprice N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
      s hs hδs S hS.2.2.1 back (hS.2.2.2.1 back) e he).2.1
  have hP := hS.2.2.2.1 back
  have hP₀ : (∑ e ∈ E,(b e)^2/u e) ≤ Cgeom*L^Kgeom*D := by
    have hh : 0 ≤ ∑ e ∈ E,∑ f ∈ E.filter (fun f => f≠e ∧ edgesInSameComponent s e f),D*b e*b f/edgeRadius s back e :=
      Finset.sum_nonneg fun e he => Finset.sum_nonneg fun f hf => div_nonneg (mul_nonneg (mul_nonneg hD.le (hb e)) (hb f)) (hr e)
    exact (le_add_of_nonneg_right hh).trans hP.1
  have hbsq : (∑ e ∈ E,(b e)^2) ≤ C₀*L*(Cgeom*L^Kgeom*D) := by
    calc
      _ ≤ ∑ e ∈ E,(C₀*L)*((b e)^2/u e) := Finset.sum_le_sum fun e he => by
        calc _ = u e*((b e)^2/u e) := by field_simp [(hu e he).ne']
             _ ≤ _ := mul_le_mul_of_nonneg_right (hu' e he) (div_nonneg (sq_nonneg _) (hu e he).le)
      _ = (C₀*L)*(∑ e ∈ E,(b e)^2/u e) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP₀ (by positivity)
  have hc (i : Fin N) (hi : i ∈ S) : ((H i).card:ℝ) ≤ Cgeom*L := by
    have hh : ((H i).card:ℝ) ≤ (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ) := by
      exact_mod_cast (incident_card_le_component s S i).trans (Nat.le_add_right _ _)
    exact hh.trans (hS.2.2.1.2.2.1 i hi)
  have hincident := incident_square_by_degree s S b (Cgeom*L) (by positivity) hc
  have hInc : (∑ i ∈ S,(∑ e ∈ H i,b e)^2) ≤ 2*Cgeom^2*C₀*L^(Kgeom+2)*D := by
    change (∑ i ∈ S,(∑ e ∈ H i,b e)^2) ≤ _
    refine hincident.trans ?_
    exact (mul_le_mul_of_nonneg_left hbsq (by positivity : 0 ≤ 2*(Cgeom*L))).trans_eq (by rw [pow_add]; ring)
  have hX : ContinuousOn (physical s) I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hEc (i : Fin N) := step_exterior_row_continuousOn T pad Cdata cdata s hs χ hχ (physical s) hX i
  have hIc (i : Fin N) := smallInternalRow_continuousOn T pad Cdata cdata s hs χ hχ (physical s) hX i
  have hAI (i : Fin N) : IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖) I := by
    have hh := hEc i
    rw [hδs,hσs] at hh
    exact hh.norm.integrableOn_compact isCompact_Icc
  have hA2I (i : Fin N) : IntegrableOn (fun t => ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖^2) I := by
    have hh := hEc i
    rw [hδs,hσs] at hh
    exact (hh.norm.pow 2).integrableOn_compact isCompact_Icc
  have hVI (i : Fin N) : IntegrableOn (fun t => ‖smallInternalRow χ δ σ s (physical s) t i‖) I := by
    have hh := hIc i
    rw [hδs,hσs] at hh
    exact hh.norm.integrableOn_compact isCompact_Icc
  have hAsq : (∑ i ∈ S,(a i)^2) ≤ Cgeom*L^Kgeom*D := by
    have hh := exterior_rows_L2 δ σ χ s (physical s) Cgeom Kgeom hgeom.le (step_length_le_spacing T pad Cdata cdata s hs) hAI hA2I hExt
    change (∑ i,(a i)^2) ≤ Cgeom*L^Kgeom*N*D^4 at hh
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (a i))).trans (hh.trans_eq ?_)
    calc _ = (Cgeom*L^Kgeom*D)*((N:ℝ)*D^3) := by ring
         _ = _ := by rw [hD3,mul_one]
  have hv (i : Fin N) (hi : i ∈ S) : v i ≤ Ci*(∑ e ∈ H i,b e) :=
    hint N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))) s hs hδs hσs S hS back i hi
  have ha0 (i : Fin N) : 0 ≤ a i := integral_nonneg fun _ => norm_nonneg _
  have hv0 (i : Fin N) : 0 ≤ v i := integral_nonneg fun _ => norm_nonneg _
  have hd0 (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hVsq : (∑ i ∈ S,(v i)^2) ≤ Ci^2*(2*Cgeom^2*C₀*L^(Kgeom+2)*D) := by
    calc
      _ ≤ ∑ i ∈ S,(Ci*(∑ e ∈ H i,b e))^2 := Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hv0 i) (hv i hi) _
      _ = Ci^2*(∑ i ∈ S,(∑ e ∈ H i,b e)^2) := by simp_rw [mul_pow]; rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hInc (sq_nonneg _)
  have hd' (i : Fin N) (hi : i ∈ S) : d i ≤ Cg*(a i+v i) := by
    obtain ⟨hgrI,hgr'⟩ := hgr N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs back i
    refine hgr'.trans (mul_le_mul_of_nonneg_left ?_ hCg.le)
    have hpoint (t : ℝ) (ht : t ∈ I) :
      ‖∑ j,forceRow δ σ s.f t (physical s t) i j‖ ≤
      ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (physical s t) Finset.univ i‖+
      ‖smallInternalRow χ δ σ s (physical s) t i‖ := by
      rw [exterior_split δ σ χ hχ]
      exact norm_add_le _ _
    exact (setIntegral_mono_on hgrI ((hAI i).add (hVI i)) measurableSet_Icc hpoint).trans_eq
      (integral_add (hAI i) (hVI i))
  have hsum : (∑ i ∈ S,(d i)^2) ≤ 2*Cg^2*((∑ i ∈ S,(a i)^2)+(∑ i ∈ S,(v i)^2)) := by
    calc
      _ ≤ ∑ i ∈ S,(Cg*(a i+v i))^2 := Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (hd0 i) (hd' i hi) _
      _ ≤ ∑ i ∈ S,(2*Cg^2)*((a i)^2+(v i)^2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [mul_nonneg (sq_nonneg Cg) (sq_nonneg (a i-v i))]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hpow : L^Kgeom ≤ L^(Kgeom+2) := pow_le_pow_right₀ hL (by omega)
  have hAsq' : (∑ i ∈ S,(a i)^2) ≤ Cgeom*L^(Kgeom+2)*D :=
    hAsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hgeom.le) hD.le)
  exact hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add hAsq' hVsq) (by positivity)).trans_eq (by unfold C; ring))

end RepulsiveChaos.StepRest
