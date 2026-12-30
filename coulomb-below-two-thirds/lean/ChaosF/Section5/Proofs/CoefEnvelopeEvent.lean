module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefAbsMoment
public import ChaosF.Section5.Proofs.CoefAbsBound
public import ChaosF.Section5.Proofs.CoefBudgetEvents
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section5.Proofs.FutureEndpointTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

noncomputable def coefEnvelope (E : Env) (N : ℕ) (Cf CM t : ℝ) (x y : Phase) : ℝ :=
  max 1 CM * coefAbsImpulse E N Cf (scH N) t x y

set_option maxHeartbeats 650000 in
/-- Endpoint events for the actual receiver-bound envelope. All
constants precede E, the step and the receiving operator. -/
theorem coef_envelope_events (T pad Cf cf a CM : ℝ) (hp : 0 < pad) (hCf : 0 < Cf) (ha : 0 < a) :
    ∃ C Cr Cs : ℝ,0 < C ∧ 0 < Cr ∧ 0 < Cs ∧ ∃ k N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N ≥ N₀,2 ≤ N → ∀ t∈Icc 0 T,
      let U := coefEnvelope E N Cf CM t
      let h := scH N
      let p := likelihoodScale N
      let L := logScale N
      h < pad ∧
      (∀ x y,0 ≤ U x y ∧ U x y=U y x) ∧
      max 1 CM*(1+2*Cf)*(charge N/h) ≤ tStar N ∧
      ∃ n : ℕ,(n:ℝ) ≤ (a+4)*p ∧
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧
        ∀ w∈G,∃ D₀ : Finset (Fin N),(D₀.card:ℝ) ≤ Cr*L^k*p ∧
          (∀ i,((univ.filter fun j=>j∉D₀ ∧ (i≠j ∧ tStar N < U (w i) (w j))).card:ℝ) ≤ Cr*L^k) ∧
          ((univ.filter fun i=>L^2 < ‖(w i).2‖).card:ℝ) ≤ Cs*p ∧
          FutureTupleBudget coefPairSupport (fun b=>coefPairValue (fun x y=>U x y^2) b w) (C*L^3*h) n 2 ∧
          FutureTupleBudget coefPairSupport (fun b=>coefPairValue (fun x y=>if h/p < U x y^2 then 1 else 0) b w) (C*L^3*p) n 2 := by
  obtain ⟨C₀,hC₀,Nm,hM⟩ := coef_abs_moment T pad Cf cf hp hCf
  let c := max 1 CM
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let C := c^2*C₀
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨Na,hNa⟩ := coef_large_absorb C (c*(1+2*Cf)) hC.le (by positivity)
  obtain ⟨Cr,hCr,k,Nr,hR⟩ := coef_row_event a ha
  obtain ⟨Cs,hCs,Ns,hS⟩ := speed_tail_proof T pad Cf cf (a+2) (by linarith)
  refine ⟨C,Cr,Cs,hC,hCr,hCs,k,max Nm (max Na (max Nr Ns)),?_⟩
  intro E hE hET N hN h2 t ht U h p L
  obtain ⟨hh,_,_,hq,hp',_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  have hL : 1 ≤ L := mid_logScale_one_le N h2
  have hL0 : 0 ≤ L := by linarith
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hnq2 : (N:ℝ)^2*charge N^2=1 := by rw [←mul_pow,hnq,one_pow]
  have hP : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  obtain ⟨hpad,hm,hsym,hmom⟩ := hM E hE hET N (by omega) h2 t ht
  obtain ⟨hab,hfar⟩ := hNa N (by omega) h2
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn0 _
  have htW : t∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcW : t-h∈paddedWindow E.T pad := ⟨by linarith [ht.1],by linarith [ht.2,hh]⟩
  let μ := RepulsiveChaos.markLaw E.f t
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let R := c*(charge N*(2/(E.ε N)^2*h)+2*Cf*charge N*h)
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hUb (x y : Phase) : 0 ≤ U x y ∧ U x y ≤ R := by
    obtain ⟨h1,h2⟩ := coef_abs_bound hE hε hh htW hcW x y
    exact ⟨mul_nonneg hc.le h1,mul_le_mul_of_nonneg_left h2 hc.le⟩
  have hUm : Measurable (Function.uncurry U) := measurable_const.mul hm
  have hUs (x y : Phase) : U x y=U y x := by unfold U coefEnvelope; rw [(hsym x y).2]
  let V := fun x y=>U x y^2
  let m := C*L^3*charge N^2*h
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hVm : Measurable (Function.uncurry V) := hUm.pow_const 2
  have hVb (x y : Phase) : 0 ≤ V x y ∧ V x y ≤ R^2 := ⟨sq_nonneg _,pow_le_pow_left₀ (hUb x y).1 (hUb x y).2 2⟩
  have hVmean (x : Phase) : ∫ y,V x y ∂μ ≤ m := by
    calc
      _ = c^2*(∫ y,(coefAbsImpulse E N Cf h t x y)^2 ∂μ) := by
        unfold V U coefEnvelope
        simp_rw [mul_pow,integral_const_mul]
        rfl
      _ ≤ c^2*(C₀*L^3*charge N^2*h) := mul_le_mul_of_nonneg_left (hmom x) (sq_nonneg _)
      _ = _ := by unfold m C; ring
  let F := fun x y=>if tStar N < U x y then (1:ℝ) else 0
  have hFe : F=(fun x y=>if (tStar N)^2 < V x y then (1:ℝ) else 0) := by
    funext x y
    have he : tStar N < U x y ↔ (tStar N)^2 < V x y := (pow_lt_pow_iff_left₀ hts.le (hUb x y).1 (by norm_num : (2:ℕ)≠0)).symm
    simp [F,he]
  obtain ⟨hFm,hFmean⟩ := coef_threshold_mean μ V (R^2) m ((tStar N)^2) (sq_nonneg _) (sq_pos_of_pos hts) hVm hVb hVmean
  have hFm' : Measurable (Function.uncurry F) := hFe ▸ hFm
  have hFb (x y : Phase) : 0 ≤ F x y ∧ F x y ≤ 1 := by unfold F; split <;> norm_num
  have hFmean' (x : Phase) : (N:ℝ)*(∫ y,F x y ∂μ) ≤ 1 := by
    rw [hFe]
    refine (mul_le_mul_of_nonneg_left (hFmean x) hn0.le).trans ?_
    have he : (N:ℝ)*(m/(tStar N)^2)=C*L^3*(charge N*h/(tStar N)^2) := by
      unfold m
      rw [show (N:ℝ)*(C*L^3*charge N^2*h/(tStar N)^2)=C*L^3*((N:ℝ)*charge N*charge N*h/(tStar N)^2) by ring,hnq,one_mul]
    rwa [he]
  obtain ⟨Gr,hGr,hGr'⟩ := hR N (by omega) h2 μ F hFm' hFb hFmean'
  obtain ⟨Gs,hGs,hGs'⟩ := hS E.f (hET ▸ hE.data) N (by omega) h2 t ht
  obtain ⟨n,hn,Gb,hGb,hGb'⟩ := coef_budget_events a ha h2 μ V (R^2) m (h/p) (sq_nonneg _) hm0 (div_pos hh hp') hVm hVb hVmean
  have hGrP : SampleGood (a+2) 1 (productLaw E.f t N) Gr := hGr
  have hGbP : SampleGood (a+1) 1 (productLaw E.f t N) Gb := hGb
  have hG₁ := future_good_inter h2 hGrP hGs
  have hG : SampleGood a 1 (productLaw E.f t N) ((Gr∩Gs)∩Gb) := by
    refine ⟨hG₁.1.inter hGbP.1,?_⟩
    rw [Set.compl_inter,one_mul]
    have he := add_le_add hG₁.2 hGbP.2
    simp only [one_mul] at he
    exact (measure_union_le _ _).trans (he.trans (confidence_two le_rfl hP))
  refine ⟨hpad,fun x y=>⟨(hUb x y).1,hUs x y⟩,hfar,n,hn,_,hG,?_⟩
  intro w hw
  obtain ⟨D₀,hD₀,hr⟩ := hGr' w hw.1.1
  have hrows := coef_card_row D₀ U w (tStar N) (Cr*L^k) hr
  have hspeed := hGs' w hw.1.2
  have hspeed' : ((univ.filter fun i=>L^2 < ‖(w i).2‖).card:ℝ) ≤ Cs*p := by
    refine (show ((univ.filter fun i=>L^2 < ‖(w i).2‖).card:ℝ) ≤ ∑ i∈univ.filter (fun i=>L^2 < ‖(w i).2‖),(1+‖(w i).2‖) from by
      calc
        _ = ∑ _i∈univ.filter (fun i=>L^2 < ‖(w i).2‖),(1:ℝ) := by simp
        _ ≤ _ := sum_le_sum fun i _=>le_add_of_nonneg_right (norm_nonneg _)).trans hspeed
  obtain ⟨hV,hF⟩ := hGb' w hw.2
  have hVeq : (N:ℝ)^2*m=C*L^3*h := by unfold m; calc
    _ = (N:ℝ)^2*charge N^2*(C*L^3*h) := by ring
    _ = _ := by rw [hnq2,one_mul]
  have hFeq : (N:ℝ)^2*(m/(h/p))=C*L^3*p := by
    rw [←mul_div_assoc,hVeq]
    field_simp [show h≠0 from hh.ne',show p≠0 from hp'.ne']
  rw [hVeq] at hV
  rw [hFeq] at hF
  exact ⟨D₀,hD₀,hrows,hspeed',hV,hF⟩

end ChaosF.Proofs
