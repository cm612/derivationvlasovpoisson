module

public import ChaosF.Section7.Proofs.SignedInputs
public import ChaosF.Section7.Proofs.SignedWeights
public import ChaosF.Section7.Proofs.SignedScales
public import ChaosF.Section7.Proofs.SignedBudget
public import ChaosF.Section6.Proofs.MatchingInputs
public import ChaosF.Section6.Proofs.FrozenOffsets
public import ChaosF.Section6.Proofs.StagedSum

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

set_option maxHeartbeats 2000000 in
/-- The signed estimate on one matching. The small loss is kept as a
numerical factor so the final joining of matchings may absorb its logarithms. -/
theorem signed_matching_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) (a : ℝ) (ha : 0 < a)
    (hOffset : MatchingOffsetInput P hP Bs T pad Cf cf)
    (hMean : SignedMeanInput P Bs T pad Cf cf χ hP hχ A hA C m Cl ml)
    (hRestore : SignedRestoreInput P Bs T pad Cf cf χ hP hχ A hA C m Cl ml)
    (hMeas : ∀ (F : Pred) (N : ℕ) (L : Restart N), F.Setup L.I.a P Bs T pad Cf cf N →
      SignedOuter P F L (Cl*logScale N^ml) → ∀ (Z : Config N) (n : ℕ)
      (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n)) (e : Fin n),
      Measurable (fun ω => Xinc F L χ Z M ξ Q ω e)) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → SignedOuter P F L (Cl*logScale N^ml) →
      ∀ (Z : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Z A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C*logScale N^m) Z S M →
      ∀ ξ : Fin N → Pos,
        Measure.pi (F.pairLaw L.I.a Z M)
          {ω | (likelihoodScale N*L.I.h)*(53*(N:ℝ)^(-0.000024:ℝ)) <
            |∑ e, Xinc F L χ Z M ξ {e} ω e|} ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  classical
  obtain ⟨Co,hCo,No,ho⟩ := hOffset
  obtain ⟨Km,hKm,jm,Nm,hm⟩ := hMean
  obtain ⟨Kw,hKw,jw,Nw,hw⟩ := hRestore
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨Nsc,hsc⟩ := signed_concrete_rates (Km*C₀) (Km*C₀) Km (Kw*C₀)
    (jm+m) (jm+m) jm (jw+m) (by positivity) (by positivity) hKm.le (by positivity)
  obtain ⟨Ndy,hdy⟩ := signed_stage_tuning a ha
  let N₀ := max (max No Nm) (max Nw (max Nsc Ndy))
  refine ⟨N₀,?_⟩
  intro F N L hN hF hL Z S hC n M hM ξ
  dsimp [N₀] at hN
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := hF.two; omega)
  have hx0 : (0:ℝ) < N := by linarith
  have hLog : 0 < logScale N := Real.log_pos (by linarith)
  have hH : 0 < L.I.h := by rw [hL.2.1.1]; simp only [sch1,powScale]; positivity
  let B := likelihoodScale N*L.I.h
  have hB : 0 < B := by unfold B likelihoodScale; positivity
  let μ := F.pairLaw L.I.a Z M
  have : ∀ e, IsProbabilityMeasure (μ e) := by
    intro e
    have hi := (ho F N L.I.a (by omega) hF).2.1
    have hi₁ := hi (Z (M e).1)
    have hi₂ := hi (Z (M e).2)
    dsimp [μ,Pred.pairLaw]
    infer_instance
  let X (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) :=
    if e ∈ Q then Xinc F L χ Z M ξ Q ω e else 0
  have hX (Q : Finset (Fin n)) (e : Fin n) : Measurable (fun ω => X Q ω e) := by
    by_cases he : e ∈ Q
    · simpa [X,he] using hMeas F N L hF hL Z n M ξ Q e
    · simp [X,he]
  have hind (Q : Finset (Fin n)) (e : Fin n) (he : e ∈ Q)
      (ω ω' : Fin n → Pos × Pos) (h : ∀ d, d = e ∨ d ∉ Q → ω d = ω' d) : X Q ω e = X Q ω' e := by
    simp only [X,he,ite_true,Xinc,freeze_glue_congr M ξ Q e ω ω' h]
  let J := charge N/scRf N^2
  let D := dpair F L χ Z M
  let K := Km*logScale N^jm
  let Kprice := Kw*logScale N^jw
  let Δ := gz 4 N*(scRho N/scRf N)^2
  let κ := charge N/(F.E.ε N)^2
  let mm (e : Fin n) := K*(J*D e*(Δ+D e/scRf N))
  let ss (e : Fin n) := K*(κ*J*(D e)^2)
  let v := K*sStar2 F.E N
  let w' (e d : Fin n) := Kprice*(J*(gz 2 N*cpair F L χ Z M e d +
    scRf N/F.E.ε N*((D e-cpair F L χ Z M e d)*bpair F L.I.a Z M e d)))
  let w (e d : Fin n) := if e=d then 0 else w' e d
  let W := (Kw*C₀*logScale N^(jw+m))*signedPriceSize L F.E.β
  have hv : 0 < v := by simp only [v,K,sStar2,Env.ε,charge,coreRadius]; positivity
  have hJ : 0 ≤ J := by simp only [J,charge,scRf,powScale]; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hKprice : 0 ≤ Kprice := by unfold Kprice; positivity
  have hΔ : 0 ≤ Δ := by simp only [Δ,gz,scRho,scRf,powScale]; positivity
  have hκ : 0 ≤ κ := by simp only [κ,charge]; positivity
  have hD (e : Fin n) : 0 ≤ D e := signed_dpair_nonneg F L χ Z M e
  have hR : 0 < scRf N := by simp only [scRf,powScale]; positivity
  have heps : 0 < F.E.ε N := by simp only [Env.ε,coreRadius]; positivity
  have hgz : 0 ≤ gz 2 N := by simp only [gz]; positivity
  have hw0 (e d : Fin n) : 0 ≤ w e d := by
    by_cases hed : e=d
    · simp [w,hed]
    · have hh := signed_cpair_bounds F L χ Z M hM.matching hed
      change 0 ≤ if e=d then 0 else w' e d
      rw [if_neg hed]
      exact mul_nonneg hKprice (mul_nonneg hJ
        (add_nonneg (mul_nonneg hgz hh.1) (mul_nonneg (by positivity)
          (mul_nonneg (sub_nonneg.mpr hh.2) (signed_bpair_nonneg _ _ _ _ _ _)))))
  have hwSum (Q : Finset (Fin n)) (e : Fin n) :
      ∑ d ∈ Q.erase e, w e d = ∑ d ∈ Q.erase e, w' e d := by
    apply Finset.sum_congr rfl
    intro d hd
    simp [w,(Finset.mem_erase.mp hd).1.symm]
  have hmean (Q : Finset (Fin n)) (e : Fin n) (he : e ∈ Q) (ω : Fin n → Pos × Pos) :
      |∫ x, X Q (Function.update ω e x) e ∂(μ e)| ≤ mm e := by
    simpa [X,he,μ,mm,J,D,K,Δ] using
      (hm F N L (by omega) hF hL Z S hC n M hM ξ Q e he ω).2.1
  have hsq (e : Fin n) (ω : Fin n → Pos × Pos) :
      ∫ x, X Finset.univ (Function.update ω e x) e ^ 2 ∂(μ e) ≤ ss e := by
    simpa [X,μ,ss,κ,J,D,K] using
      (hm F N L (by omega) hF hL Z S hC n M hM ξ Finset.univ e (Finset.mem_univ _) ω).2.2.1
  have hcap (Q : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : |X Q ω e| ≤ v := by
    by_cases he : e ∈ Q
    · simpa [X,he,v,K] using
        (hm F N L (by omega) hF hL Z S hC n M hM ξ Q e he ω).2.2.2 ω
    · simpa [X,he] using hv.le
  have hrest := hw F N L (by omega) hF hL Z S hC n M hM ξ
  have hstep (Q Q' : Finset (Fin n)) (hQQ' : Q ⊆ Q') (e : Fin n) (he : e ∈ Q)
      (ω : Fin n → Pos × Pos) :
      ∫ x, |X Q (Function.update ω e x) e-X Q' (Function.update ω e x) e| ∂(μ e) ≤
        ∑ d ∈ Q'.erase e, w e d := by
    rw [hwSum]
    simpa [X,he,hQQ' he,μ,w',Kprice,J,D] using hrest.1 Q Q' hQQ' e he ω
  have hprod (k : Fin n → ℕ) (Q : Finset (Fin n)) :
      ∫ ω, ∏ e ∈ Q, |X {e} ω e-X (Finset.univ.filter fun d => k d = k e) ω e| ∂(Measure.pi μ) ≤
        ∏ e ∈ Q, ∑ d ∈ (Finset.univ.filter fun d => k d = k e).erase e, w e d := by
    simp only [hwSum]
    simpa [X,μ,w',Kprice,J,D] using hrest.2 k Q
  have hΛ : C*logScale N^m ≤ C₀*logScale N^m :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hsqL : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hfirst0 : 0 ≤ signedFirst L := by simp only [signedFirst,scTau,powScale]; positivity
  have hsecond0 : 0 ≤ signedSecond L := by simp only [signedSecond,gg,charge,scTau,scRf,powScale]; positivity
  have hfirst : J*(∑ e, D e) ≤ (C₀*logScale N^m)*signedFirst L :=
    hM.first.trans (mul_le_mul_of_nonneg_right hΛ hfirst0)
  have hsecond : J*(∑ e, (D e)^2) ≤ (C₀*logScale N^m)*signedSecond L :=
    hM.second.trans (mul_le_mul_of_nonneg_right hΛ hsecond0)
  have hsum₁ : (∑ e, mm e) ≤ (Km*C₀*logScale N^(jm+m))*signedMeanSize L := calc
    _ = K*(Δ*(J*∑ e, D e)+(J*∑ e, (D e)^2)/scRf N) := by
      simp only [mm, Finset.mul_sum,Finset.sum_div, Finset.sum_add_distrib, mul_add,
        Finset.sum_mul,div_eq_mul_inv,pow_two]
      apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> (intro e _; ring)
    _ ≤ K*(Δ*((C₀*logScale N^m)*signedFirst L)+((C₀*logScale N^m)*signedSecond L)/scRf N) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hfirst hΔ)
        (div_le_div_of_nonneg_right hsecond hR.le)) hK
    _ = _ := by
      simp only [K,Δ,pow_add,signedMeanSize,div_eq_mul_inv]
      ring
  have hsum₂ : (∑ e, ss e) ≤ (Km*C₀*logScale N^(jm+m))*signedVarianceSize L F.E.β := calc
    _ = K*(κ*(J*∑ e, (D e)^2)) := by simp only [ss, Finset.mul_sum, mul_assoc]
    _ ≤ K*(κ*((C₀*logScale N^m)*signedSecond L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsecond hκ) hK
    _ = _ := by simp only [K,κ,pow_add,signedVarianceSize,Env.ε]; ring
  let g (e d : Fin n) := cpair F L χ Z M e d
  let b (e d : Fin n) := (D e - g e d)*bpair F L.I.a Z M e d
  have hprice₁ : J*(∑ e, ∑ d ∈ Finset.univ.erase e, g e d) ≤
      (C₀*logScale N^m)*(signedFirst L*ff N) :=
    hM.price₁.trans (mul_le_mul_of_nonneg_right hΛ (by simp only [ff,scTau,scRf,powScale]; positivity))
  have hprice₂ : J*(∑ e, ∑ d ∈ Finset.univ.erase e, b e d) ≤
      (C₀*logScale N^m)*(scTau N^2*signedFirst L*ff N) := by
    refine hM.price₂.trans ((mul_le_mul_of_nonneg_right hΛ ?_).trans_eq ?_)
    · simp only [ff,signedFirst,scTau,scRf,powScale]; positivity
    · unfold signedFirst
      ring
  have hW : ∑ e, ∑ d ∈ Finset.univ.erase e, w e d ≤ W := calc
    _ = Kprice*(gz 2 N*(J*∑ e, ∑ d ∈ Finset.univ.erase e, g e d)+
        (scRf N/F.E.ε N)*(J*∑ e, ∑ d ∈ Finset.univ.erase e, b e d)) := by
      simp only [hwSum,w',Finset.mul_sum,Finset.sum_add_distrib,mul_add,g,b]
      apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;>
        (intro e _; apply Finset.sum_congr rfl; intro d _; ring)
    _ ≤ Kprice*(gz 2 N*((C₀*logScale N^m)*(signedFirst L*ff N))+
        (scRf N/F.E.ε N)*((C₀*logScale N^m)*(scTau N^2*signedFirst L*ff N))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hprice₁ hgz)
        (mul_le_mul_of_nonneg_left hprice₂ (by positivity))) hKprice
    _ = W := by
      simp only [Kprice,W,signedPriceSize,Env.ε,pow_add]
      ring
  have hm0 : 0 ≤ ∑ e, mm e := Finset.sum_nonneg fun e _ => by
    have := hD e
    unfold mm
    positivity
  have hsq0 : 0 ≤ ∑ e, ss e := Finset.sum_nonneg fun e _ => by unfold ss; positivity
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun d _ => hw0 e d).trans hW
  obtain ⟨hm₀,hv₀,hb₀,hw₀⟩ := hsc N (by omega) L F.E.β hL.2.1 hF.env.beta
  obtain ⟨j,ht,ht',hj,hlo,hhi,hprob,_⟩ := hdy N (by omega)
  let t := (a+1)*(N:ℝ)^(0.100315:ℝ)
  have hbud := signed_stage_scaled N hx j B (∑ e, mm e) (∑ e, ss e) v W t hB hm0 hsq0 hv hW0
    (zero_le_one.trans ht) ((div_le_div_of_nonneg_right hsum₁ hB.le).trans hm₀)
    ((div_le_div_of_nonneg_right hsum₂ (by positivity)).trans hv₀) hb₀ hw₀ ht' hj hlo hhi
  have htail := staged_sum_proof μ X hX hind v hv hcap mm hmean ss hsq w hw0 hstep hprod W hW j t ht
  refine (measure_mono ?_).trans (htail.trans ?_)
  · intro ω hh
    have h' : B*(53*(N:ℝ)^(-0.000024:ℝ)) < |∑ e, Xinc F L χ Z M ξ {e} ω e| := hh
    simpa [X] using hbud.trans_lt h'
  · apply ENNReal.ofReal_le_ofReal
    rw [show likelihoodScale N = (N:ℝ)^(0.100315:ℝ) by norm_num [likelihoodScale,eta]]
    exact hprob

end ChaosF.S7
