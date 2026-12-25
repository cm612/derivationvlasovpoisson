module
public import ChaosF.Section6.Proofs.CurrentSignedPairAbsolute
public import ChaosF.Section6.Proofs.CurrentSignedPairMean
public import ChaosF.Section6.Proofs.CurrentOffsetData
public import ChaosF.Section6.Proofs.RestoreLogScale
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal NNReal

set_option maxHeartbeats 750000 in
/-- Simultaneous first absolute and signed moments on the actual
two-offset law; clipping permits the subsequent bounded-variable
concentration argument without changing either integral. -/
theorem current_pair_moments (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hCf : 0≤Cf) (J : ℝ) (hJ : 2≤J)
    (hJb : Integrable P.ψ)
    (hJjet : ∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j P.ψ x‖≤J)
    (Lω : ℝ≥0) (hω : LipschitzWith Lω P.ω) (H D₀ : ℝ) (hH : 0≤H) (hD : 0<D₀) :
    ∃ A B : ℝ,0<A ∧ 0<B ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
      (Zh : Config N) (i j : Fin N) (hij : i≠j) (Λ : ℝ)
      (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
      (hpad : scTau N≤pad/2) (hτ : Cf*scTau N^2≤1/8)
      (hexp : Real.exp (max 1 Cf*scTau N)≤2)
      (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N)
      (hR : 0<scRf N) (hb : 0<scBf N) (hb1 : scBf N≤1)
      (hspace : 8*scRf N≤scBf N) (hvel : 2*Cf*scTau N≤scBf N/2)
      (hDsmall : D₀*scRf N≤1/2) (hHsmall : 9*H*scRf N≤1/16)
      (hcur : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N ∧
        ‖Tcur F L χ Zh j i t‖≤scRf N)
      (Δ : ℝ) (hΔ : 0≤Δ) (hΔR : Δ≤scRf N/8)
      (hδ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤Δ)
      (hjets : ∀ t∈Icc L.I.a L.I.b,let X := frozenLeftPath F (N:=N) L.I.a (Zh i) t;
        ContDiff ℝ 2 X ∧ (∀ x,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) ∧
        ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16)
      (hi : ∀ᵐ x ∂F.offLaw N L.I.a (Zh i),‖x‖≤1)
      (hj : ∀ᵐ y ∂F.offLaw N L.I.a (Zh j),‖y‖≤1)
      [IsProbabilityMeasure (F.offLaw N L.I.a (Zh i))]
      [IsProbabilityMeasure (F.offLaw N L.I.a (Zh j))]
      (hpm : Measurable (F.offDens N L.I.a (Zh i)))
      (hpb : ∀ x,0≤F.offDens N L.I.a (Zh i) x ∧ F.offDens N L.I.a (Zh i) x≤2*J)
      (hps : ∀ x,1<‖x‖→F.offDens N L.I.a (Zh i) x=0)
      (hpd : ∀ x,|F.offDens N L.I.a (Zh i) x-P.ψ x|≤D₀*scRf N*P.ψ x),
      let μ := (F.offLaw N L.I.a (Zh i)).prod (F.offLaw N L.I.a (Zh j))
      (∫ xy,|currentClippedPairValue F L χ Zh i j xy| ∂μ)≤
        A*logScale N*(charge N/scRf N^2)*Δ ∧
      |∫ xy,currentClippedPairValue F L χ Zh i j xy ∂μ|≤
        B*((scRho N/scRf N)^8+scRf N/scBf N)*F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) i j := by
  obtain ⟨K,K₀,K₁,hK,hK₀,hK₁,hab⟩ := current_signed_pair_absolute Bs
  obtain ⟨K₂,hK₂,hm⟩ := current_signed_pair_mean J hJ
  let A := (168*Cf*K*(2*J)+1)*(K₀+K₁*((Real.log 2)⁻¹+2))
  let C := 2*Cf+4*(3*Cf*D₀+8*Cf+8*(Lω:ℝ)*Cf)
  let B := (8*Real.pi*(2+max 0 (Bs 0))*K₂*C+1)*(1+9*H)
  have hlog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hJ₀ : 0<J := by linarith
  refine ⟨A,B,by unfold A; positivity,by unfold B C; positivity,?_⟩
  intro F N L χ hχ Zh i j hij Λ hF hL hpad hτ hexp he heρ hρR hR hb hb1 hspace hvel
    hDsmall hHsmall hcur Δ hΔ hΔR hδ hjets hi hj hμ hν hpm hpb hps hpd μ
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hωF : LipschitzWith Lω F.P.ω := by rw [hF.prof]; exact hω
  have hclip := current_clip_pair_ae L χ Zh i j hi hj
  have hlog := restore_log_scale N hF.two F.E.β hF.env.beta
  change Real.logb 2 (2*scRho N/F.E.ε N)+2≤_ at hlog
  have hL₁ := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  change 1≤logScale N at hL₁
  have hlog₀ : 0≤logScale N := zero_le_one.trans hL₁
  haveI : IsProbabilityMeasure (volume.withDensity fun x=>ENNReal.ofReal (F.offDens N L.I.a (Zh i) x)) := hμ
  have hQ : 0≤charge N/scRf N^2 := by unfold charge; positivity
  have hAB := hab L χ hχ Zh i j hij P T pad Cf cf Λ hF hL hPF hpad hτ hexp he heρ hρR hR hb hb1 hspace hvel
    hcur (F.offDens N L.I.a (Zh i)) (2*J) Δ (by positivity) hΔ hΔR hδ hpm hpb hps
    (fun t ht=>⟨(hjets t ht).1,(hjets t ht).2.2⟩) (F.offLaw N L.I.a (Zh j)) hj Lω hωF
  have hM := hm L χ hχ Zh i j hij P T pad Cf cf Λ hF hL hPF hexp he heρ hρR hR hb hb1 hspace hvel
    hcur P.ψ (F.offDens N L.I.a (Zh i)) H D₀ hH hD.le hDsmall hHsmall hjets
    hP.ψ.smooth.contDiffOn hP.ψ.smooth.continuous.measurable hJb hP.ψ.nonneg hP.ψ.support hJjet
    hpm (fun x=>(hpb x).1) hpd (F.offLaw N L.I.a (Zh j)) hj Lω hωF
  constructor
  · rw [integral_congr_ae (hclip.mono fun x hx=>congrArg abs hx)]
    refine hAB.trans ?_
    have hlog' : K₀+K₁*(Real.logb 2 (2*scRho N/F.E.ε N)+2)≤
        (K₀+K₁*((Real.log 2)⁻¹+2))*logScale N := by
      nlinarith only [mul_le_mul_of_nonneg_left hlog hK₁.le,mul_le_mul_of_nonneg_left hL₁ hK₀.le]
    unfold A
    calc
      _ ≤ (168*Cf*K*(2*J))*(charge N/scRf N^2)*Δ*
          ((K₀+K₁*((Real.log 2)⁻¹+2))*logScale N) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ ≤ _ := by
        have h₀ : 0≤(K₀+K₁*((Real.log 2)⁻¹+2))*logScale N*(charge N/scRf N^2)*Δ := by positivity
        nlinarith only [h₀]
  · rw [integral_congr_ae hclip]
    refine hM.trans ?_
    have hR_b : scRf N≤scRf N/scBf N := (le_div_iff₀ hb).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hb1 hR.le])
    have hL : (scRho N/scRf N)^8+9*H*scRf N+scRf N/scBf N≤
        (1+9*H)*((scRho N/scRf N)^8+scRf N/scBf N) := by
      nlinarith only [mul_le_mul_of_nonneg_left hR_b (show 0≤9*H by positivity),
        mul_nonneg (show 0≤9*H by positivity) (show 0≤(scRho N/scRf N)^8 by positivity)]
    have hJw : 0≤F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) i j := by
      unfold Pred.Jw
      apply mul_nonneg (by unfold charge scRho scRf powScale; positivity)
      apply integral_nonneg
      intro t
      dsimp only
      split_ifs <;> positivity
    have hC : 0≤C := by unfold C; positivity
    unfold B
    calc
      _ ≤ (8*Real.pi*(2+max 0 (Bs 0))*K₂*C)*
          ((1+9*H)*((scRho N/scRf N)^8+scRf N/scBf N))*F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) i j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hJw
      _ ≤ _ := by
        have h₀ : 0≤(1+9*H)*((scRho N/scRf N)^8+scRf N/scBf N)*F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) i j := by positivity
        nlinarith only [h₀]
end ChaosF.Proofs
