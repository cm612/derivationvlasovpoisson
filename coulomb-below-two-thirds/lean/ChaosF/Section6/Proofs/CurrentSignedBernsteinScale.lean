module
public import ChaosF.Section6.Proofs.CurrentSignedScaleCore
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs

/-- One uniform logarithmic loss can cover the constants in the
absolute and signed moments, the number of matchings, and the cap.
The final margin is limited by the q/epsilon cap, not the variance. -/
theorem current_signed_bernstein_scale (C A : ℝ) (hC : 1≤C) (hA : 1≤A) (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ β : ℝ,BetaRange β→
      let h := scH N
      let p := likelihoodScale N
      let r := curSigR N
      let Δ := h^2*charge N/r^2
      let M := charge N/(coreRadius β N)^2
      let W := (N:ℝ)*h^2*charge N/r
      let J := charge N*scRho N/scRf N^2
      let loss := scRf N/powScale (-90000) N+(scRho N/scRf N)^8
      let K := C*logScale N^m
      let t := A*p
      K*(K*((N:ℝ)*h*scRho N*loss+p*J)+
        Real.sqrt (2*(K*M*Δ*W)*t)+(4/3)*(K*(charge N/coreRadius β N))*t)
        ≤ (N:ℝ)^(-0.000060:ℝ)*(p*h) := by
  obtain ⟨N₀,hlogAbs⟩ := RepulsiveChaos.polylog_le_rpow 0.000060 ((5+4*A)*C^2)
    (by norm_num) (2*m) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN h2 β hβ h p r Δ M W J loss K t
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hNpos : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hh : 0≤h := by unfold h scH powScale; positivity
  have hL := RepulsiveChaos.StepRest.step_logScale_one_le h2
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hK0 : 0≤K := zero_le_one.trans hK
  have hA0 : 0≤A := zero_le_one.trans hA
  let e := (N:ℝ)^(-0.000120:ℝ)
  have he : 0≤e := by unfold e; positivity
  obtain ⟨_,_,hVar,hCap,hMean,_,_⟩ := cur_sig_raw N h2 β hβ
  have he2 : e^2=(N:ℝ)^(-0.000240:ℝ) := by
    unfold e
    rw [←Real.rpow_natCast,←Real.rpow_mul hNpos.le]
    norm_num
  have hv : M*Δ*W≤e^2*(p*h^2) := hVar.trans
    (mul_le_mul_of_nonneg_right (by rw [he2]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      (mul_nonneg hp (sq_nonneg h)))
  have hm : (N:ℝ)*h*scRho N*loss+p*J≤3*e*(p*h) :=
    hMean.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (-0.077985:ℝ)≤-0.000120)) (by norm_num))
      (mul_nonneg hp hh))
  have hVnonneg : 0≤M*Δ*W := by
    unfold M Δ W r curSigR charge h scH powScale
    positivity
  have hx : 0≤2*(K*M*Δ*W)*t := by
    unfold t
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (show 0≤(2:ℝ) by norm_num) hK0) hVnonneg) (mul_nonneg hA0 hp)]
  have hy : 2*(K*M*Δ*W)*t≤(2*A*K)*(e*(p*h))^2 := by
    have H := mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg (show 0≤(2:ℝ) by norm_num) hK0) (mul_nonneg hA0 hp))
    unfold t
    nlinarith only [H]
  have hc : 2*A*K≤((2*A+1)*K)^2 := by
    calc
      _ ≤ (2*A*K+1)^2 := by nlinarith only [sq_nonneg (2*A*K),mul_nonneg (by positivity : 0≤2*A) hK0]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith only [hK]) 2
  have hroot : Real.sqrt (2*(K*M*Δ*W)*t)≤((2*A+1)*K)*e*(p*h) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hx]
    refine hy.trans ?_
    have H := mul_le_mul_of_nonneg_right hc (sq_nonneg (e*(p*h)))
    nlinarith only [H]
  have hMean' := mul_le_mul_of_nonneg_left hm hK0
  have hCap0 : charge N/coreRadius β N≤e*h := hCap
  have hCap' : (4/3)*(K*(charge N/coreRadius β N))*t≤(4/3)*A*K*e*(p*h) := by
    have H := mul_le_mul_of_nonneg_left hCap0 (mul_nonneg (by norm_num : 0≤(4/3:ℝ))
      (mul_nonneg hK0 (mul_nonneg hA0 hp)))
    unfold t
    nlinarith only [H]
  have hTot : K*((N:ℝ)*h*scRho N*loss+p*J)+Real.sqrt (2*(K*M*Δ*W)*t)+
      (4/3)*(K*(charge N/coreRadius β N))*t ≤ (5+4*A)*K*e*(p*h) := by
    nlinarith only [hMean',hCap',hroot,mul_nonneg (mul_nonneg (mul_nonneg hA0 hK0) he) (mul_nonneg hp hh),
      mul_nonneg (mul_nonneg hK0 he) (mul_nonneg hp hh)]
  calc
    _ ≤ K*((5+4*A)*K*e*(p*h)) := mul_le_mul_of_nonneg_left hTot hK0
    _ = ((5+4*A)*C^2*logScale N^(2*m))*e*(p*h) := by unfold K; rw [pow_mul]; ring
    _ ≤ (N:ℝ)^(0.000060:ℝ)*e*(p*h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlogAbs N hN) he) (mul_nonneg hp hh)
    _ = _ := by unfold e; rw [←Real.rpow_add hNpos]; norm_num

end ChaosF.Proofs
