module
public import ChaosF.Section5.Proofs.CentralCubeOnList
public import ChaosF.Section5.Proofs.CanonListAbsorb

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

theorem central_cube_absorb (C d₁ d₂ : ℝ) (m : ℕ) (hC : 1≤C) (hd₁ : 0<d₁) (hd₂ : 0<d₂) :
    ∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      let K := C*logScale N^m
      let δ := (likelihoodScale N*scH N)*(N:ℝ)^(-(2*d))
      (likelihoodScale N*scH N)*(N:ℝ)^(-(eta/100))≤δ ∧
      (N:ℝ)^(-d₁)*(likelihoodScale N*scH N)≤δ ∧
      (N:ℝ)^(-d₂)*(likelihoodScale N*scH N)≤δ ∧
      10000*K^14*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) ∧
      120*K^6*(likelihoodScale N*scH N)*(N:ℝ)^(-20000*eta)≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d := min (min d₁ d₂) (eta/100)/2
  have hd : 0<d := div_pos (lt_min (lt_min hd₁ hd₂) (by norm_num [eta])) (by norm_num)
  obtain ⟨Na,hNa⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (10000*C^14) d 1 (14*m) hd one_pos)
  refine ⟨d,hd,Na,?_⟩
  intro N hNN hN K δ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  have hK : 1≤K := hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hL))
  have hK0 := zero_le_one.trans hK
  have hd₁' : 2*d≤d₁ := by dsimp [d]; linarith [min_le_left (min d₁ d₂) (eta/100),min_le_left d₁ d₂]
  have hd₂' : 2*d≤d₂ := by dsimp [d]; linarith [min_le_left (min d₁ d₂) (eta/100),min_le_right d₁ d₂]
  have hε : 2*d≤eta/100 := by dsimp [d]; linarith [min_le_right (min d₁ d₂) (eta/100)]
  have hpow (x : ℝ) (hx : 2*d≤x) : (N:ℝ)^(-x)≤(N:ℝ)^(-(2*d)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hδ : 0≤δ := by unfold δ; positivity
  have hA : 10000*K^14*(N:ℝ)^(-d)≤1 := by
    have h := hNa N hNN
    unfold K
    rw [mul_pow,←pow_mul,show m*14=14*m by omega]
    simpa only [mul_assoc,logScale] using h
  have hAbs : 10000*K^14*δ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
    have he : (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) := by rw [←Real.rpow_add hn]; congr 1; ring
    unfold δ
    rw [he]
    calc
      _ = (10000*K^14*(N:ℝ)^(-d))*((N:ℝ)^(-d)*(likelihoodScale N*scH N)) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (show 0≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) by positivity)
  refine ⟨mul_le_mul_of_nonneg_left (hpow _ hε) (by positivity),
    (mul_le_mul_of_nonneg_right (hpow _ hd₁') (by positivity)).trans_eq (by unfold δ; ring),
    (mul_le_mul_of_nonneg_right (hpow _ hd₂') (by positivity)).trans_eq (by unfold δ; ring),hAbs,?_⟩
  have h₆ : K^6≤K^14 := pow_le_pow_right₀ hK (by norm_num)
  have hcoeff : 120*K^6≤10000*K^14 := by nlinarith only [h₆,show 0≤K^14 by positivity]
  have hε' : 2*d≤20000*eta := hε.trans (by norm_num [eta])
  calc
    _ ≤ 120*K^6*δ := by
      unfold δ
      rw [show -20000*eta=-(20000*eta) by ring]
      exact (mul_le_mul_of_nonneg_left (hpow _ hε') (show 0≤120*K^6*(likelihoodScale N*scH N) by positivity)).trans_eq (by ring)
    _ ≤ 10000*K^14*δ := mul_le_mul_of_nonneg_right hcoeff hδ
    _ ≤ _ := hAbs

end ChaosF.Proofs
