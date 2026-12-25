module
public import ChaosF.Section5.Proofs.MidLinearExchangePoint

@[expose] public section
namespace ChaosF.Proofs
open S5 Filter

theorem mid_linear_exchange_absorb (C₀ Cg C' d₀ : ℝ) (k m' : ℕ)
    (hC₀ : 0≤C₀) (hCg : 0≤Cg) (hd₀ : 0<d₀) :
    ∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)+
        80*Cg*(C₀*logScale N^k)^2*(max 1 C'*logScale N^m')*(likelihoodScale N*scH N)*(N:ℝ)^(-10000*eta)
      ≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d := min d₀ (10000*eta)/2
  have hd : 0<d := div_pos (lt_min hd₀ (by norm_num [eta])) (by norm_num)
  let B := 80*Cg*C₀^2*max 1 C'
  have hB : 0≤B := by unfold B; positivity
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (1+B) d 1 (2*k+m') hd one_pos)
  refine ⟨d,hd,N₀,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hl := mid_logScale_one_le N hN
  have hh : 0≤likelihoodScale N*scH N := by unfold likelihoodScale scH powScale; positivity
  have h₁ : (N:ℝ)^(-d₀)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold d; linarith [min_le_left d₀ (10000*eta)])
  have h₂ : (N:ℝ)^(-10000*eta)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by unfold d; linarith [min_le_right d₀ (10000*eta)])
  have hlog : 1≤logScale N^(2*k+m') := one_le_pow₀ hl
  have hA := hN₀ N hNN
  have hA' : (1+B)*logScale N^(2*k+m')*(N:ℝ)^(-d)≤1 := by
    simpa only [logScale,mul_assoc,neg_mul] using hA
  let p := likelihoodScale N*scH N
  have hP : 0≤p := hh
  have he : 80*Cg*(C₀*logScale N^k)^2*(max 1 C'*logScale N^m')=B*logScale N^(2*k+m') := by
    unfold B
    rw [pow_add,show 2*k=k*2 by omega,pow_mul,mul_pow]
    ring
  rw [he]
  calc
    _ ≤ (N:ℝ)^(-(2*d))*p+B*logScale N^(2*k+m')*p*(N:ℝ)^(-(2*d)) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hP) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ ≤ ((1+B)*logScale N^(2*k+m'))*(N:ℝ)^(-(2*d))*p := by
      have h := mul_le_mul_of_nonneg_right hlog (show 0≤(N:ℝ)^(-(2*d))*p by positivity)
      nlinarith only [h]
    _ = ((1+B)*logScale N^(2*k+m')*(N:ℝ)^(-d))*((N:ℝ)^(-d)*p) := by
      rw [show (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; ring]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hA'

end ChaosF.Proofs
