module
public import ChaosF.Section5.Proofs.CentralRareScales
public import ChaosF.Section5.Proofs.CanonListAbsorb

@[expose] public section
namespace ChaosF.Proofs
open Set Classical ChaosF.S5

set_option maxHeartbeats 650000 in
/-- Absorb all logarithmic losses only after the strict central
powers and the diagonal saving have been established. -/
theorem central_rare_absorb (Cw Cd Cz Cn C₀ A d₀ : ℝ) (k : ℕ)
    (hCw : 0<Cw) (hCd : 0<Cd) (hCz : 0<Cz) (hCn : 0<Cn) (hC₀ : 1≤C₀) (hA : 0<A) (hd₀ : 0<d₀) :
    ∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ (Bs : ℕ→ℝ) (Q : Piece),Q.Ok N Bs→Q.Central N→
      let h := scH N
      let p := likelihoodScale N
      let L := logScale N
      let q := charge N
      let K := C₀*L^k
      let J := K*(1+Q.m N)
      let M₁ := (N:ℝ)^3*(Cw*Q.m N/N)*(Cd*L^3*q^2*h/Q.ell^2)
      let M₂ := (N:ℝ)^3*(Cn*Q.r^2*(2*K*h)^3/Q.v^2)*(Cd*L^3*q^2*h/Q.ell^2)
      let M₃ := (N:ℝ)^4*(Cw*Q.m N/N)*(Cd*L^3*q^2*h/Q.ell^2)*(Cz*L^3*q^2*h/(Q.ell*Q.tc N))
      ∀ n : ℕ,(n:ℝ)≤A*p→
        (1+2*K)*((N:ℝ)^(-d₀)*(p*h))+Q.U N*(Q.kap N*(2*Real.exp 1*M₁+18*(n:ℝ)*J*K)+
          3*(2*Real.exp 1*M₂+18*(n:ℝ)*J*K)+2*(2*Real.exp 1*M₃+128*(n:ℝ)*J*K^2))≤
          (N:ℝ)^(-d)*(p*h) := by
  let ε := eta/100
  have hε : 0<ε := by norm_num [ε,eta]
  let d := min d₀ ε/2
  have hd : 0<d := div_pos (lt_min hd₀ hε) (by norm_num)
  let C := 1+2*C₀+2*Real.exp 1*Cw*Cd+48*Real.exp 1*Cn*Cd*C₀^3+
    4*Real.exp 1*Cw*Cd*Cz+656*A*C₀^3
  have hC : 0<C := by dsimp [C]; positivity [show 0≤C₀ by linarith]
  let m := 3*k+6
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C d 1 m hd one_pos)
  refine ⟨d,hd,Na,?_⟩
  intro N hNN hN Bs Q hQ hc h p L q K J M₁ M₂ M₃ n hnB
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hp : 0<p := Real.rpow_pos_of_pos hn _
  have hL : 1≤L := mid_logScale_one_le N hN
  have hK : 1≤K := hC₀.trans (le_mul_of_one_le_right (zero_le_one.trans hC₀) (one_le_pow₀ hL))
  have hK0 : 0≤K := zero_le_one.trans hK
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  obtain ⟨hκ,h₁,h₂,h₃⟩ := central_rare_mean_scales hN hQ hc hCw.le hCd.le hCz.le hCn.le hK0
  have hJscale : Q.U N*J≤2*K*h*(N:ℝ)^(-ε) := by
    have hh := mul_le_mul_of_nonneg_left (central_edge_scales hN hQ hc).1 hK0
    change _≤2*K*h*(N:ℝ)^(-ε)
    dsimp [J,ε] at *
    nlinarith only [hh]
  have hpen : Q.U N*(Q.kap N*(18*(n:ℝ)*J*K)+3*(18*(n:ℝ)*J*K)+2*(128*(n:ℝ)*J*K^2))≤
      656*A*K^3*(p*h)*(N:ℝ)^(-ε) := by
    have hκ' := mul_le_of_le_one_left (show 0≤18*(n:ℝ)*J*K by positivity) hκ.2
    have hK2 : K≤K^2 := by nlinarith only [mul_le_mul_of_nonneg_left hK hK0]
    have hh₁ := mul_le_mul_of_nonneg_left hK2 (show 0≤72*(n:ℝ)*J by positivity)
    have hinside : Q.kap N*(18*(n:ℝ)*J*K)+3*(18*(n:ℝ)*J*K)+2*(128*(n:ℝ)*J*K^2)≤328*(n:ℝ)*J*K^2 := by
      nlinarith only [hκ',hh₁]
    calc
      _ ≤ Q.U N*(328*(n:ℝ)*J*K^2) := mul_le_mul_of_nonneg_left hinside hU
      _ = 328*(n:ℝ)*(Q.U N*J)*K^2 := by ring
      _ ≤ 328*(A*p)*(2*K*h*(N:ℝ)^(-ε))*K^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hnB (by norm_num)) hJscale (mul_nonneg hU hJ) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hd2 : 2*d≤d₀ := by dsimp [d]; linarith [min_le_left d₀ ε]
  have he2 : 2*d≤ε := by dsimp [d]; linarith [min_le_right d₀ ε]
  have hpd : (N:ℝ)^(-d₀)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpe : (N:ℝ)^(-ε)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hpow : (N:ℝ)^(-d)*(N:ℝ)^(-d)=(N:ℝ)^(-(2*d)) := by rw [←Real.rpow_add hn]; congr 1; ring
  have hdiag : (1+2*K)*((N:ℝ)^(-d₀)*(p*h))≤(1+2*C₀)*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    have hKL : K≤C₀*L^m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [m]; omega)) (zero_le_one.trans hC₀)
    have hLpow : 1≤L^m := one_le_pow₀ hL
    have hh : 1+2*K≤(1+2*C₀)*L^m := by nlinarith only [hKL,hLpow]
    exact (mul_le_mul hh (mul_le_mul_of_nonneg_right hpd (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
  have hL3 : L^3≤L^m := pow_le_pow_right₀ hL (by dsimp [m]; omega)
  have hL6 : L^6≤L^m := pow_le_pow_right₀ hL (by dsimp [m]; omega)
  have hK3 : K^3*L^3≤C₀^3*L^m := by
    dsimp [K]
    rw [mul_pow,←pow_mul,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [m]; omega)) (by positivity)
  have hK3' : K^3≤C₀^3*L^m := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)).trans hK3
  have hmean₁ : Q.U N*Q.kap N*(2*Real.exp 1*M₁)≤2*Real.exp 1*Cw*Cd*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    have hh := mul_le_mul_of_nonneg_left h₁ (show 0≤2*Real.exp 1 by positivity)
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hL3 (show 0≤2*Real.exp 1*Cw*Cd by positivity))
      (mul_le_mul_of_nonneg_left hpe (show 0≤p*h by positivity)) (by positivity) (by positivity)
    dsimp [ε] at *
    nlinarith only [hh,ht]
  have hmean₂ : Q.U N*(3*(2*Real.exp 1*M₂))≤48*Real.exp 1*Cn*Cd*C₀^3*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    have hh := mul_le_mul_of_nonneg_left h₂ (show 0≤6*Real.exp 1 by positivity)
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hK3 (show 0≤48*Real.exp 1*Cn*Cd by positivity))
      (mul_le_mul_of_nonneg_left hpe (show 0≤p*h by positivity)) (by positivity) (by positivity)
    dsimp [ε] at *
    nlinarith only [hh,ht]
  have hmean₃ : Q.U N*(2*(2*Real.exp 1*M₃))≤4*Real.exp 1*Cw*Cd*Cz*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    have hh := mul_le_mul_of_nonneg_left h₃ (show 0≤4*Real.exp 1 by positivity)
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hL6 (show 0≤4*Real.exp 1*Cw*Cd*Cz by positivity))
      (mul_le_mul_of_nonneg_left hpe (show 0≤p*h by positivity)) (by positivity) (by positivity)
    dsimp [ε] at *
    nlinarith only [hh,ht]
  have hpen' : 656*A*K^3*(p*h)*(N:ℝ)^(-ε)≤656*A*C₀^3*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hK3' (show 0≤656*A by positivity))
      (mul_le_mul_of_nonneg_left hpe (show 0≤p*h by positivity)) (by positivity) (by positivity)
    nlinarith only [hh]
  have htotal : (1+2*K)*((N:ℝ)^(-d₀)*(p*h))+Q.U N*(Q.kap N*(2*Real.exp 1*M₁+18*(n:ℝ)*J*K)+
      3*(2*Real.exp 1*M₂+18*(n:ℝ)*J*K)+2*(2*Real.exp 1*M₃+128*(n:ℝ)*J*K^2))≤
        C*L^m*(p*h)*(N:ℝ)^(-(2*d)) := by
    dsimp [C]
    nlinarith only [hdiag,hmean₁,hmean₂,hmean₃,hpen.trans hpen']
  have habs : C*L^m*(N:ℝ)^(-d)≤1 := hNa N hNN
  refine htotal.trans ?_
  rw [←hpow]
  calc
    _ = (C*L^m*(N:ℝ)^(-d))*((N:ℝ)^(-d)*(p*h)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) habs

end ChaosF.Proofs
