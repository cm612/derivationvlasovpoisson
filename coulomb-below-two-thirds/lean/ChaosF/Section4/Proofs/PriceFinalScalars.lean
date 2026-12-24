module
public import ChaosF.Section4.Proofs.PriceColourAssembly
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem price_small_bad_fraction :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → Real.exp (-likelihoodScale N)*(N:ℝ)^9≤((N:ℝ)⁻¹)^2 := by
  obtain ⟨n,hn⟩ := RepulsiveChaos.polylog_le_rpow 0.05 11 (by norm_num) 1 (by norm_num)
  refine ⟨n,?_⟩
  intro N hN hN2
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 11*logScale N≤likelihoodScale N := by
    have he : (N:ℝ)^(0.05:ℝ)≤likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
    exact (by simpa [logScale] using hn N hN : 11*logScale N≤(N:ℝ)^(0.05:ℝ)).trans he
  have he : Real.exp (11*logScale N)=(2*(N:ℝ))^11 := by
    rw [←show ((11:ℕ):ℝ)=11 by norm_num,Real.exp_natCast_mul]
    congr 1
    unfold logScale RepulsiveChaos.logScale
    exact Real.exp_log (by positivity)
  calc
    _ ≤ Real.exp (-(11*logScale N))*(N:ℝ)^9 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = ((2*(N:ℝ))^11)⁻¹*(N:ℝ)^9 := by rw [Real.exp_neg,he]
    _ ≤ _ := by
      have h : 0<(N:ℝ)^11 := by positivity
      field_simp
      nlinarith [show 0≤(N:ℝ)^11 by positivity]

theorem price_final_scalar {N : ℕ} (I : Step N) (E : Env) (hN : 2≤N)
    (hh : 0<I.h) (hh1 : I.h≤1) (hd : 0<I.d)
    (hNh : 1≤(N:ℝ)*I.h) (hinv : (N:ℝ)⁻¹≤I.h)
    (hbad : Real.exp (-likelihoodScale N)*(N:ℝ)^9≤((N:ℝ)⁻¹)^2)
    (a Ce Cp K : ℝ) (ha : 0<a) (hCe : 0<Ce) (hCp : 0<Cp) (hK : 0≤K) (me : ℕ)
    (hΩ : 1≤Omega (E.ε N) I.h N) :
    let L := logScale N
    let p := likelihoodScale N
    let C₀ := (Ce+2)*L^me*Real.sqrt ((N:ℝ)*I.h)
    let V := (2*Ce+1)*Cp*L^(me+2)*Omega (E.ε N) I.h N*I.h*(a0 I.d N+I.h)
    let r := 2*(Ce+6)*L^(me+2)*p+(a+6)*p
    let H := 2*(N:ℝ)*(K*L*charge N*I.h^2)*C₀+r*V
    let C := 8*(2*K*(Ce+2)+(2*(Ce+6)+a+6)*(2*Ce+1)*Cp+12)+Ce+5+1
    8*(H+2*Real.exp (-p)*(6*(N:ℝ)^9))≤C*L^(2*me+4)*(I.h*CPlus (E.ε N) I.h I.d N) := by
  dsimp only
  let L := logScale N
  let p := likelihoodScale N
  let Ω := Omega (E.ε N) I.h N
  let A := a0 I.d N
  let R := Real.sqrt ((N:ℝ)*I.h)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 1≤L := eib_L_ge_one hN
  have hLp (k : ℕ) : 1≤L^k := one_le_pow₀ hL
  have hpow (a b : ℕ) (hab : a≤b) : L^a≤L^b := pow_le_pow_right₀ hL hab
  have hR : 1≤R := by unfold R; rwa [Real.le_sqrt (by norm_num) (by positivity),one_pow]
  have hq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hA : 0≤A := by unfold A a0 scD charge likelihoodScale; positivity
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hX : 0≤I.h^2*R := by positivity
  have hY : 0≤p*Ω*I.h*(A+I.h) := by positivity
  have h1 : 2*(N:ℝ)*(K*L*charge N*I.h^2)*((Ce+2)*L^me*R)≤
      2*K*(Ce+2)*L^(2*me+4)*(I.h^2*R) := by
    calc
      _ = 2*K*(Ce+2)*L^(me+1)*(I.h^2*R) := by rw [pow_succ]; linear_combination (2*K*(Ce+2)*L^me*L*I.h^2*R)*hq
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hX
        exact mul_le_mul_of_nonneg_left (hpow _ _ (by omega)) (by positivity)
  have h2 : (2*(Ce+6)*L^(me+2)*p+(a+6)*p)*((2*Ce+1)*Cp*L^(me+2)*Ω*I.h*(A+I.h))≤
      (2*(Ce+6)+a+6)*(2*Ce+1)*Cp*L^(2*me+4)*(p*Ω*I.h*(A+I.h)) := by
    have he : (a+6)*p≤(a+6)*L^(me+2)*p := by
      apply mul_le_mul_of_nonneg_right _ hp
      exact le_mul_of_one_le_right (by positivity) (hLp _)
    calc
      _ ≤ (2*(Ce+6)*L^(me+2)*p+(a+6)*L^(me+2)*p)*((2*Ce+1)*Cp*L^(me+2)*Ω*I.h*(A+I.h)) := by gcongr
      _ = _ := by rw [show 2*me+4=(me+2)+(me+2) by omega,pow_add]; ring
  have h3 : 2*Real.exp (-p)*(6*(N:ℝ)^9)≤12*L^(2*me+4)*(I.h^2*R) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0≤(N:ℝ)⁻¹) hinv 2
    have h4 : I.h^2≤I.h^2*R := by nlinarith
    have h5 : I.h^2*R≤L^(2*me+4)*(I.h^2*R) := by exact le_mul_of_one_le_left hX (hLp _)
    calc
      _ = 12*(Real.exp (-p)*(N:ℝ)^9) := by ring
      _ ≤ 12*((N:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left hbad (by norm_num)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hsq.trans (h4.trans h5)) (by norm_num : (0:ℝ)≤12)).trans_eq (by ring)
  have hC : I.h*CPlus (E.ε N) I.h I.d N=I.h^2*R+p*Ω*I.h*(A+I.h) := by
    unfold CPlus R
    rw [show (N:ℝ)*I.h^3=I.h^2*((N:ℝ)*I.h) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hh.le]
    ring
  change 8*((2*(N:ℝ)*(K*L*charge N*I.h^2)*((Ce+2)*L^me*R)+
      (2*(Ce+6)*L^(me+2)*p+(a+6)*p)*((2*Ce+1)*Cp*L^(me+2)*Ω*I.h*(A+I.h)))+
      2*Real.exp (-p)*(6*(N:ℝ)^9))≤
      (8*(2*K*(Ce+2)+(2*(Ce+6)+a+6)*(2*Ce+1)*Cp+12)+Ce+5+1)*L^(2*me+4)*(I.h*CPlus (E.ε N) I.h I.d N)
  rw [hC]
  calc
    _ ≤ 8*(2*K*(Ce+2)*L^(2*me+4)*(I.h^2*R)+
      (2*(Ce+6)+a+6)*(2*Ce+1)*Cp*L^(2*me+4)*(p*Ω*I.h*(A+I.h))+
      12*L^(2*me+4)*(I.h^2*R)) := by linarith
    _ ≤ _ := by
      have hx := mul_nonneg (show 0≤L^(2*me+4) by positivity) hX
      have hy := mul_nonneg (show 0≤L^(2*me+4) by positivity) hY
      nlinarith [mul_nonneg hx (show 0≤(2*(Ce+6)+a+6)*(2*Ce+1)*Cp by positivity),
        mul_nonneg hy (show 0≤2*K*(Ce+2) by positivity),mul_nonneg hy (show 0≤(12:ℝ) by norm_num),
        mul_nonneg (mul_nonneg (show 0≤Ce+5+1 by positivity) (show 0≤L^(2*me+4) by positivity)) (add_nonneg hX hY)]
end ChaosF.Proofs
