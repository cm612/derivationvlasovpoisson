module
public import ChaosF.Section5.Proofs.CentralCubeFamilyScale

@[expose] public section
namespace ChaosF.Proofs
open S5

/-- Prices of one far-cover family, including the exceptional incidence
budget in the ball test and not only its volume mean. -/
theorem central_cube_family_cost {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece}
    (hQ : Q.Ok N Bs) (hc : Q.Central N)
    (K y B n V : ℝ) (hK : 1≤K) (hy : y∈Set.Icc (scH N) 1)
    (hB : aTh N≤B) (hB' : B≤K*bStar' N) (hn : 0≤n)
    (hcount : n≤K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B)))
    (hV : 0≤V) (hV' : V≤n*(K*y)^3) :
    let p := likelihoodScale N
    let h := scH N
    let u := h*B/Q.ell
    Q.U N*K*(p*(1+Q.m N)+N*V*Q.m N)*F1 u≤
      12*K^7*(p*h)*(N:ℝ)^(-(eta/100)) ∧
    Q.U N*K*(p*(1+Q.m N)+N*V*Q.m N*(charge N*h/Q.ell^2))*min 1 u≤
      4*K^5*(p*h)*(N:ℝ)^(-(eta/100)) := by
  intro p h u
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hN' _
  have hh : 0<h := Real.rpow_pos_of_pos hN' _
  have hK0 := zero_le_one.trans hK
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hN' _).trans_le hQ.low
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hell := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).1
  obtain ⟨ha,hBs,_,_⟩ := central_cube_basic_powers N hN
  have hB0 : 0≤B := ((Real.rpow_pos_of_pos hN' _).le.trans ha).trans hB
  have hu : 0≤u := by unfold u; positivity
  have hF : 0≤F1 u := by unfold F1; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hmin : 0≤min 1 u := le_min zero_le_one hu
  have hgs : 1≤gStar N := by unfold gStar; exact le_add_of_nonneg_right (by positivity)
  have hi := (central_cube_incidence_scale hN hQ hc).2
  have hi' : Q.U N/Q.ell*(1+Q.m N)≤3*(N:ℝ)^(32000*eta) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_left hm hgs) 1) (div_nonneg hU hell.le)).trans hi
  have hBp : B≤2*K*(N:ℝ)^(-319000*eta) :=
    hB'.trans ((mul_le_mul_of_nonneg_left hBs hK0).trans_eq (by ring))
  have hpower : (N:ℝ)^(32000*eta)*(N:ℝ)^(-319000*eta)≤(N:ℝ)^(-(eta/100)) := by
    rw [←Real.rpow_add hN']
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  have hweak : (N:ℝ)^(-100000*eta)≤(N:ℝ)^(-(eta/100)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  have hiF : Q.U N*p*(1+Q.m N)*F1 u≤6*K*(p*h)*(N:ℝ)^(-(eta/100)) := by
    calc
      _ ≤ Q.U N*p*(1+Q.m N)*u := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = (p*h)*(Q.U N/Q.ell*(1+Q.m N))*B := by unfold u; ring
      _ ≤ (p*h)*(3*(N:ℝ)^(32000*eta))*(2*K*(N:ℝ)^(-319000*eta)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hi' (by positivity)) hBp hB0 (by positivity)
      _ = 6*K*(p*h)*((N:ℝ)^(32000*eta)*(N:ℝ)^(-319000*eta)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)
  have himin : Q.U N*p*(1+Q.m N)*min 1 u≤2*(p*h)*(N:ℝ)^(-(eta/100)) := by
    calc
      _ ≤ Q.U N*p*(1+Q.m N)*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = p*(Q.U N*(1+Q.m N)) := by ring
      _ ≤ p*(2*h*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left (central_edge_scales hN hQ hc).1 hp.le
      _ = _ := by ring
  obtain ⟨hmean₁,hmean₂⟩ := central_cube_family_means hN hQ hc K y B n hK hy hB hB' hn hcount
  have hm₁ : Q.U N*N*V*Q.m N*F1 u≤6*K^6*(p*h)*(N:ℝ)^(-(eta/100)) := by
    calc
      _ ≤ Q.U N*N*(n*(K*y)^3)*Q.m N*F1 u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV' (by positivity)) hm) hF
      _ ≤ 6*K^6*(p*h)*(N:ℝ)^(-100000*eta) := hmean₁
      _ ≤ _ := mul_le_mul_of_nonneg_left hweak (by positivity)
  have hm₂ : Q.U N*N*V*Q.m N*(charge N*h/Q.ell^2)*min 1 u≤2*K^4*(p*h)*(N:ℝ)^(-(eta/100)) := by
    calc
      _ ≤ Q.U N*N*(n*(K*y)^3)*Q.m N*(charge N*h/Q.ell^2)*min 1 u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV' (by positivity)) hm) (div_nonneg (mul_nonneg hq hh.le) (sq_nonneg _))) hmin
      _ ≤ 2*K^4*(p*h)*(N:ℝ)^(-100000*eta) := hmean₂
      _ ≤ _ := mul_le_mul_of_nonneg_left hweak (by positivity)
  have hK6 : K≤K^6 := by
    calc K=K^1 := by ring
         _≤_ := pow_le_pow_right₀ hK (by norm_num)
  have hK4 : 1≤K^4 := one_le_pow₀ hK
  have hprice₁ : 6*K*(p*h)*(N:ℝ)^(-(eta/100))≤6*K^6*(p*h)*(N:ℝ)^(-(eta/100)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK6 (by norm_num)) (mul_nonneg hp.le hh.le)) (Real.rpow_nonneg hN'.le _)
  have hprice₂ : 2*(p*h)*(N:ℝ)^(-(eta/100))≤2*K^4*(p*h)*(N:ℝ)^(-(eta/100)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hK4] : 2≤2*K^4) (mul_nonneg hp.le hh.le)) (Real.rpow_nonneg hN'.le _)
  constructor
  · calc
      _ = K*(Q.U N*p*(1+Q.m N)*F1 u+Q.U N*N*V*Q.m N*F1 u) := by ring
      _ ≤ K*(6*K*(p*h)*(N:ℝ)^(-(eta/100))+6*K^6*(p*h)*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left (add_le_add hiF hm₁) hK0
      _ ≤ K*(6*K^6*(p*h)*(N:ℝ)^(-(eta/100))+6*K^6*(p*h)*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left (add_le_add hprice₁ le_rfl) hK0
      _ = _ := by ring
  · calc
      _ = K*(Q.U N*p*(1+Q.m N)*min 1 u+Q.U N*N*V*Q.m N*(charge N*h/Q.ell^2)*min 1 u) := by ring
      _ ≤ K*(2*(p*h)*(N:ℝ)^(-(eta/100))+2*K^4*(p*h)*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left (add_le_add himin hm₂) hK0
      _ ≤ K*(2*K^4*(p*h)*(N:ℝ)^(-(eta/100))+2*K^4*(p*h)*(N:ℝ)^(-(eta/100))) :=
        mul_le_mul_of_nonneg_left (add_le_add hprice₂ le_rfl) hK0
      _ = _ := by ring

end ChaosF.Proofs
