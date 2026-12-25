module
public import ChaosF.Section5.Proofs.CentralCubeMeanScale
public import ChaosF.Section5.Proofs.CentralCubeIncidenceScale

@[expose] public section
namespace ChaosF.Proofs
open S5

theorem central_cube_volume {N : ℕ} (hN : 2≤N) (K y B n : ℝ) (hK : 1≤K) (hy : 0<y) (hB : 0<B)
    (hn : 0≤n) (hcount : n≤K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B))) :
    n*(K*y)^3≤K^4*likelihoodScale N*charge N*(y^2/B^2+y/B) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hK0 : 0≤K := zero_le_one.trans hK
  calc
    _ ≤ K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B))*(K*y)^3 :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by unfold charge; field_simp

theorem central_cube_family_means {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) (hc : Q.Central N)
    (K y B n : ℝ) (hK : 1≤K) (hy : y∈Set.Icc (scH N) 1) (hB : aTh N≤B) (hB' : B≤K*bStar' N)
    (hn : 0≤n) (hcount : n≤K*(likelihoodScale N/(N*y*B^2)+likelihoodScale N/(N*y^2*B))) :
    let V := n*(K*y)^3
    let u := scH N*B/Q.ell
    Q.U N*N*V*Q.m N*F1 u≤6*K^6*(likelihoodScale N*scH N)*(N:ℝ)^(-100000*eta) ∧
    Q.U N*N*V*Q.m N*(charge N*scH N/Q.ell^2)*min 1 u≤2*K^4*(likelihoodScale N*scH N)*(N:ℝ)^(-100000*eta) := by
  intro V u
  let p := likelihoodScale N
  let h := scH N
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hK0 : 0≤K := zero_le_one.trans hK
  have hp : 0<p := Real.rpow_pos_of_pos hn' _
  have hh : 0<h := Real.rpow_pos_of_pos hn' _
  have hy0 : 0<y := hh.trans_le hy.1
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn' _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn' _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn' _).trans_le hQ.low
  have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  have ha : 0<aTh N := by unfold aTh tStar; have hp' : 0<likelihoodScale N := hp; have hh' : 0<scH N := hh; positivity
  have hB0 : 0<B := ha.trans_le hB
  have hBs : 0≤bStar' N := by unfold bStar' charge; have hp' : 0<likelihoodScale N := hp; have hh' : 0<scH N := hh; positivity
  have hts : 0<tStar N := by unfold tStar; have hp' : 0<likelihoodScale N := hp; positivity
  have hV : 0≤V := by unfold V; positivity
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hQr : 0≤Q.Qr N := by unfold Piece.Qr; have hp' : 0<likelihoodScale N := hp; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hNq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hell := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).1
  have hu : 0≤u := by unfold u; positivity
  have hvol := central_cube_volume hN K y B n hK hy0 hB0 hn hcount
  change V≤K^4*p*charge N*(y^2/B^2+y/B) at hvol
  obtain ⟨hfact₁,hfact₂,hfact₃⟩ := central_cube_mean_factors hN hQ hc B hB0.le
  obtain ⟨hpow₁,hpow₂⟩ := central_cube_mean_powers N hN
  change p*h/aTh N*(bStar' N+(bStar' N)^2)≤_ at hpow₁
  change p*charge N*((aTh N)⁻¹+(aTh N)⁻¹^2)≤_ at hpow₂
  have hVB : (N:ℝ)*V*B^3≤K^6*p*(bStar' N+(bStar' N)^2) := by
    have he : (N:ℝ)*(K^4*p*charge N*(y^2/B^2+y/B))*B^3=K^4*p*(y^2*B+y*B^2) := by
      rw [←mul_assoc]
      calc _ = (N:ℝ)*charge N*(K^4*p*(y^2*B+y*B^2)) := by field_simp
           _ = _ := by rw [hNq,one_mul]
    have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol hn'.le) (pow_nonneg hB0.le 3)).trans_eq he
    have hy2 := pow_le_one₀ hy0.le hy.2 (n:=2)
    have hb₁ := mul_le_of_le_one_left hB0.le hy2
    have hb₂ := mul_le_of_le_one_left (sq_nonneg B) hy.2
    have hBs2 := pow_le_pow_left₀ hB0.le hB' 2
    have hBs1 : K*bStar' N≤K^2*bStar' N := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right hK hK0]) hBs
    have hsum : y^2*B+y*B^2≤K^2*(bStar' N+(bStar' N)^2) := by nlinarith only [hb₁,hb₂,hB',hBs1,hBs2]
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))
  have hVB' : V*B/aTh N≤K^4*(p*charge N)*((aTh N)⁻¹+(aTh N)⁻¹^2) := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvol hB0.le) ha.le
    have he : K^4*p*charge N*(y^2/B^2+y/B)*B/aTh N=K^4*(p*charge N)*(y^2/B+y)/aTh N := by field_simp
    rw [he] at h
    have hy2 := pow_le_one₀ hy0.le hy.2 (n:=2)
    have hinv := inv_anti₀ ha hB
    have hterm : y^2/B≤(aTh N)⁻¹ := (div_le_div_of_nonneg_right hy2 hB0.le).trans (by simpa only [one_div] using hinv)
    have hs := add_le_add hterm hy.2
    exact h.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) ha.le).trans_eq (by ring))
  refine ⟨?_,?_⟩
  · calc
      _ ≤ Q.U N*N*V*Q.m N*u^3 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (Q.U N*N*Q.m N/Q.ell^3)*(V*(h*B)^3) := by unfold u h; ring
      _ ≤ (N*p/tStar N)*(V*(h*B)^3) := mul_le_mul_of_nonneg_right hfact₁ (by positivity)
      _ = (p*h)*((N:ℝ)*V*B^3)*(h/aTh N) := by unfold aTh h; field_simp
      _ ≤ (p*h)*(K^6*p*(bStar' N+(bStar' N)^2))*(h/aTh N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVB (by positivity)) (by positivity)
      _ = K^6*(p*h)*(p*h/aTh N*(bStar' N+(bStar' N)^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow₁ (by positivity)).trans_eq (by ring)
  · calc
      _ ≤ Q.U N*N*V*Q.m N*(charge N*scH N/Q.ell^2)*u := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (Q.U N*N*Q.m N*(charge N*scH N/Q.ell^2))*V*u := by ring
      _ ≤ (p*h*Q.Qr N)*V*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfact₂ hV) hu
      _ = (p*h)*V*(Q.Qr N*u) := by ring
      _ ≤ (p*h)*V*(B/aTh N) := mul_le_mul_of_nonneg_left hfact₃ (by positivity)
      _ = (p*h)*(V*B/aTh N) := by ring
      _ ≤ (p*h)*(K^4*(p*charge N)*((aTh N)⁻¹+(aTh N)⁻¹^2)) := mul_le_mul_of_nonneg_left hVB' (by positivity)
      _ = K^4*(p*h)*(p*charge N*((aTh N)⁻¹+(aTh N)⁻¹^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow₂ (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
