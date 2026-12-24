module
public import ChaosF.Section5.Proofs.WeightedScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5

/-- Algebra of the shell denominator, including the short lag. -/
theorem weighted_piece_factor (N : ℕ) (hN : 2≤N) (Bs : ℕ→ℝ) (Q : Piece) (hQ : Q.Ok N Bs) :
    0<Q.U N/Q.ell ∧ Q.U N/Q.ell≤2*charge N*scTau N/Q.ar N^2 ∧
    0<Q.r ∧ 0<Q.ar N ∧ Q.r≤Q.ar N ∧ scRho N≤Q.ar N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have ha : 0<Q.ar N := hr.trans_le (le_max_left _ _)
  obtain ⟨_,_,hv,hvt⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  obtain ⟨_,hτ,_,hq,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have he : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  refine ⟨div_pos (by unfold Piece.U; positivity) he,?_,hr,ha,le_max_left _ _,le_max_right _ _⟩
  unfold Piece.U Piece.ell
  by_cases h : 1≤Q.r/Q.v
  · rw [min_eq_left h,div_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hQ.high hq.le
    nlinarith only [hh]
  · rw [min_eq_right (le_of_not_ge h)]
    have h' : charge N*Q.r/Q.ar N^2/(Q.r/Q.v)=charge N*Q.v/Q.ar N^2 := by field_simp
    rw [h']
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left (show Q.v≤2*scTau N by linarith) hq.le
    nlinarith only [hh]

/-- Four numerical power comparisons; a common negative exponent
has ample slack even at the largest fixed cutoff exponent. -/
theorem weighted_power_scales (N : ℕ) (hN : 2≤N) :
    let h := scH N
    let τ := scTau N
    let d := scd N
    let q := charge N
    let p := likelihoodScale N
    let ρ := scRho N
    let n : ℝ := N
    let X := p*h*n^(-1/30:ℝ)
    h*n^(1/4:ℝ)*τ^2≤X ∧ n^(1/4:ℝ)*q*τ/ρ≤X ∧
      h^2*(q/d^3)*(d/h)*Real.sqrt (τ*h)*τ/ρ≤X ∧
      h*p*(q/d^2)*(q*τ/ρ^2)≤X ∧ h*p*h*(q*τ/ρ^2)≤X := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hqeq : (N:ℝ)⁻¹=(N:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg hn.le,Real.rpow_one]
  dsimp only
  unfold scH scTau scd charge likelihoodScale scRho powScale
  simp only [hqeq,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

/-- The weighted row estimate for m≥1, and the full small-visit
estimate with the exact four physical scales, before log absorption. -/
theorem weighted_piece_scales (N : ℕ) (hN : 2≤N) (β : ℝ) (hβ : BetaRange β)
    (Bs : ℕ→ℝ) (Q : Piece) (hQ : Q.Ok N Bs) :
    let h := scH N
    let p := likelihoodScale N
    let m := Q.m N
    let W := Q.U N/Q.ell
    let U := h*CPlus (coreRadius β N) h (scd N) N
    let R := h*(CPlus (coreRadius β N) h (scd N) N+S4.aStep N)*m+S4.aStep N*Q.r+
      h^2*(charge N/scd N^3)*(scd N/h)*Real.sqrt ((N:ℝ)*m*h)+
      h*p*(charge N/scd N^2+h)
    (1≤m → W*(1+m)*U≤28*(p*h*(N:ℝ)^(-1/30:ℝ))) ∧
      W*R≤44*(p*h*(N:ℝ)^(-1/30:ℝ)) := by
  intro h p m W U R
  obtain ⟨hW,hWb,hr,ha,hra,hρa⟩ := weighted_piece_factor N hN Bs Q hQ
  obtain ⟨hC,hA⟩ := weighted_coeff_scales N hN β hβ
  obtain ⟨h1,h2',h3,h4,h5⟩ := weighted_power_scales N hN
  obtain ⟨hh,hτ,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hm : 0≤m := by unfold m Piece.m; positivity
  have hA0 : 0≤S4.aStep N := zero_le_one.trans (future_aStep_lower N hN).1
  obtain ⟨hU,_,_,_,_⟩ := future_scale_nonneg N hN (coreRadius β N) Q.r hr.le
  have hC0 : 0≤CPlus (coreRadius β N) h (scd N) N :=
    nonneg_of_mul_nonneg_right hU hh
  have hρsq : scRho N^2≤Q.ar N^2 := by gcongr
  have hrdiv : Q.r/Q.ar N^2≤1/scRho N := by
    apply (div_le_div_iff₀ (by positivity : 0<Q.ar N^2) hρ).mpr
    simpa only [one_mul] using (mul_le_mul hra hρa hρ.le ha.le).trans_eq (by ring)
  have hWm : W*m≤2*scTau N^2 := by
    calc
      _ ≤ (2*charge N*scTau N/Q.ar N^2)*m := mul_le_mul_of_nonneg_right hWb hm
      _ = 2*scTau N^2*(Q.r^2/Q.ar N^2) := by unfold m Piece.m charge; field_simp
      _ ≤ 2*scTau N^2*1 := by
        gcongr
        exact (div_le_one (by positivity : 0<Q.ar N^2)).mpr (by gcongr)
      _ = _ := by ring
  constructor
  · intro hm1
    have hW1 : W*(1+m)≤4*scTau N^2 := by
      have he := mul_le_mul_of_nonneg_left hm1 hW.le
      nlinarith only [he,hWm]
    have he : W*(1+m)*U≤(4*scTau N^2)*(h*(7*(N:ℝ)^(1/8:ℝ))) :=
      mul_le_mul hW1 (mul_le_mul_of_nonneg_left hC hh.le) hU (by positivity)
    have hpow : (N:ℝ)^(1/8:ℝ)≤(N:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega)) (by norm_num)
    refine he.trans ?_
    calc
      _ ≤ (4*scTau N^2)*(h*(7*(N:ℝ)^(1/4:ℝ))) := by gcongr
      _ = 28*(h*(N:ℝ)^(1/4:ℝ)*scTau N^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
  · have hx : 0≤h^2*(charge N/scd N^3)*(scd N/h) := by positivity
    have hWq : W≤2*charge N*scTau N/scRho N^2 := hWb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hρsq)
    have hC' : CPlus (coreRadius β N) h (scd N) N+S4.aStep N≤13*(N:ℝ)^(1/4:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (show 1≤(N:ℝ) by exact_mod_cast (show 1≤N by omega)) (by norm_num : (1/8:ℝ)≤1/4)) (by norm_num : (0:ℝ)≤7)
      nlinarith only [hC,hA,hh]
    have hterm₁ : W*(h*(CPlus (coreRadius β N) h (scd N) N+S4.aStep N)*m)≤26*(p*h*(N:ℝ)^(-1/30:ℝ)) := by
      calc
        _ = (W*m)*(h*(CPlus (coreRadius β N) h (scd N) N+S4.aStep N)) := by ring
        _ ≤ (2*scTau N^2)*(h*(13*(N:ℝ)^(1/4:ℝ))) :=
          mul_le_mul hWm (mul_le_mul_of_nonneg_left hC' hh.le) (mul_nonneg hh.le (add_nonneg hC0 hA0)) (by positivity)
        _ = 26*(h*(N:ℝ)^(1/4:ℝ)*scTau N^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hterm₂ : W*(S4.aStep N*Q.r)≤12*(p*h*(N:ℝ)^(-1/30:ℝ)) := by
      calc
        _ ≤ (2*charge N*scTau N/Q.ar N^2)*(S4.aStep N*Q.r) := mul_le_mul_of_nonneg_right hWb (mul_nonneg hA0 hr.le)
        _ = 2*charge N*scTau N*S4.aStep N*(Q.r/Q.ar N^2) := by ring
        _ ≤ 2*charge N*scTau N*(6*(N:ℝ)^(1/4:ℝ))*(1/scRho N) := by gcongr
        _ = 12*((N:ℝ)^(1/4:ℝ)*charge N*scTau N/scRho N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2' (by norm_num)
    have hsqrt : Real.sqrt ((N:ℝ)*m*h)=(N:ℝ)*Q.r*Real.sqrt (scTau N*h) := by
      rw [show (N:ℝ)*m*h=((N:ℝ)*Q.r)^2*(scTau N*h) by unfold m Piece.m; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤(N:ℝ)*Q.r)]
    have hterm₃ : W*(h^2*(charge N/scd N^3)*(scd N/h)*Real.sqrt ((N:ℝ)*m*h))≤2*(p*h*(N:ℝ)^(-1/30:ℝ)) := by
      rw [hsqrt]
      calc
        _ ≤ (2*charge N*scTau N/Q.ar N^2)*(h^2*(charge N/scd N^3)*(scd N/h)*((N:ℝ)*Q.r*Real.sqrt (scTau N*h))) := mul_le_mul_of_nonneg_right hWb (by positivity)
        _ = 2*(h^2*(charge N/scd N^3)*(scd N/h)*Real.sqrt (scTau N*h)*scTau N)*(Q.r/Q.ar N^2) := by
          -- Cancel charge N times N without changing the other charge.
          unfold charge
          field_simp
          <;> ring
        _ ≤ 2*(h^2*(charge N/scd N^3)*(scd N/h)*Real.sqrt (scTau N*h)*scTau N)*(1/scRho N) := by gcongr
        _ = 2*(h^2*(charge N/scd N^3)*(scd N/h)*Real.sqrt (scTau N*h)*scTau N/scRho N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hterm₄ : W*(h*p*(charge N/scd N^2+h))≤4*(p*h*(N:ℝ)^(-1/30:ℝ)) := by
      calc
        _ ≤ (2*charge N*scTau N/scRho N^2)*(h*p*(charge N/scd N^2+h)) := mul_le_mul_of_nonneg_right hWq (by positivity)
        _ = 2*(h*p*(charge N/scd N^2)*(charge N*scTau N/scRho N^2)+h*p*h*(charge N*scTau N/scRho N^2)) := by ring
        _ ≤ _ := by linarith only [h4,h5]
    unfold R
    simp only [mul_add]
    linarith only [hterm₁,hterm₂,hterm₃,hterm₄]

end ChaosF.Proofs
