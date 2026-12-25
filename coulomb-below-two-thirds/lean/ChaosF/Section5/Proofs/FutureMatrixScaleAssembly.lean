module
public import ChaosF.Section5.Proofs.FutureStepScales

@[expose] public section
namespace ChaosF.Proofs

/-- With the conditional mixed moment scales the two full tuple
means fit Nm B₀², up to the common logarithmic constant K. -/
theorem future_matrix_expect_scales (N : ℕ) (hN : 1≤N) (K m B₀ j₀ b₁ b₂ m₁ m₂ : ℝ)
    (hK : 1≤K) (hm : 0≤m) (hB₀ : 1≤B₀)
    (hj₀ : 0≤j₀ ∧ j₀≤K*m/N) (hb₁ : 0≤b₁ ∧ b₁≤K/N)
    (hb₂ : 0≤b₂ ∧ b₂≤K*B₀/N) (hm₁ : 0≤m₁ ∧ m₁≤K*m*B₀/N)
    (hm₂ : 0≤m₂ ∧ m₂≤K*m*B₀^2/N) :
    (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(2*(m₁*b₁)+j₀*b₂)+(N:ℝ)^2*m₂≤5*K^3*(N*m)*B₀^2 ∧
    (N:ℝ)^4*(j₀*b₁^2)+(N:ℝ)^3*(m₁*b₁+2*(j₀*b₂))+(N:ℝ)^2*m₂≤5*K^3*(N*m)*B₀^2 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hK0 : 0≤K := zero_le_one.trans hK
  have hB0 : 0≤B₀ := zero_le_one.trans hB₀
  have hA : (N:ℝ)^4*(j₀*b₁^2)≤K^3*(N*m) := by
    calc
      _ ≤ (N:ℝ)^4*(K*m/N*(K/N)^2) := mul_le_mul_of_nonneg_left (mul_le_mul hj₀.2 (pow_le_pow_left₀ hb₁.1 hb₁.2 2) (sq_nonneg _) (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hB : (N:ℝ)^3*(m₁*b₁)≤K^2*(N*m)*B₀ := by
    calc
      _ ≤ (N:ℝ)^3*(K*m*B₀/N*(K/N)) := mul_le_mul_of_nonneg_left (mul_le_mul hm₁.2 hb₁.2 hb₁.1 (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hC : (N:ℝ)^3*(j₀*b₂)≤K^2*(N*m)*B₀ := by
    calc
      _ ≤ (N:ℝ)^3*(K*m/N*(K*B₀/N)) := mul_le_mul_of_nonneg_left (mul_le_mul hj₀.2 hb₂.2 hb₂.1 (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hD : (N:ℝ)^2*m₂≤K*(N*m)*B₀^2 := by
    calc
      _ ≤ (N:ℝ)^2*(K*m*B₀^2/N) := mul_le_mul_of_nonneg_left hm₂.2 (by positivity)
      _ = _ := by field_simp
  have h₁ : K^3*(N*m)≤K^3*(N*m)*B₀^2 := by
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB₀)
  have h₂ : K^2*(N*m)*B₀≤K^3*(N*m)*B₀^2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num : 2≤3)) (by positivity))
      (le_self_pow₀ hB₀ (by norm_num : 2≠0)) hB0 (by positivity)
  have h₃ : K*(N*m)*B₀^2≤K^3*(N*m)*B₀^2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num : 3≠0)) (by positivity)) (sq_nonneg _)
  constructor <;> nlinarith only [hA.trans h₁,hB.trans h₂,hC.trans h₂,hD.trans h₃]

/-- The square root of the matrix energy separates into the two
expected contributions, with the p-term absorbed by the permitted
omitted-source error. -/
theorem future_matrix_cs_scale (N : ℕ) (hN : 2≤N) (m C : ℝ) (hm : 0≤m) (hC : 0≤C) :
    let h := scH N
    let d := scd N
    let p := likelihoodScale N
    let q := charge N
    let B₀ := q/(h*d^2)
    let Bstar := q/d^3
    h^2*Real.sqrt (C*((N:ℝ)*m*B₀^2+p*Bstar^2))*Real.sqrt h≤
      Real.sqrt C*(h^2*Bstar*(d/h)*Real.sqrt ((N:ℝ)*m*h)+h*p*(q/d^2)) := by
  dsimp only
  let h := scH N
  let d := scd N
  let p := likelihoodScale N
  let q := charge N
  let B₀ := q/(h*d^2)
  let Bstar := q/d^3
  change h^2*Real.sqrt (C*((N:ℝ)*m*B₀^2+p*Bstar^2))*Real.sqrt h≤_
  obtain ⟨hh,_,hd,hq,hp,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hB₀ : 0≤B₀ := by unfold B₀ h d q; positivity
  have hBstar : 0≤Bstar := by unfold Bstar d q; positivity
  have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hS₁ : 0≤(N:ℝ)*m*B₀^2 := by positivity
  have hS₂ : 0≤p*Bstar^2 := by positivity
  have hsqrt : Real.sqrt ((N:ℝ)*m*B₀^2+p*Bstar^2)≤Real.sqrt ((N:ℝ)*m*B₀^2)+Real.sqrt (p*Bstar^2) := by
    apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num : 2≠0)).mp
    rw [Real.sq_sqrt (add_nonneg hS₁ hS₂)]
    nlinarith [Real.sq_sqrt hS₁,Real.sq_sqrt hS₂,Real.sqrt_nonneg ((N:ℝ)*m*B₀^2),Real.sqrt_nonneg (p*Bstar^2),
      mul_nonneg (Real.sqrt_nonneg ((N:ℝ)*m*B₀^2)) (Real.sqrt_nonneg (p*Bstar^2))]
  rw [Real.sqrt_mul hC]
  have hh0 : 0≤h := hh.le
  calc
    _ ≤ h^2*(Real.sqrt C*(Real.sqrt ((N:ℝ)*m*B₀^2)+Real.sqrt (p*Bstar^2)))*Real.sqrt h := by gcongr
    _ = Real.sqrt C*(h^2*B₀*Real.sqrt ((N:ℝ)*m*h)+h^2*Real.sqrt h*Bstar*Real.sqrt p) := by
      rw [Real.sqrt_mul (mul_nonneg hn hm),Real.sqrt_sq hB₀,Real.sqrt_mul hp.le,Real.sqrt_sq hBstar,
        Real.sqrt_mul (mul_nonneg hn hm)]
      ring
    _ ≤ _ := by
      have he : B₀=Bstar*(d/h) := by unfold B₀ Bstar; field_simp
      rw [he]
      have ha : h^2*Real.sqrt h*Bstar*Real.sqrt p≤h*p*(q/d^2) := future_step_exterior_absorb N hN
      have hb := mul_le_mul_of_nonneg_left (add_le_add_right ha (h^2*(Bstar*(d/h))*Real.sqrt ((N:ℝ)*m*h))) (Real.sqrt_nonneg C)
      exact hb.trans_eq (by unfold h Bstar d q p; ring)
end ChaosF.Proofs
