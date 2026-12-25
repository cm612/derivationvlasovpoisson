module
public import ChaosF.Section6.Proofs.CurrentSignedScaleCore

@[expose] public section
namespace ChaosF.Proofs

/-- Normalize the encounter geometry at the current radius, with the
exact step-height exponent. The exceptional ball cost keeps pB, while
the total mass is of order Nh up to logarithms. -/
theorem current_geometry_scales (N : ℕ) (hN : 2≤N) (K Cf M A : ℝ)
    (hK : 0≤K) (hCf : 0≤Cf) (hM : 0≤M) (hA : 0≤A) (m n : ℕ)
    (hn : (n:ℝ)≤A*likelihoodScale N) :
    let R := scRf N
    let h := scH N
    let q := charge N
    let p := likelihoodScale N
    let Bq := q/R^2
    let r := 7*R
    let A₀ := 16*K*M*(r^3+h*r^2*(logScale N^2+Cf*h))
    let W := 2*Real.exp 1*((N:ℝ)^2*A₀)*(1+64*K*M)+4*(n:ℝ)*m
    let B := (4*(n:ℝ)+1)*m
    W*Bq≤(2*Real.exp 1*16*K*M*(343+49*(1+Cf))*(1+64*K*M)
      +4*A*m)*(logScale N)^2*((N:ℝ)*h) ∧
    B*Bq≤(4*A+1)*m*p*Bq := by
  intro R h q p Bq r A₀ W B
  have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hR : 0<R := Real.rpow_pos_of_pos hn₀ _
  have hh : 0<h := Real.rpow_pos_of_pos hn₀ _
  have hRh : R≤h := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hh1 : h≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hL := RepulsiveChaos.StepRest.step_logScale_one_le hN
  have hL₂ : 1≤logScale N^2 := one_le_pow₀ hL
  have hp : 1≤p := Real.one_le_rpow hn₁ (by norm_num [likelihoodScale,eta])
  have hq : 0≤q := by unfold q charge; positivity
  have hBq : 0≤Bq := by unfold Bq; positivity
  have h₁ : r^3≤343*h*R^2 := by
    unfold r
    nlinarith only [mul_le_mul_of_nonneg_right hRh (sq_nonneg R)]
  have h₂ : logScale N^2+Cf*h≤(1+Cf)*logScale N^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh1 hCf,mul_le_mul_of_nonneg_left hL₂ hCf]
  have hA₀ : A₀≤16*K*M*(343+49*(1+Cf))*h*R^2*logScale N^2 := by
    have h3 := mul_le_mul_of_nonneg_left h₂ (show 0≤h*r^2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hL₂ (show 0≤343*h*R^2 by positivity)
    unfold A₀
    apply (mul_le_mul_of_nonneg_left (add_le_add h₁ h3) (by positivity : 0≤16*K*M)).trans
    have h5 : 343*h*R^2+h*r^2*((1+Cf)*logScale N^2)≤(343+49*(1+Cf))*h*R^2*logScale N^2 := by
      unfold r at *
      nlinarith only [h4]
    exact (mul_le_mul_of_nonneg_left h5 (by positivity : 0≤16*K*M)).trans_eq (by ring)
  have hpB : p*Bq≤(N:ℝ)*h := by
    have hLhs : p*Bq=(N:ℝ)^(0.104153:ℝ) := by
      unfold p Bq q R scRf powScale charge
      rw [←Real.rpow_neg_one]
      simp only [←Real.rpow_natCast,←Real.rpow_mul hn₀.le,←Real.rpow_sub hn₀,←Real.rpow_add hn₀]
      norm_num [likelihoodScale,eta]
      rw [←Real.rpow_add hn₀]
      norm_num
    have hRhs : (N:ℝ)*h=(N:ℝ)^(0.739120:ℝ) := by
      unfold h scH powScale
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hn₀]
      norm_num [eta]
    rw [hLhs,hRhs]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hNq : (N:ℝ)*q=1 := mul_inv_cancel₀ hn₀.ne'
  have hfirst : (N:ℝ)^2*A₀*Bq≤16*K*M*(343+49*(1+Cf))*logScale N^2*((N:ℝ)*h) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ (sq_nonneg (N:ℝ))) hBq).trans_eq ?_
    unfold Bq
    rw [show (N:ℝ)^2*(16*K*M*(343+49*(1+Cf))*h*R^2*logScale N^2)*(q/R^2)=
      (16*K*M*(343+49*(1+Cf))*logScale N^2*((N:ℝ)*h))*((N:ℝ)*q) by field_simp [hR.ne'] <;> ring,hNq,mul_one]
  have hsecond : 4*(n:ℝ)*m*Bq≤4*A*m*logScale N^2*((N:ℝ)*h) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : 0≤(4:ℝ))) (by positivity : 0≤(m:ℝ))) hBq
    have h2 := mul_le_mul_of_nonneg_left hpB (show 0≤4*A*(m:ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hL₂ (show 0≤4*A*(m:ℝ)*((N:ℝ)*h) by positivity)
    nlinarith only [h1,h2,h3]
  refine ⟨?_,?_⟩
  · have h3 := mul_le_mul_of_nonneg_left hfirst (show 0≤2*Real.exp 1*(1+64*K*M) by positivity)
    unfold W
    nlinarith only [h3,hsecond]
  · have h3 : 4*(n:ℝ)+1≤(4*A+1)*p := by nlinarith only [hn,hp]
    unfold B
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity : 0≤(m:ℝ))) hBq).trans_eq (by ring)

end ChaosF.Proofs
