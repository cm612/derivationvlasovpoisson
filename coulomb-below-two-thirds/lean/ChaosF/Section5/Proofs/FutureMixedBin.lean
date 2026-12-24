module
public import ChaosF.Section5.Proofs.FutureVelocityBins
public import ChaosF.Section5.Proofs.FutureOneHit

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

/-- On a relative-speed bin the future encounter forces a stronger
velocity-restricted visit, while the past matrix cap is inversely
proportional to the bin's lower speed. -/
theorem future_mixed_bin_dom {E : Env} {pad Cf cf t₀ h τ r v d q b : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hh : 0<h) (hτ : h≤τ) (hd : 0<d) (hq : 0≤q) (hr : 0<r) (hv : 0<v) (hb : 0<b)
    (hrd : 2*r≤d/h) (hrb : 2*r≤2*b) (hroom : (2*r)/(4*(4*b))≤τ)
    (hW : ∀ t∈Icc (-(2*τ)) (2*τ),t₀+t∈paddedWindow E.T pad)
    (hsmall₁ : max 1 Cf*(2*τ)≤1/64) (hsmall₂ : Cf*(h+τ)^2≤1/16)
    (hsmall₃ : Cf*τ^2≤1/16)
    (x y : Phase) (n : ℕ) (J : ℝ) (hJ : 0≤J)
    (hJcap : J≤futureOneKernel E t₀ τ r v false false x y)
    (hLo : b≤max (d/h) ‖x.2-y.2‖) (hHi : max (d/h) ‖x.2-y.2‖≤2*b) :
    J*(futureMatrixKernel E t₀ h d q x y)^n≤
      (16*q/(h*d^2*b))^n*futureOneKernel E t₀ (2*τ) (2*r) (4*b) false true x y := by
  by_cases hJ0 : J=0
  · rw [hJ0,zero_mul]
    unfold futureOneKernel
    split <;> positivity
  · have hJpos : 0<J := lt_of_le_of_ne hJ (Ne.symm hJ0)
    obtain ⟨s,hs,hHit,_⟩ := future_one_witness E t₀ τ r v (hh.le.trans hτ) hr hv false false x y (hJpos.trans_le hJcap)
    norm_num at hHit
    have hCf := hE.data.C_pos.le
    have hτ0 : 0≤τ := hh.le.trans hτ
    have hK : 0≤max 1 Cf := zero_le_one.trans (le_max_left _ _)
    have hsm : Cf*(h+τ)≤1/16 := by
      have hh := mul_le_mul (le_max_right (1:ℝ) Cf) (show h+τ≤2*τ by linarith) (by positivity) hK
      linarith
    have hsm' : Cf*τ≤1/16 := by nlinarith only [hsm,mul_nonneg hCf hh.le]
    have hW' (t : ℝ) (ht : t∈Icc (-h) τ) : t₀+t∈paddedWindow E.T pad := hW t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hB := future_matrix_hit_cap hE ht₀ hh hτ0 hd hq (by positivity : 0≤2*r) hrd hW' hsm hsmall₂ x y s hs hHit
    have hBcap : futureMatrixKernel E t₀ h d q x y≤16*q/(h*d^2*b) :=
      hB.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hLo (by positivity)))
    have hv' : ‖x.2-y.2‖≤2*b := (le_max_right _ _).trans hHi
    have hhvel := future_mixed_velocity hE ht₀ hτ0 (by positivity : 0≤2*r) (by positivity : 0<2*b) hrb
      (fun t ht=>hW t ⟨by linarith [ht.1],by linarith [ht.2]⟩) hsm' hsmall₃ x y s hs hHit hv' s hs
    have hvel : ‖(ref E.φ t₀ s x).2-(ref E.φ t₀ s y).2‖≤4*b := by linarith
    have hJ' : futureOneKernel E t₀ (2*τ) (2*r) (4*b) false true x y=1 :=
      future_one_hit hE ht₀ (by positivity) hW (hsmall₁.trans (by norm_num)) (by positivity) (by positivity)
        (by linarith) hs.1 (by linarith [hs.2,hroom]) false true x y
        (by simpa using hHit) (by simpa using hvel)
    have hJ1 : J≤1 := hJcap.trans (by unfold futureOneKernel; split <;> norm_num)
    have hBn : 0≤futureMatrixKernel E t₀ h d q x y := by
      unfold futureMatrixKernel
      exact mul_nonneg (div_nonneg hq hh.le) (integral_nonneg fun t=>(future_matrix_integrand_bounds E t₀ h d hd x y t).1)
    rw [hJ',mul_one]
    exact (mul_le_of_le_one_left (pow_nonneg hBn n) hJ1).trans (pow_le_pow_left₀ hBn hBcap n)
end ChaosF.Proofs
