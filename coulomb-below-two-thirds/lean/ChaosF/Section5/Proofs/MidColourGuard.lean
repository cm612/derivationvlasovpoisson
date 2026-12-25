module
public import ChaosF.Section5.Proofs.MidColourMargin

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- One fixed array and one retained list give a common colour
catalogue, with the square-sum and per-row bounds required for both
conditional tests. This uses no random-selection measurability and no
colour-dependent omission of receiving labels. -/
theorem mid_colour_class_guard {N : ℕ} (A : Fin N→Fin N→Phase×ℝ)
    (S : Finset (Fin N)) (K b h L : ℝ) (hK : 1≤K) (hb : 0≤b)
    (hh : 0≤h) (hL : 0≤L)
    (hfull : ∀ i∈S,‖∑ k,A i k‖≤K*b)
    (hfullSq : ∑ i∈S,‖∑ k,A i k‖^2≤K*h)
    (hrowSq : ∀ i∈S,∑ k,‖A i k‖^2≤K*b^2)
    (hTotSq : ∑ i∈S,∑ k,‖A i k‖^2≤K*h) :
    ∃ B : Finset (Fin N→Bool), (B.card:ℝ)≤7*(S.card:ℝ)*((2:ℝ)^N*(2*Real.exp (2-L))) ∧
      ∀ c∉B,(∀ i∈S,‖midColourSum A c i‖≤K*(1+L)*b) ∧
        ∑ i∈S,‖midColourSum A c i‖^2≤2*K*(1+L^2)*h := by
  let σ := fun i=>Real.sqrt (∑ k,‖A i k‖^2)
  have hσ (i : Fin N) : 0≤σ i := Real.sqrt_nonneg _
  have hσsq (i : Fin N) : (σ i)^2=∑ k,‖A i k‖^2 := Real.sq_sqrt (sum_nonneg fun k _=>sq_nonneg _)
  obtain ⟨B,hB,hBgood⟩ := mid_colour_good A S σ L hL (fun i _=>hσ i) (fun i _=>le_of_eq (hσsq i).symm)
  refine ⟨B,hB,?_⟩
  intro c hc
  have hK0 := zero_le_one.trans hK
  have hK2 : K≤K^2 := by nlinarith only [mul_le_mul_of_nonneg_right hK hK0]
  have hσb (i : Fin N) (hi : i∈S) : σ i≤K*b := by
    have h := (hrowSq i hi).trans (mul_le_mul_of_nonneg_right hK2 (sq_nonneg b))
    rw [←hσsq i] at h
    nlinarith only [h,hσ i,mul_nonneg hK0 hb]
  constructor
  · intro i hi
    have hx := hBgood c hc i hi
    have h := mul_le_mul_of_nonneg_left (hσb i hi) hL
    linarith only [hx,hfull i hi,h,mul_nonneg hK0 hb]
  · have hσSum : ∑ i∈S,(σ i)^2≤K*h := by simpa only [hσsq] using hTotSq
    have hpt (i : Fin N) (hi : i∈S) :
        ‖midColourSum A c i‖^2≤2*‖∑ k,A i k‖^2+2*L^2*(σ i)^2 := by
      have h := hBgood c hc i hi
      have h' : ‖midColourSum A c i‖≤‖∑ k,A i k‖+L*σ i := by linarith only [h,norm_nonneg (∑ k,A i k)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h' 2
      nlinarith only [hsq,sq_nonneg (‖∑ k,A i k‖-L*σ i)]
    have hs := sum_le_sum hpt
    simp_rw [sum_add_distrib,←mul_sum] at hs
    have hterm := mul_le_mul_of_nonneg_left hσSum (show 0≤2*L^2 by positivity)
    nlinarith only [hs,hfullSq,hterm]

end ChaosF.Proofs
