module

public import RieszChaos.ProofsB.Mid.MidRawVelocityDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Fixed-cutoff global derivative bound, used only to justify
parameter differentiation. Sharp estimates themselves use localized
weights rather than this supremum. -/
theorem mid_raw_derivative_uniform {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ x v : Pos,∀ p : Phase,
      ‖fderiv ℝ (fun w : Pos=>rawKernel α χ B c ν Φ (s+u) s (x,w) p) v‖≤
        C*(c^(-(1+α))+ν⁻¹*c^(-α)) := by
  obtain ⟨C,hC,H⟩ := mid_raw_velocity_derivative_left hα hbase hframe hχ
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 ht c B ν hc hcB hν x v p
  have H' := H s hs u hu hu1 ht c B ν hc hcB hν x v p
  dsimp only at H'
  refine H'.trans ?_
  let Y := ‖relPos Φ (s+u) s (x,v) p‖
  let W := ‖relVel Φ (s+u) s (x,v) p‖
  change (if c≤Y ∧ Y≤2*B then C*u*Y^(-(1+α)) else 0)+
      (if c≤Y ∧ Y≤2*B ∧ ν≤W ∧ W≤2*ν then C/ν*Y^(-α) else 0)≤_
  rw [mul_add]
  apply add_le_add
  · split_ifs with h
    · have hC' : C*u≤C := mul_le_of_le_one_right hC hu1
      exact mul_le_mul hC' (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith)) (by positivity) hC
    · positivity
  · split_ifs with h
    · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith)) (by positivity : 0≤C/ν)).trans_eq ?_
      ring
    · positivity

end RieszChaos.ProofsB
