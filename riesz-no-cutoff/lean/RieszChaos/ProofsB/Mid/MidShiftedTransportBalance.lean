module
public import RieszChaos.ProofsB.Mid.MidRawCorrectionTransport
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
/-- Algebraic cancellation in the true shifted transport derivative.
Free drift of A is U-R; its discrepancy derivative is DA. The force R
disappears from the translated g difference, exactly as in TeX. -/
theorem mid_shifted_transport_balance (a Fp F : ℝ)
    (gx g gp gt gtp : Pos→L[ℝ]ℝ) (t U R DA Δi Δj : Pos) :
    Fp-F-gx t+gp (Δi+a•(U-R+DA))+gtp Δj-g Δi-gt Δj+a*g R =
    Fp-F-gx t+a*gp (U+DA)+(gp-g) (Δi-a•R)+(gtp-gt) Δj := by
  have h₁ (w : Pos) : (gp-g) w=gp w-g w := rfl
  have h₂ (w : Pos) : (gtp-gt) w=gtp w-gt w := rfl
  simp_rw [h₁,h₂]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  change Fp-F-gx t+(gp Δi+a*(gp U-gp R+gp DA))+gtp Δj-g Δi-gt Δj+a*g R =
    Fp-F-gx t+a*(gp U+gp DA)+((gp Δi-a*gp R)-(g Δi-a*g R))+(gtp Δj-gt Δj)
  ring
end RieszChaos.ProofsB
