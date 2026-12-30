module
public import RieszChaos.ProofsB.Mid.MidRawCertificate
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
/-- Turn a genuine physical second-moment estimate into its standard
real L2 norm, without unfolding the physical kernel. -/
theorem mid_raw_L2_of_sq {N : ℕ} (f : ℝ→Phase→ℝ) (s : ℝ) (V : Config N→ℝ)
    {C : ℝ} (hC : 0 ≤ C) (H : ∫ X,V X^2 ∂(productLaw f s N) ≤ C^2) :
    midRawL2 f s V ≤ C :=
  (Real.sqrt_le_sqrt H).trans_eq (Real.sqrt_sq hC)
end RieszChaos.ProofsB
