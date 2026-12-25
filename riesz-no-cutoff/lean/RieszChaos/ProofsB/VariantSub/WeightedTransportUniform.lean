module
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport

/-! # Explicit uniform transport of an arbitrary decay weight -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem variant_weighted_transport_uniform {M j k : ℕ} (hj : j ≤ M)
    {g : Phase → ℝ} {ψ : Phase → Phase}
    (hg : ContDiff ℝ (M:ℕ∞) g) (hψ : ContDiff ℝ (M:ℕ∞) ψ)
    {D A C : ℝ} (hD : 1 ≤ D) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hgdec : ∀ i ≤ M,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ i g z‖ ≤ C)
    (hDb : ∀ z i,1 ≤ i → i ≤ M → ‖iteratedFDeriv ℝ i ψ z‖ ≤ D^i)
    (hcmp : ∀ z,japaneseBracket z ≤ A*japaneseBracket (ψ z)) (z : Phase) :
    japaneseBracket z^k*‖iteratedFDeriv ℝ j (g ∘ ψ) z‖ ≤ A^k*((j.factorial:ℝ)*C*D^j) := by
  have hb (i : ℕ) (hi : i ≤ M) (z : Phase) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ C/(japaneseBracket z)^k := by
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) k)).2
    rw [mul_comm]
    exact hgdec i hi z
  have hcomp := norm_iteratedFDeriv_comp_le hg (hψ) (by exact_mod_cast hj) z
    (C:=C/(japaneseBracket (ψ z))^k) (D:=D)
    (fun i hi=>hb i (hi.trans hj) _)
    (fun i hi1 hi=>hDb z i hi1 (hi.trans hj))
  have hW : japaneseBracket z^k ≤ A^k*(japaneseBracket (ψ z))^k := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos z).le (hcmp z) _
  calc
    _ ≤ japaneseBracket z^k*((j.factorial:ℝ)*(C/(japaneseBracket (ψ z))^k)*D^j) :=
      mul_le_mul_of_nonneg_left hcomp (pow_nonneg (japaneseBracket_pos z).le k)
    _ ≤ A^k*(japaneseBracket (ψ z))^k*((j.factorial:ℝ)*(C/(japaneseBracket (ψ z))^k)*D^j) :=
      mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg hC (pow_nonneg (japaneseBracket_pos (ψ z)).le k))) (pow_nonneg (by linarith) j))
    _ = _ := by field_simp [(japaneseBracket_pos (ψ z)).ne']


end RieszChaos.ProofsB
