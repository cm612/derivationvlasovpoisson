module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardReg

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff
namespace VariantJointPicard

theorem uniform_zero_bound {J : ℕ} {T R K A : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ B : ℝ,0 ≤ B ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s) n,
      P.DensityBound n 0 (fun _=>B) := by
  obtain ⟨B,hB,hbr⟩ := w1_uniform_inverse_bracket hT hR
  refine ⟨B^10*A,mul_nonneg (pow_nonneg (by linarith) _) hA,?_⟩
  intro ell s P n
  cases n with
  | zero =>
    intro t q hq
    exact (P.initial_bound 0 (by norm_num) t q hq).trans (le_mul_of_one_le_left P.A_nonneg (one_le_pow₀ hB))
  | succ n =>
    intro t q hq
    rw [norm_iteratedFDeriv_zero,density,P.next n q.1 hq t q.2]
    let y := P.path n 0 (clampLE T t) q
    have hbr' : japaneseBracket q.2 ≤ B*japaneseBracket y.2 :=
      hbr (variantRieszField P.alpha P.rho P.cutoff (P.f n q.1)) (P.φ n q.1)
        (fun r _ x=>P.amplitude n q.1 hq r x) (P.flow n q.1 hq)
        (clampLE T t) (P.clamp_mem t) q.2
    have hweight : japaneseBracket q.2^10 ≤ B^10*japaneseBracket y.2^10 := by
      rw [←mul_pow]; exact pow_le_pow_left₀ (japaneseBracket_pos _).le hbr' _
    have hinit := P.datum_bound 0 (by norm_num) y ⟨hq,mem_univ _⟩
    rw [norm_iteratedFDeriv_zero] at hinit
    change japaneseBracket q.2^10*‖P.datum y‖ ≤ _
    calc
      _ ≤ (B^10*japaneseBracket y.2^10)*‖P.datum y‖ := mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
      _=B^10*(japaneseBracket y.2^10*‖P.datum y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinit (by positivity)

end VariantJointPicard
end RieszChaos.ProofsB
