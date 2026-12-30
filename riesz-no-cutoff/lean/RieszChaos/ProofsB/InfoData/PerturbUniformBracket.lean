module
public import RieszChaos.ProofsB.InfoData.PerturbWeightedTransport
public import CoulombCutoff.Infra.VP.Characteristics

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff

/-- A common physical bracket comparison on the whole symmetric
Picard window, using only the uniform force amplitude. No bound on
the parameter derivatives, Lipschitz constants, or rank is required. -/
theorem w1_uniform_inverse_bracket {T C : ℝ} (hT : 0≤T) (hC : 0≤C) :
    ∃ B : ℝ,1≤B ∧ ∀ (E : ℝ→Pos→Pos) (φ : ℝ→ℝ→Phase→Phase),
      (∀ t∈Icc (-T) T,∀ x,‖E t x‖≤C) →
      IsTimeDepFlow (vlasovField E) φ →
      ∀ t∈Icc (-T) T,∀ z,japaneseBracket z≤B*japaneseBracket (φ 0 t z) := by
  let D := 2+2*T+2*T*C+4*T^2*C
  have hD : 0≤D := by unfold D; positivity
  refine ⟨1+2*D,by linarith,?_⟩
  intro E φ hE hφ t ht z
  let y := φ 0 t z
  have hy : 1≤japaneseBracket y := (le_max_left _ _).trans (w1_jb_norm_comparison y).1
  have hy' : ‖y‖≤japaneseBracket y := (le_max_right _ _).trans (w1_jb_norm_comparison y).1
  have h0 : (0:ℝ)∈Icc (-T) T := ⟨by linarith,hT⟩
  have H := norm_le_vlasovRadius (γ:=fun r=>φ r t z) (g:=fun r=>E r (φ r t z).1)
    hT hC (fun r _=>hφ.deriv t z r) (fun r hr=>hE r hr _) h0 ht (le_rfl : ‖y‖≤‖y‖)
  rw [hφ.self] at H
  have hb : vlasovRadius T C ‖y‖≤D*japaneseBracket y := by
    unfold vlasovRadius D
    nlinarith [mul_le_mul_of_nonneg_left hy' (show 0≤2*T by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤2*T*C by positivity),
      mul_le_mul_of_nonneg_left hy (show 0≤4*T^2*C by positivity)]
  calc
    japaneseBracket z≤1+2*‖z‖ := (w1_jb_norm_comparison z).2
    _≤1+2*(D*japaneseBracket y) := by linarith [H.trans hb]
    _≤(1+2*D)*japaneseBracket y := by nlinarith

end RieszChaos.ProofsB
