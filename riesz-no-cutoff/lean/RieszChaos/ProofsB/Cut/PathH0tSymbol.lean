module

public import RieszChaos.ProofsB.Cut.PathH0tKernel
public import RieszChaos.ProofsB.Cut.MovingOrdinary
public import RieszChaos.Proofs.RegKernelVelocity

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

private theorem cut_path_bracket_le (z : Phase) : japaneseBracket z ≤ 2*(1+‖z‖) := by
  rw [← sq_le_sq₀ (japaneseBracket_pos z).le (by positivity),japaneseBracket_sq]
  have hx : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hy : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  change 1 + (‖z.1‖^2 + ‖z.2‖^2) ≤ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2, norm_nonneg z, sq_nonneg ‖z‖]

theorem cut_path_score_jet_polynomial (D : CutTrial) {N : ℕ}
    (ha : UniformPolynomialSymbolBounds D.T (D.a N)) :
    cut_path_score_jet_at D N := by
  obtain ⟨k₀,C₀,hC₀,H₀⟩ := ha.bound 0
  obtain ⟨k₁,C₁,hC₁,H₁⟩ := ha.bound 1
  let k := max k₀ k₁
  let C := C₀*(2:ℝ)^k₀ + C₁*(2:ℝ)^k₁
  refine ⟨k,C,by positivity,fun t ht z => ?_⟩
  have hW : 1 ≤ 1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h (m : ℕ) (hm : m ≤ k) :
      japaneseBracket z ^ m ≤ (2:ℝ)^m * (1+‖z‖)^k := by
    refine (pow_le_pow_left₀ (japaneseBracket_pos z).le (cut_path_bracket_le z) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hm) (by positivity)
  have h₀ (z) := H₀ t ht z
  have h₁ (z) := H₁ t ht z
  simp only [norm_iteratedFDeriv_zero] at h₀
  simp only [norm_iteratedFDeriv_one] at h₁
  exact ⟨(h₀ z).trans ((mul_le_mul_of_nonneg_left (h k₀ (le_max_left ..)) hC₀).trans
    (by unfold C; rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity))),
    (h₁ z).trans ((mul_le_mul_of_nonneg_left (h k₁ (le_max_right ..)) hC₁).trans
      (by unfold C; rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left (by positivity)))⟩

theorem cut_path_score_jet_ordinary (D : CutTrial) (hD : cut_forest_ordinary D) (N : ℕ) :
    cut_path_score_jet_at D N := by
  rcases hD with hD|⟨_,_,a,ha,he⟩
  · obtain ⟨B,hB,HB⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
    obtain ⟨L,hL,HL⟩ := hD.1.toBaseProfile.score_boundedLipschitz.lipschitz
    refine ⟨0,B+2*L,by positivity,fun t ht z => ?_⟩
    rw [hD.2.2 N,pow_zero,mul_one]
    exact ⟨(HB t ht z).trans (le_add_of_nonneg_right (by positivity)),
      (RieszChaos.Proofs.rk_velocityScore_fderiv_bound (HL t ht) hL z).trans
        (le_add_of_nonneg_left hB)⟩
  · exact cut_path_score_jet_polynomial D (by rw [he N]; exact ha)

/-- A fixed-N uniform score/Lipschitz estimate gives the kernel input
with polynomial degree zero. -/
theorem cut_path_score_jet_uniform (D : CutTrial) {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C) ∧ (∀ z w, ‖D.a N t z-D.a N t w‖ ≤ C*‖z-w‖)) :
    cut_path_score_jet_at D N := by
  refine ⟨0,C,hC,fun t ht z => ?_⟩
  rw [pow_zero,mul_one]
  have hLip : LipschitzWith ⟨C,hC⟩ (D.a N t) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      change dist (D.a N t z) (D.a N t w) ≤ C*dist z w
      simpa only [dist_eq_norm] using (h t ht).2 z w
  exact ⟨(h t ht).1 z,norm_fderiv_le_of_lipschitz ℝ hLip⟩

end RieszChaos.ProofsB
