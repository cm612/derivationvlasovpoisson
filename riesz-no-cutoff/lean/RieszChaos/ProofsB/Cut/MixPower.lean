module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.MixScoreBasic

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

/-- First and second derivative ratios with half the permitted loss give
the full score and score Lipschitz estimates. -/
theorem cut_mix_score_of_power_deriv (D : CutTrial)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 ≤ A)
    (H : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 2 (D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      (∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C*(N:ℝ)^ε) ∧
      (∀ z w, ‖D.a N t z - D.a N t w‖ ≤ C*(N:ℝ)^ε * ‖z-w‖) := by
  refine ⟨A+A^2,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro t ht
  obtain ⟨hcd,hpos,hd₁,hd₂⟩ := H t ht
  let H := (N:ℝ)^(ε/2)
  have hH : 0 ≤ H := by positivity
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hn₁
  have hH₂ : H^2 = (N:ℝ)^ε := by
    unfold H
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    norm_num
  have hH₁ : 1 ≤ H := Real.one_le_rpow hn₁ (by positivity)
  have hHle : H ≤ (N:ℝ)^ε := by
    rw [← hH₂]
    nlinarith [mul_nonneg hH (sub_nonneg.mpr hH₁)]
  obtain ⟨hv,hl⟩ := cut_mix_score_from_ratios hcd hpos (mul_nonneg hA hH) hd₁ hd₂
  have hc : A*H+(A*H)^2 ≤ (A+A^2)*(N:ℝ)^ε := by
    rw [mul_pow,hH₂,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hHle hA) le_rfl
  refine ⟨fun z => ?_,fun z w => ?_⟩
  · rw [ha N]
    exact (hv z).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans hc)
  · rw [ha N]
    exact (hl z w).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem cut_mix_phase_of_norm {f : Phase → Pos} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z w, ‖f z - f w‖ ≤ C*‖z-w‖) (z w : Phase) :
    ‖f z - f w‖ ≤ C*phaseDist z w := by
  exact (h z w).trans
    (mul_le_mul_of_nonneg_left (RieszChaos.Proofs.rk_norm_le_phaseNorm (z-w)).1 hC)

/-- The sup and Lipschitz bounds of a symbol family with small jets. -/
theorem cut_mix_phase_growth_small {T : ℝ} {a : ℕ → ℝ → Phase → Pos} (ha : CutSmallSymbol T a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T,
      (∀ z, ‖a N t z‖ ≤ C*(N:ℝ)^ε) ∧ ∀ z w, ‖a N t z - a N t w‖ ≤ C*(N:ℝ)^ε*‖z-w‖ := by
  obtain ⟨C,hC,H⟩ := ha.jets 1 hε
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  intro t ht
  obtain ⟨hc,hj⟩ := H N hN t ht
  refine ⟨fun z => by simpa only [norm_iteratedFDeriv_zero] using hj 0 (by omega) z,fun z w => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
    (fun x _ => (hc.differentiable (by simp)).differentiableAt)
    (fun x _ => by simpa only [norm_iteratedFDeriv_one] using hj 1 le_rfl x)
    convex_univ (mem_univ w) (mem_univ z)

end RieszChaos.ProofsB
