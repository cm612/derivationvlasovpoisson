module

public import RieszChaos.ProofsB.Cut.OuterMixScore
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixJetMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 680000 in
theorem cut_outer_mix_score_bounds (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ t ∈ profileTimeInterval D.T, ∀ r : ℝ, 0 < r → r ≤ 1 →
      let a := cut_outer_soft_score (r^40) (D.F N) t
      ContDiff ℝ 1 a ∧ ∀ z, ‖a z‖ ≤ C*r^(-ε) ∧ ‖fderiv ℝ a z‖ ≤ C*r^(-ε) := by
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  let lam := min (ε/80) (1/4)
  have hlam : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam' : lam < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨A₁,hA₁,H₁⟩ := zlg_deriv D.hα hf hG (n := 1) one_pos hlam hlam'
  obtain ⟨A₂,hA₂,H₂⟩ := zlg_deriv D.hα hf hG (n := 2) two_pos hlam hlam'
  let A := A₁+A₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A+A^2,by positivity,?_⟩
  intro N hN t ht r hr hr₁ a
  obtain ⟨_,_,hcd,hpos,_,_⟩ := cut_mix_slice_ratios D hm N hN t ht
  let η := cut_mix_rate N
  have hη := cut_mix_rate_mem hN
  have h₁ (z : Phase) : ‖fderiv ℝ (D.F N t) z‖ ≤ A * (D.F N t z)^(1-lam) := by
    rw [← norm_iteratedFDeriv_one,hF N t ht]
    exact ((H₁ η hη t ht z).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (Real.rpow_nonneg
        (by rw [← hF N t ht]; exact (hpos z).le) _))
  have h₂ (z : Phase) : ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ A * (D.F N t z)^(1-lam) := by
    rw [hF N t ht]
    exact ((H₂ η hη t ht z).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) (Real.rpow_nonneg
        (by rw [← hF N t ht]; exact (hpos z).le) _))
  have hc : 0 < r^(40:ℕ) := by positivity
  have hc₁ : r^(40:ℕ) ≤ 1 := pow_le_one₀ hr.le hr₁
  have H := cut_outer_soft_score_bounds hc hc₁ hlam.le (by linarith) hA hcd hpos h₁ h₂
  have hpow : (r^(40:ℕ))^(-(2*lam)) ≤ r^(-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    have hLam : lam ≤ ε/80 := min_le_left _ _
    exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by push_cast; linarith)
  have Hb := mul_le_mul_of_nonneg_left hpow (show 0 ≤ A+A^2 by positivity)
  exact ⟨H.1,fun z => ⟨((H.2 z).1).trans Hb,((H.2 z).2).trans Hb⟩⟩

set_option maxHeartbeats 470000 in
theorem cut_outer_mix_score_clamped_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    Measurable (fun q : ℝ × Phase => cut_outer_soft_score c (D.F N) (micClamp D.T q.1) q.2) := by
  have hf := cut_mix_clamped_density_meas D hm hN
  have hd (t : ℝ) (ht : t ∈ profileTimeInterval D.T) : Differentiable ℝ (Real.log ∘ D.F N t) := by
    obtain ⟨_,_,hcd,hpos,_,_⟩ := cut_mix_slice_ratios D hm N hN t ht
    exact (hcd.differentiable (by norm_num)).log (fun z => (hpos z).ne')
  exact (hf.div (hf.add_const c)).smul (cut_mix_clamped_score_meas D hm hN hd)

end RieszChaos.ProofsB
