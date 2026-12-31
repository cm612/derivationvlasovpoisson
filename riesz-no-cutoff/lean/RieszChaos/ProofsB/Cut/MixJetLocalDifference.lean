module

public import RieszChaos.ProofsB.Cut.MixJetDensity
public import RieszChaos.ProofsB.Cut.MixJetClose
public import RieszChaos.ProofsB.Mid.MidCenterLip

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos Set Filter MeasureTheory

set_option maxHeartbeats 550000 in
theorem cut_mix_local_density_difference (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ profileTimeInterval D.T, ∀ z z' : Phase,
      ‖z'-z‖ ≤ (N:ℝ)^(-δ) →
      |D.F N s z'-D.F N s z| ≤ C*(N:ℝ)^ε*D.F N s z*‖z'-z‖ := by
  let l := min (ε/4) (1/4)
  have hl : 0 < l := lt_min (by positivity) (by norm_num)
  have hl' : l < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hle : 4*l ≤ ε := by
    have h : l ≤ ε/4 := min_le_left _ _
    linarith
  obtain ⟨A,hA,H⟩ := cut_mix_density_jet D hm 1 hl hl'
  have HD := cut_mix_small_translation D hm hδ (R := 1) zero_le_one
  refine ⟨2*A,by linarith,?_⟩
  filter_upwards [HD,eventually_ge_atTop (2:ℕ)] with N hratio hN
  intro s hs z z' hz'
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD := H N hN s hs
  have hrad : 0 ≤ (N:ℝ)^(-δ) := by positivity
  have hb (q : Phase) (hq : q ∈ Metric.closedBall z ((N:ℝ)^(-δ))) :
      ‖fderiv ℝ (D.F N s) q‖ ≤ 2*A*(N:ℝ)^ε*D.F N s z := by
    have H' := (hD.2.2 1 le_rfl le_rfl q).2
    rw [norm_iteratedFDeriv_one] at H'
    have hdist : ‖q-z‖ ≤ 1*(N:ℝ)^(-δ) := by
      simpa only [one_mul,Metric.mem_closedBall,dist_eq_norm] using hq
    have hr := hratio s hs z (q-z) hdist
    rw [add_sub_cancel] at hr
    calc
      _ ≤ (A*(N:ℝ)^(4*l))*(D.F N s q) := H'
      _ ≤ (A*(N:ℝ)^ε)*(2*D.F N s z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hle) (by linarith))
          hr ((hD.2.1 q).le) (by positivity)
      _ = _ := by ring
  have H' := (convex_closedBall z ((N:ℝ)^(-δ))).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => hD.1.differentiable (by norm_num) q) hb (Metric.mem_closedBall_self hrad)
    (show z' ∈ Metric.closedBall z ((N:ℝ)^(-δ)) by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz')
  simpa only [Real.norm_eq_abs] using H'

end RieszChaos.ProofsB
