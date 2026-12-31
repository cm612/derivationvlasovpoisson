module
public import RieszChaos.ProofsB.Cut.OuterMixRates
public import RieszChaos.ProofsB.Cut.OuterMixResidualNorm
public import RieszChaos.ProofsB.Cut.OuterMixGMeas
public import RieszChaos.ProofsB.Cut.OuterMixGradientRows

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

def cut_outer_mix_grad_input (D : CutTrial) : Prop :=
  ∃ C ≥ 0, ∀ N ≥ 1, ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ 1 →
    s ∈ Icc 0 D.T → ∀ x y : Phase, ‖cut_outer_soft_g D N a r h s x y‖ ≤
      ∫ u in (0:ℝ)..h, varSupGradBound D.α (C*r^(-(1/10000:ℝ))) r D.flow.Φ s x y u

def cut_outer_mix_mean_input (D : CutTrial) : Prop :=
  ∃ H > 0, ∃ C ≥ 0, ∀ N ≥ 1, ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H →
    s ∈ Icc 0 D.T →
    let V := pairKernelAverage (N:=N) (cut_outer_soft_mean D N a r h s)
    Integrable (mshPClamp (N:=N) D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s)
      (productLaw (D.F N) s N) ∧
    Integrable V (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s V ≤ C*h^(-(1/2:ℝ))*r^cut_outer_mix_d

set_option maxHeartbeats 740000 in
theorem cut_outer_mix_raw (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hα : D.α ≤ maxSubcriticalAlpha)
    (hgrad : cut_outer_mix_grad_input D) (hmean : cut_outer_mix_mean_input D)
    (htr : cut_outer_mix_triple D) : cut_outer_mix_target D := by
  obtain ⟨H,hH,C,hC,hav⟩ := hmean
  obtain ⟨J,hJ,K,hK,hO⟩ := htr
  obtain ⟨L,hL,hg⟩ := hgrad
  obtain ⟨T,hT,hT1,A,hA,hrw⟩ := cut_outer_mix_grad_rows D hm hα hL
  obtain ⟨B,F,hB,hF,hfield⟩ := cut_swc_mix_field_shift D hm
  obtain ⟨E,hE,hkin⟩ := cut_swc_mix_kin_bound D hm
  obtain ⟨M,hM,hden⟩ := cut_mix_density_bracket D hm 8
  have hd : cut_outer_mix_d ≤ 2-D.α := by
    unfold maxSubcriticalAlpha at hα
    unfold cut_outer_mix_d
    linarith
  refine ⟨min T (min H J),lt_min hT (lt_min hH hJ),(min_le_left _ _).trans hT1,
    C+A+2*B*A+2*A*E+F*A+K,by positivity,?_⟩
  filter_upwards [hO,eventually_ge_atTop (1:ℕ)] with N hN hn
  intro a r h b s hp har hra hrh hh hnr hb hb1 hs d Q P
  have hr := hp.trans_le har
  have hh0 := hr.trans_le hrh
  obtain ⟨ht,hj⟩ := le_min_iff.mp hh
  have h1 := ht.trans hT1
  have hs' := profileTimeInterval_subset hs
  let _ := D.prob N hn s hs'
  let G := cut_outer_soft_g D N a r h s
  have hrows (x : Phase) := hrw N hn r h s hr hrh ht hs x (fun y => ‖G x y‖)
    (hg N hn a r h s hp har hra hrh h1 hs x)
  have hi := cut_slice_riesz_row D.hα (D.meas N hn s hs') (fun z => (hden N s hs' z).1)
    hM (fun z => (hden N s hs' z).2)
  have hy := cut_outer_mix_force_sum (d:=d) hn G (cut_outer_soft_g_meas D hm ha hn hp har h s)
    (by positivity : 0 ≤ A*h^2*r^d) (by positivity : 0 ≤ A*r^d) hE hB hF hb hb1 hd
    (fun x => (hrows x).1) (fun x => (hrows x).2) (hkin N hn s hs b hb) hi
    (cut_swc_mix_field_meas D hs') (hfield N hn s hs)
    (hN a r h b s hp har hra hrh (le_min_iff.mp hj).2 hnr hb hb1 hs)
  obtain ⟨hi',he⟩ := cut_outer_mix_residual_norm D hm ha hn hp har hh0 hs
    (hav N hn a r h s hp har hra hrh (le_min_iff.mp hj).1 hs) hy
  refine ⟨hi',he.trans ?_⟩
  exact cut_outer_mix_rates (n:=(N:ℝ)) (p:=r^d) (q:=b^(1+d))
    (w:=(N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d))
    (by exact_mod_cast hn) hh0 h1 (by positivity) (by positivity) (by positivity) hC hA hB hE hF hK

end RieszChaos.ProofsB
