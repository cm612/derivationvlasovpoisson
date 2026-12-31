module

public import RieszChaos.ProofsB.Cut.SubMiddleAssemble
public import RieszChaos.ProofsB.M3.Strong

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 740000 in
theorem cut_sub_middle_ordinary_shells (D : CutTrial) (hD : cut_is_score D)
    (hα : D.α ≤ maxSubcriticalAlpha) : cut_sub_midpoint_shells D := by
  obtain ⟨Φ,_,N₀,hMid,hReg,_⟩ := mthree_mid_strong D.hα.1 (hα.trans (by norm_num [maxSubcriticalAlpha])) hD.1
    cut_sub_midpoint_interval expScalesSubcritical shellMidScaleDataSubcritical
    (fun z hz => midScaleDataSubcritical_d_le_two_sub_alpha z hz hα) D.χ D.hχ D.S D.hS
  let q := shellMidScaleDataSubcritical.delta
  let P (z : ℝ) (N : ℕ) :=
    mthree_correction (N := N) N₀ q D.α D.T D.g Φ D.χ (expScalesSubcritical z)
  obtain ⟨hSym,hMeas,hTrans,hMic,⟨L,hL,δ,hδ,G,hG,HG⟩,_,σ,hσ,HE⟩ := hMid
  let γ := min δ (min ((1:ℝ)/10000) σ)
  have hγ : 0 < γ := lt_min hδ (lt_min (by norm_num) hσ)
  obtain ⟨B,hB,HB⟩ := HE (γ/2) (by positivity)
  refine ⟨P,G+2*B,by positivity,γ/2,by positivity,?_⟩
  filter_upwards [HG,HB,eventually_ge_atTop (1:ℕ)] with N HG HB hN
  intro z hz
  let lam := midCutoffLam q N
  have hlam : 0 < lam := midCutoffLam_pos _ _
  have hbound (s : ℝ) (Z : Config N) : |P z N s Z| ≤ 4*lam := by
    unfold P mthree_correction mthree_cutoff
    split
    · exact (micTrunc_abs_le micLambda_abs_le_two hlam _).trans (by linarith)
    · exact (abs_add_le _ _).trans ((add_le_add (micTrunc_abs_le micLambda_abs_le_two hlam _)
        (micTrunc_abs_le micLambda_abs_le_two hlam _)).trans_eq (by ring))
  refine ⟨⟨⟨hMeas z hz N,⟨4*lam,by positivity,fun s _ => hbound s⟩,hTrans z hz N⟩,
    hReg z hz N,hSym z hz N⟩,fun s hs => ?_⟩
  refine ⟨by simpa only [cut_sub_midpoint_kernel,hD.2.1 N] using hMic z hz N s hs,?_⟩
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hSup : configSupNorm (P z N s) ≤ G*(N:ℝ)^(-(γ/2)) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨Z,rfl⟩
    refine (hL z hz N s hs Z).trans ?_
    have hG' : L z N ≤ G*(N:ℝ)^(-δ) := by simpa only [mul_one] using HG z hz
    refine hG'.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [γ]; linarith [min_le_left δ (min ((1:ℝ)/10000) σ)])) hG
  let sc := expScalesSubcritical z
  let r := sc.h N ^ (-(1:ℝ)/2)*sc.r N ^ sc.d + (N:ℝ)^(-σ)*sc.H N
  have hr : 0 ≤ r := by dsimp [r,sc,expScalesSubcritical,expScales,lengthScale]; positivity
  have hBase : r ≤ 2*(N:ℝ)^(-γ) :=
    (cut_sub_midpoint_rates z σ hz hσ hN).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1
        (neg_le_neg (min_le_right δ _))) (by norm_num))
  have hRes : midResidualL1 D.T D.g (D.S N) (P z N) (cut_sub_midpoint_kernel D z N) s ≤
      2*B*(N:ℝ)^(-(γ/2)) := by
    have H := HB z hz s hs
    have hk : cut_sub_midpoint_kernel D z N =
        shellSymmetrisedKernel D.α D.χ (sc.r N) D.g := by
      simp only [cut_sub_midpoint_kernel,sc,hD.2.1 N]
    rw [hk]
    change _ ≤ _
    rw [show 2*B*(N:ℝ)^(-(γ/2)) = (B*(N:ℝ)^(γ/2))*(2*(N:ℝ)^(-γ)) by
      rw [show (B*(N:ℝ)^(γ/2))*(2*(N:ℝ)^(-γ)) =
        (2*B)*((N:ℝ)^(γ/2)*(N:ℝ)^(-γ)) by ring,← Real.rpow_add hN0,
        show γ/2 + -γ = -(γ/2) by ring]]
    change ‖midResidualL1 D.T D.g (D.S N) (P z N)
      (shellSymmetrisedKernel D.α D.χ (sc.r N) D.g) s‖ ≤ B*(N:ℝ)^(γ/2)*‖r‖ at H
    rw [Real.norm_of_nonneg hr] at H
    exact ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using H)).trans
      (mul_le_mul_of_nonneg_left hBase (by positivity))
  unfold cut_sub_stage_error
  unfold midResidualL1 at hRes
  rw [hD.2.1 N]
  exact (add_le_add hSup hRes).trans_eq (by ring)

end RieszChaos.ProofsB
