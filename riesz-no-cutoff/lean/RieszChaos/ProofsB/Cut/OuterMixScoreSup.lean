module

public import RieszChaos.ProofsB.Cut.OuterMixScorePoint
public import RieszChaos.ProofsB.Cut.OuterMixScoreSupCore
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 620000 in
theorem cut_outer_mix_soft_sup (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : D.α ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0,
      ∀ N ≥ 1, ∀ d : ℝ, 0 ≤ d → d ≤ 2-D.α → d < 1/2 →
      ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H → s ∈ Icc 0 D.T →
      ∀ z w : Phase, |micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s z w| ≤
        (C*r^(-η))*r^(-1+d) := by
  obtain ⟨Λ,hΛ,HΛ⟩ := (cut_path_trial D).field_boundedLipschitz.lipschitz
  obtain ⟨K,hK,HK⟩ := cut_outer_mix_soft_point D hm ha hη
  let H := min (1/4 : ℝ) (1/(8*(Λ+1)))
  let C := (27*(2:ℝ)^D.α+1)*K
  refine ⟨H,by dsimp [H]; positivity,(min_le_left _ _).trans (by norm_num),
    C,by dsimp [C]; positivity,?_⟩
  have hlip (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x y : Pos) :
      ‖rieszField D.α D.g t x-rieszField D.α D.g t y‖ ≤ Λ*‖x-y‖ := by
    simpa only [position,shl_phaseDist_pos] using HΛ t ht (x,0) (y,0)
  intro N hN d hd had hd' a r h s hA hAR hra hrh hh hs z w
  have hr := hA.trans_le hAR
  have hr₁ : r ≤ 1 := hrh.trans (hh.trans ((min_le_left _ _).trans (by norm_num)))
  let B := K*r^(-η)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let q := bKernel (cut_outer_soft_pair D N a r)
  have hQ (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (x y : Phase) :
      ‖q t x y‖ ≤ B*((‖position x-position y‖+‖velocity x-velocity y‖)*
        (if ‖position x-position y‖ ≤ 2*r then (2:ℝ)^D.α*r^(-D.α) else 0))+B*r^(3-D.α) := by
    have hp := (HK N hN a r hA hAR hra hr₁ t ht x y).2
    have hpow : 1 ≤ (2:ℝ)^D.α := Real.one_le_rpow (by norm_num) (zero_le_one.trans D.hα.one_lt.le)
    let V := ‖position x-position y‖+‖velocity x-velocity y‖
    have hV : 0 ≤ V := by dsimp [V]; positivity
    refine hp.trans ?_
    by_cases e : ‖position x-position y‖ ≤ 2*r
    · simp only [e,ite_true,mul_one]
      have hb : 0 ≤ B*V*r^(-D.α) := by positivity
      have H := mul_le_mul_of_nonneg_left hpow hb
      change B*V*r^(-D.α)+B*r^(3-D.α) ≤ B*(V*((2:ℝ)^D.α*r^(-D.α)))+B*r^(3-D.α)
      calc
        _ = B*V*r^(-D.α)*1+B*r^(3-D.α) := by ring
        _ ≤ B*V*r^(-D.α)*(2:ℝ)^D.α+B*r^(3-D.α) := add_le_add H le_rfl
        _ = _ := by ring
    · simp only [e,ite_false,mul_zero,zero_add]
      rfl
  have hp := cut_outer_primitive_sup_of_pointwise D.hα.one_lt ha hd had hd' D.frame
    hΛ hB hlip hQ h s hr hrh hh hs z w
  have he : 27*B*(2:ℝ)^D.α+B = C*r^(-η) := by dsimp [B,C]; ring
  rw [he] at hp
  exact hp

end RieszChaos.ProofsB
