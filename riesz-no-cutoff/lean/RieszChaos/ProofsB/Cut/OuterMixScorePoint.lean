module

public import RieszChaos.ProofsB.Cut.OuterMixScorePair
public import RieszChaos.ProofsB.Cut.OuterMixScoreBounds
public import RieszChaos.ProofsB.Cut.OuterAnnulusPoint
public import RieszChaos.ProofsB.Cut.MixJetShellField

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_outer_soft_annulus_expand (D : CutTrial) (N : ℕ) {a r : ℝ}
    (ha : 0 < a) (har : a ≤ r) (t : ℝ) (z w : Phase) :
    bKernel (cut_outer_soft_pair D N a r) t z w =
      ⟪cut_outer_soft_score (r^40) (D.F N) t z-cut_outer_soft_score (r^40) (D.F N) t w,
        cut_annulus D.α D.χ a r (position z-position w)⟫_ℝ -
      ⟪cut_outer_soft_score (r^40) (D.F N) t z,cut_annulus_field D.α D.χ a r (D.F N) t (position z)⟫_ℝ -
      ⟪cut_outer_soft_score (r^40) (D.F N) t w,cut_annulus_field D.α D.χ a r (D.F N) t (position w)⟫_ℝ := by
  unfold bKernel symmetrisedKernel transposedKernel cut_outer_soft_pair
  rw [← neg_sub (position z) (position w),cut_outer_annulus_antisymm ha har]
  simp only [inner_sub_right,inner_sub_left,inner_neg_right]
  ring

set_option maxHeartbeats 730000 in
theorem cut_outer_mix_soft_point (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα₂ : D.α ≤ 2) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 →
      ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      let I := if ‖position z-position w‖ ≤ 2*r then (1:ℝ) else 0
      let Q := bKernel (cut_outer_soft_pair D N a r) t z w
      ‖Q‖ ≤ (C*r^(-η))*r^(-D.α)*I+(C*r^(-η))*r^(3-D.α) ∧
      ‖Q‖ ≤ (C*r^(-η))*(‖position z-position w‖+‖velocity z-velocity w‖)*r^(-D.α)*I+
        (C*r^(-η))*r^(3-D.α) := by
  obtain ⟨B₀,hB₀,HB⟩ := cut_outer_mix_score_bounds D hm hη
  obtain ⟨ρ,hρ,Hρ⟩ := cut_mix_spatial_envelope D hm
  have hp : 0 ≤ D.α := zero_le_one.trans D.hα.one_lt.le
  obtain ⟨E,hE,HE⟩ := cut_annulus_field_jets hp hρ Hρ D.hχ
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_jet hp D.hχ 0
  let C₀ := 3*B₀*K+2*B₀*E
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  intro N hN a r ha har hra hr₁ t ht z w I Q
  have hr := ha.trans_le har
  let B := B₀*r^(-η)
  let L := B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := hB
  let C := 2*B*K+L*K+2*B*E
  have hCe : C = C₀*r^(-η) := by dsimp [C,C₀,L,B]; ring
  rw [← hCe]
  have H := (HB N hN t ht r hr hr₁).2
  have hI : 0 ≤ I := by dsimp [I]; split_ifs <;> norm_num
  have hd : 0 ≤ ‖position z-position w‖+‖velocity z-velocity w‖ := by positivity
  let S := cut_outer_soft_score (r^40) (D.F N) t
  let F := cut_annulus_field D.α D.χ a r (D.F N) t
  let k := cut_annulus D.α D.χ a r
  have hker : ‖k (position z-position w)‖ ≤ K*r^(-D.α)*I := by
    have hk := HK a r ha har hra 0 le_rfl (position z-position w)
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hk
  have hfield (x : Pos) : ‖F x‖ ≤ E*r^(3-D.α) := by
    have he := (HE N hN a r ha har hra t ht).2 0 (by omega) x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le har (by linarith)) hE)
  have hscore (x : Phase) : ‖S x‖ ≤ B := (H x).1
  have hdiff₀ : ‖S z-S w‖ ≤ 2*B :=
    (norm_sub_le _ _).trans ((add_le_add (hscore z) (hscore w)).trans_eq (by ring))
  have hdiff₁ : ‖S z-S w‖ ≤ L*(‖position z-position w‖+‖velocity z-velocity w‖) := by
    have hb := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := S)
      (fun x _ => ((HB N hN t ht r hr hr₁).1.differentiable (by norm_num)) x)
      (fun x _ => (H x).2) (mem_univ w) (mem_univ z)
    have hz : ‖z-w‖ ≤ ‖position z-position w‖+‖velocity z-velocity w‖ := by
      change ‖z-w‖ ≤ ‖z.1-w.1‖+‖z.2-w.2‖
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact hb.trans (mul_le_mul_of_nonneg_left hz hL)
  have hb (A : ℝ) (hA : 0 ≤ A) (hdiff : ‖S z-S w‖ ≤ A) :
      ‖Q‖ ≤ A*(K*r^(-D.α)*I)+2*B*(E*r^(3-D.α)) := by
    have hmain := (norm_inner_le_norm (𝕜 := ℝ) (S z-S w) (k (position z-position w))).trans
      (mul_le_mul hdiff hker (norm_nonneg _) hA)
    have hside (x : Phase) := (norm_inner_le_norm (𝕜 := ℝ) (S x) (F (position x))).trans
      (mul_le_mul (hscore x) (hfield (position x)) (norm_nonneg _) hB)
    unfold Q
    rw [cut_outer_soft_annulus_expand D N ha har]
    change ‖⟪S z-S w,k (position z-position w)⟫_ℝ -
      ⟪S z,F (position z)⟫_ℝ - ⟪S w,F (position w)⟫_ℝ‖ ≤ _
    exact ((norm_sub_le _ _).trans (add_le_add
      (norm_sub_le (⟪S z-S w,k (position z-position w)⟫_ℝ) (⟪S z,F (position z)⟫_ℝ)) le_rfl)).trans
      ((add_le_add (add_le_add hmain (hside z)) (hside w)).trans_eq (by ring))
  have hC₀ : 2*B*K ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg hL hK,mul_nonneg (mul_nonneg two_pos.le hB) hE]
  have hC₁ : L*K ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (mul_nonneg two_pos.le hB) hK,mul_nonneg (mul_nonneg two_pos.le hB) hE]
  have hC₂ : 2*B*E ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (mul_nonneg two_pos.le hB) hK,mul_nonneg hL hK]
  refine ⟨(hb _ (by positivity) hdiff₀).trans ?_,(hb _ (mul_nonneg hL hd) hdiff₁).trans ?_⟩
  · have hlocal := mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (Real.rpow_nonneg hr.le (-D.α)) hI)
    have hmean := mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hr.le (3-D.α))
    nlinarith only [hlocal,hmean]
  · have hlocal := mul_le_mul_of_nonneg_right hC₁
      (mul_nonneg (mul_nonneg hd (Real.rpow_nonneg hr.le (-D.α))) hI)
    have hmean := mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hr.le (3-D.α))
    nlinarith only [hlocal,hmean]

end RieszChaos.ProofsB
