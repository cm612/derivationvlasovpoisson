module
public import RepulsiveChaos.Fast.Metric.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem supportingCost_spec {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center ξ : Space d) {R : ℝ} (hR : 0 ≤ R) :
    (∃ z ∈ Metric.closedBall center R, supportingCost φ center ξ R = inner ℝ ξ z-φ z) ∧
    ∀ z ∈ Metric.closedBall center R, inner ℝ ξ z-φ z ≤ supportingCost φ center ξ R := by
  let K := Metric.closedBall center R
  let F (z : Space d) := inner ℝ ξ z-φ z
  have hf : Continuous F := (continuous_const.inner (𝕜:=ℝ) continuous_id).sub hφ.2.continuous
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨center,Metric.mem_closedBall_self hR⟩
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hKne hf.continuousOn
  have hgreat : IsGreatest (F '' K) (F z) :=
    ⟨mem_image_of_mem F hz,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  have he : supportingCost φ center ξ R = F z := hgreat.csSup_eq
  exact ⟨⟨z,hz,he⟩,fun y hy => he ▸ hmax hy⟩

theorem supportingCost_convex_lipschitz {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) :
    ConvexOn ℝ univ (fun ξ => supportingCost φ center ξ R) ∧
      LipschitzWith (Real.toNNReal (‖center‖+R)) (fun ξ => supportingCost φ center ξ R) := by
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    obtain ⟨⟨z,hz,he⟩,_⟩ := supportingCost_spec hφ center (a • x+b • y) hR
    dsimp only
    rw [he,inner_add_left,inner_smul_left,inner_smul_left]
    simp only [RCLike.conj_to_real]
    have hx := (supportingCost_spec hφ center x hR).2 z hz
    have hy := (supportingCost_spec hφ center y hR).2 z hz
    simp only [smul_eq_mul]
    have heq : a*φ z+b*φ z=φ z := by rw [← add_mul,hab,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,heq]
  · have hCR : 0 ≤ ‖center‖+R := add_nonneg (norm_nonneg _) hR
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ hCR,Real.dist_eq]
    have hh (x y : Space d) : supportingCost φ center x R-supportingCost φ center y R ≤
        (‖center‖+R)*dist x y := by
      obtain ⟨⟨z,hz,he⟩,_⟩ := supportingCost_spec hφ center x hR
      have hy := (supportingCost_spec hφ center y hR).2 z hz
      have hz' : ‖z‖ ≤ ‖center‖+R := by
        have h := norm_sub_le z center
        have hzc : ‖z-center‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
        calc
          ‖z‖ = ‖(z-center)+center‖ := by rw [sub_add_cancel]
          _ ≤ ‖z-center‖+‖center‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      rw [he]
      calc
        _ ≤ inner ℝ (x-y) z := by rw [inner_sub_left]; linarith
        _ ≤ ‖x-y‖*‖z‖ := real_inner_le_norm _ _
        _ ≤ _ := by rw [dist_eq_norm,mul_comm (‖center‖+R)]; exact mul_le_mul_of_nonneg_left hz' (norm_nonneg _)
    apply abs_le.mpr
    refine ⟨?_,hh x y⟩
    have h := hh y x
    rw [dist_comm y x] at h
    linarith

theorem supportGap_facts {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R : ℝ} (hR : 0 ≤ R) {z : Space d} (hz : z ∈ Metric.closedBall center R) :
    (∀ ξ ∈ Metric.closedBall (0 : Space d) 1,
      0 ≤ supportGap φ center ξ z R ∧ supportGap φ center ξ z R ≤ 4*R) ∧
    (∀ ξ ∈ supportSlopes φ z, supportGap φ center ξ z R = 0) ∧
    ConvexOn ℝ univ (fun ξ => supportGap φ center ξ z R) := by
  refine ⟨?_,?_,?_⟩
  · intro ξ hξ
    obtain ⟨⟨y,hy,he⟩,hmax⟩ := supportingCost_spec hφ center ξ hR
    have hξ' : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hξ
    have hd : ‖y-z‖ ≤ 2*R := by
      have h1 : ‖y-center‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
      have h2 : ‖center-z‖ ≤ R := by simpa [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hz
      calc
        ‖y-z‖ = ‖(y-center)+(center-z)‖ := by congr 1; abel
        _ ≤ ‖y-center‖+‖center-z‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hf := hφ.2.dist_le_mul z y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,norm_sub_rev z y] at hf
    have hh := (abs_le.mp hf).2
    have hi : inner ℝ ξ (y-z) ≤ 2*R :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hξ' hd (norm_nonneg _) zero_le_one).trans_eq (by ring))
    unfold supportGap
    constructor
    · linarith [hmax z hz]
    · rw [he]
      rw [inner_sub_right] at hi
      linarith
  · intro ξ hξ
    obtain ⟨⟨y,hy,he⟩,hmax⟩ := supportingCost_spec hφ center ξ hR
    have h := hξ y
    rw [inner_sub_right] at h
    unfold supportGap
    linarith [hmax z hz]
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have h := (supportingCost_convex_lipschitz hφ center hR).1.2
      (mem_univ x) (mem_univ y) ha hb hab
    unfold supportGap
    simp only [inner_add_left,inner_smul_left,RCLike.conj_to_real,smul_eq_mul] at *
    have heq : a*φ z+b*φ z=φ z := by rw [← add_mul,hab,one_mul]
    nlinarith only [h,heq]

end RepulsiveChaos
