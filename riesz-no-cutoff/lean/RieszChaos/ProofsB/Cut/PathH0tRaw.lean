module

public import RieszChaos.ProofsB.Cut.PathH0tPredicted
public import RieszChaos.ProofsB.Cut.PathH0tTransport

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- At any fixed particle number the two-mark score kernel can have
arbitrary polynomial growth of its first spatial and velocity jets. -/
def cut_path_kernel_jet_at (D : CutTrial) (N : ℕ) : Prop :=
  ∃ k : ℕ, ∃ C ≥ 0, ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
    ‖fderiv ℝ (fun q : Phase × Phase => cut_Q D N t q.1 q.2) (z,w)‖ ≤ C*(1+‖(z,w)‖)^k

set_option maxHeartbeats 700000 in
/-- The moving absolute-time raw score derivative inherits polynomial
growth from the two-mark kernel and the linear predictor jet. -/
theorem cut_path_moving_raw_jet_bound (D : CutTrial) (hf : cut_flow_smooth D)
    (hbase : cut_path_independent_jet_at D) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (ha : cut_moving_symbol D N) (hQ : cut_path_kernel_jet_at D N) (i j : Fin N) :
    ∃ k : ℕ, ∃ C ≥ 0, ∀ s ∈ Icc 0 D.T, ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      ‖fderiv ℝ (cut_moving_raw D n N i j (s+u)) (s,Z)‖ ≤ C*(1+‖Z‖)^k := by
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨k,A,hA,HA⟩ := hQ
  obtain ⟨Bᵢ,hBᵢ,HBᵢ⟩ := cut_path_predicted_jet D hf hbase n hN i j i
  obtain ⟨Bⱼ,hBⱼ,HBⱼ⟩ := cut_path_predicted_jet D hf hbase n hN i j j
  let B := Bᵢ+Bⱼ
  have hB : 0 ≤ B := add_nonneg hBᵢ hBⱼ
  refine ⟨k+1,A*(1+B)^k*B,by positivity,fun s hs u hu Z => ?_⟩
  have ht : s+u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1.le,by linarith [hs.2,hu.2,signH_le_one D.hrow hN]⟩
  have hu' : u ∈ Icc 0 1 := ⟨hu.1.le,hu.2.trans (signH_le_one D.hrow hN)⟩
  let F (a : Fin N) (q : ℝ × ℝ × Config N) :=
    predictedPath D.α D.χ D.row D.flow.Φ n q.2.1 N i j a q.1 q.2.2
  let θ (q : ℝ × Config N) := (s+u-q.1,q)
  let P (q : ℝ × Config N) := (F i (θ q),F j (θ q))
  let Q (q : Phase × Phase) := cut_Q D N (s+u) q.1 q.2
  let L : (ℝ × Config N) →L[ℝ] (ℝ × ℝ × Config N) :=
    (-ContinuousLinearMap.fst ℝ ℝ (Config N)).prod (ContinuousLinearMap.id ℝ _)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change max ‖-q.1‖ ‖q‖ ≤ 1*‖q‖
    rw [norm_neg,one_mul]
    exact max_le (le_max_left ..) le_rfl
  have hleft := (hasFDerivAt_const (𝕜 := ℝ) (s+u) (s,Z)).sub hasFDerivAt_fst
  have hleft' : HasFDerivAt (fun q : ℝ × Config N => s+u-q.1)
      (-ContinuousLinearMap.fst ℝ ℝ (Config N)) (s,Z) := by
    rw [← zero_sub]
    exact hleft
  have hθ : HasFDerivAt θ L (s,Z) := hleft'.prodMk (hasFDerivAt_id (s,Z))
  have hθ₀ : θ (s,Z) = (u,s,Z) := by simp [θ]
  have hF (a) : Differentiable ℝ (F a) :=
    (cut_moving_predicted D hf n hN i j a).differentiable (by norm_num)
  have hP : HasFDerivAt P
      (((fderiv ℝ (F i) (u,s,Z)).comp L).prod ((fderiv ℝ (F j) (u,s,Z)).comp L)) (s,Z) := by
    have hi : HasFDerivAt (F i) (fderiv ℝ (F i) (u,s,Z)) (θ (s,Z)) := by
      rw [hθ₀]
      exact (hF i _).hasFDerivAt
    have hj : HasFDerivAt (F j) (fderiv ℝ (F j) (u,s,Z)) (θ (s,Z)) := by
      rw [hθ₀]
      exact (hF j _).hasFDerivAt
    exact (hi.comp (s,Z) hθ).prodMk (hj.comp (s,Z) hθ)
  have hPQ : cut_moving_raw D n N i j (s+u) = Q ∘ P := by
    funext q
    unfold cut_moving_raw Q P θ F cut_moving_path cut_Q
    rw [flowClamp_eq_of_mem ht]
    rfl
  have hqd : Differentiable ℝ Q := by
    have hsym : Differentiable ℝ (D.a N (s+u)) := by
      simpa only [flowClamp_eq_of_mem ht] using ha.diff (s+u)
    have hY : Differentiable ℝ (fun q : Phase × Phase => position q.1-position q.2) :=
      differentiable_fst.fst.sub differentiable_snd.fst
    have hW : Differentiable ℝ (fun q : Phase × Phase => velocity q.1-velocity q.2) :=
      differentiable_fst.snd.sub differentiable_snd.snd
    have hK := (cut_moving_kernel D hN).differentiable (by norm_num)
    have hV := (cut_moving_velocity D hN).differentiable (by norm_num)
    exact ((((hsym.comp differentiable_fst).sub (hsym.comp differentiable_snd)).inner ℝ
      (hK.comp hY)).mul (hV.comp hW))
  let BF := ((fderiv ℝ (F i) (u,s,Z)).comp L).prod ((fderiv ℝ (F j) (u,s,Z)).comp L)
  let W := 1+‖Z‖
  have hW : 1 ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have hBF : ‖BF‖ ≤ B*W := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    change max ‖fderiv ℝ (F i) (u,s,Z) (L q)‖ ‖fderiv ℝ (F j) (u,s,Z) (L q)‖ ≤ _
    have hLq : ‖L q‖ ≤ ‖q‖ := (L.le_opNorm q).trans
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))
    have h (a : Fin N) (ha : ‖fderiv ℝ (F a) (u,s,Z)‖ ≤ B*W) :
        ‖fderiv ℝ (F a) (u,s,Z) (L q)‖ ≤ (B*W)*‖q‖ :=
      ((fderiv ℝ (F a) (u,s,Z)).le_opNorm _).trans (mul_le_mul ha hLq (norm_nonneg _) (by positivity))
    exact max_le (h i ((HBᵢ u hu' (s,Z)).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBⱼ) (zero_le_one.trans hW))))
      (h j ((HBⱼ u hu' (s,Z)).2.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBᵢ) (zero_le_one.trans hW))))
  have hP₀ : ‖P (s,Z)‖ ≤ B*W := by
    change max ‖F i (θ (s,Z))‖ ‖F j (θ (s,Z))‖ ≤ _
    rw [hθ₀]
    exact max_le ((HBᵢ u hu' (s,Z)).1.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBⱼ) (zero_le_one.trans hW)))
      ((HBⱼ u hu' (s,Z)).1.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBᵢ) (zero_le_one.trans hW)))
  have hP₁ : 1+‖P (s,Z)‖ ≤ (1+B)*W := by nlinarith only [hW,hP₀]
  rw [hPQ,((hqd _).hasFDerivAt.comp (s,Z) hP).fderiv]
  calc
    _ ≤ ‖fderiv ℝ Q (P (s,Z))‖ * ‖BF‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (A*((1+B)*W)^k)*(B*W) := by
      refine mul_le_mul ((HA _ ht _ _).trans ?_) hBF (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hP₁ _) hA
    _ = _ := by rw [mul_pow,pow_succ]; unfold W; ring

end RieszChaos.ProofsB
