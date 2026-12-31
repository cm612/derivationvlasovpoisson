module

public import RieszChaos.ProofsB.Cut.PathH0tRaw
public import RieszChaos.ProofsB.Cut.PathH0tCutoff

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

/-- Polynomial bounds for a fixed-N velocity symbol and its phase
derivative on the full profile interval. -/
def cut_path_score_jet_at (D : CutTrial) (N : ℕ) : Prop :=
  ∃ k : ℕ, ∃ C ≥ 0, ∀ t ∈ profileTimeInterval D.T, ∀ z : Phase,
    ‖D.a N t z‖ ≤ C*(1+‖z‖)^k ∧ ‖fderiv ℝ (D.a N t) z‖ ≤ C*(1+‖z‖)^k

set_option maxHeartbeats 710000 in
/-- A polynomial-symbol jet and the bounded jets of the fixed-scale
cutoffs give a polynomial jet for the actual two-mark kernel. -/
theorem cut_path_kernel_jet (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    (ha : cut_moving_symbol D N) (hscore : cut_path_score_jet_at D N) :
    cut_path_kernel_jet_at D N := by
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨k,A,hA,HA⟩ := hscore
  obtain ⟨⟨K,hK,HK⟩,⟨V,hV,HV⟩⟩ := cut_path_cutoff_jet D hN
  refine ⟨k,10*A*K*V,by positivity,fun t ht z w => ?_⟩
  let x := (z,w)
  let W := (1+‖x‖)^k
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let f (q : Phase × Phase) := D.a N t q.1-D.a N t q.2
  let g (q : Phase × Phase) := predictionForce D.α D.χ D.row N (position q.1-position q.2)
  let b (q : Phase × Phase) := 1-D.χ (‖velocity q.1-velocity q.2‖/signW D.row N)
  have hs : Differentiable ℝ (D.a N t) := by simpa only [flowClamp_eq_of_mem ht] using ha.diff t
  let y (q : Phase × Phase) := position q.1-position q.2
  let v (q : Phase × Phase) := velocity q.1-velocity q.2
  have hy : Differentiable ℝ y := differentiable_fst.fst.sub differentiable_snd.fst
  have hv : Differentiable ℝ v := differentiable_fst.snd.sub differentiable_snd.snd
  have hf : Differentiable ℝ f := (hs.comp differentiable_fst).sub (hs.comp differentiable_snd)
  have hg : Differentiable ℝ g := (cut_moving_kernel D hN).differentiable (by norm_num) |>.comp hy
  have hb : Differentiable ℝ b := (cut_moving_velocity D hN).differentiable (by norm_num) |>.comp hv
  have hvar (q : Phase × Phase) : ‖q.1‖ ≤ ‖q‖ ∧ ‖q.2‖ ≤ ‖q‖ := ⟨le_max_left ..,le_max_right ..⟩
  have hscore₀ : ‖D.a N t x.1‖ ≤ A*W ∧ ‖D.a N t x.2‖ ≤ A*W := by
    exact ⟨(HA t ht _).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (hvar x).1 _) _) hA),
      (HA t ht _).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (hvar x).2 _) _) hA)⟩
  have hscore₁ : ‖fderiv ℝ (D.a N t) x.1‖ ≤ A*W ∧ ‖fderiv ℝ (D.a N t) x.2‖ ≤ A*W := by
    exact ⟨(HA t ht _).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (hvar x).1 _) _) hA),
      (HA t ht _).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (hvar x).2 _) _) hA)⟩
  have hf₀ : ‖f x‖ ≤ 2*A*W :=
    (norm_sub_le _ _).trans ((add_le_add hscore₀.1 hscore₀.2).trans_eq (by ring))
  have hf₁ (q : Phase × Phase) : ‖fderiv ℝ f x q‖ ≤ 2*A*W*‖q‖ := by
    have hd : HasFDerivAt f _ x :=
      ((hs x.1).hasFDerivAt.comp x hasFDerivAt_fst).sub
        ((hs x.2).hasFDerivAt.comp x hasFDerivAt_snd)
    rw [hd.fderiv]
    change ‖fderiv ℝ (D.a N t) x.1 q.1 - fderiv ℝ (D.a N t) x.2 q.2‖ ≤ _
    have h₁ : ‖fderiv ℝ (D.a N t) x.1 q.1‖ ≤ A*W*‖q‖ :=
      ((fderiv ℝ (D.a N t) x.1).le_opNorm _).trans
        (mul_le_mul hscore₁.1 (hvar q).1 (norm_nonneg _) (by positivity))
    have h₂ : ‖fderiv ℝ (D.a N t) x.2 q.2‖ ≤ A*W*‖q‖ :=
      ((fderiv ℝ (D.a N t) x.2).le_opNorm _).trans
        (mul_le_mul hscore₁.2 (hvar q).2 (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hy₁ (q : Phase × Phase) : ‖fderiv ℝ y x q‖ ≤ 2*‖q‖ := by
    let Y : (Phase × Phase) →L[ℝ] Pos :=
      (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
    have hY : HasFDerivAt y Y x := Y.hasFDerivAt
    rw [hY.fderiv]
    change ‖position q.1-position q.2‖ ≤ _
    exact (norm_sub_le _ _).trans ((add_le_add ((le_max_left ..).trans (hvar q).1)
      ((le_max_left ..).trans (hvar q).2)).trans_eq (by ring))
  have hv₁ (q : Phase × Phase) : ‖fderiv ℝ v x q‖ ≤ 2*‖q‖ := by
    let Y : (Phase × Phase) →L[ℝ] Pos :=
      (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
    have hY : HasFDerivAt v Y x := Y.hasFDerivAt
    rw [hY.fderiv]
    change ‖velocity q.1-velocity q.2‖ ≤ _
    exact (norm_sub_le _ _).trans ((add_le_add ((le_max_right ..).trans (hvar q).1)
      ((le_max_right ..).trans (hvar q).2)).trans_eq (by ring))
  have hg₁ (q : Phase × Phase) : ‖fderiv ℝ g x q‖ ≤ K*(2*‖q‖) := by
    let g₀ := predictionForce D.α D.χ D.row N
    have hd : HasFDerivAt g _ x :=
      (((cut_moving_kernel D hN).differentiable (by norm_num)) (y x)).hasFDerivAt.comp x (hy x).hasFDerivAt
    rw [hd.fderiv]
    exact ((fderiv ℝ g₀ (y x)).le_opNorm _).trans
      (mul_le_mul (HK _).2 (hy₁ q) (norm_nonneg _) hK)
  have hb₁ (q : Phase × Phase) : ‖fderiv ℝ b x q‖ ≤ V*(2*‖q‖) := by
    let b₀ (p : Pos) := 1-D.χ (‖p‖/signW D.row N)
    have hd : HasFDerivAt b _ x :=
      (((cut_moving_velocity D hN).differentiable (by norm_num)) (v x)).hasFDerivAt.comp x (hv x).hasFDerivAt
    rw [hd.fderiv]
    exact ((fderiv ℝ b₀ (v x)).le_opNorm _).trans
      (mul_le_mul (HV _).2 (hv₁ q) (norm_nonneg _) hV)
  have hd : HasFDerivAt (fun q => ⟪f q,g q⟫_ℝ * b q) _ x :=
    ((hf x).hasFDerivAt.inner ℝ (hg x).hasFDerivAt).mul (hb x).hasFDerivAt
  change ‖fderiv ℝ (fun q => ⟪f q,g q⟫_ℝ * b q) x‖ ≤ _
  rw [hd.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    smul_eq_mul]
  have hg₀ : ‖g x‖ ≤ K := (HK _).1
  have hb₀ : ‖b x‖ ≤ V := (HV _).1
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) (f x) (g x)).trans
    (mul_le_mul hf₀ hg₀ (norm_nonneg _) (by positivity))
  have h₂ := (norm_inner_le_norm (𝕜 := ℝ) (f x) (fderiv ℝ g x q)).trans
    (mul_le_mul hf₀ (hg₁ q) (norm_nonneg _) (by positivity))
  have h₃ := (norm_inner_le_norm (𝕜 := ℝ) (fderiv ℝ f x q) (g x)).trans
    (mul_le_mul (hf₁ q) hg₀ (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul h₁ (hb₁ q) (norm_nonneg _) (by positivity))
    (mul_le_mul hb₀ ((norm_add_le _ _).trans (add_le_add h₂ h₃))
      (norm_nonneg _) hV)).trans_eq (by unfold W; ring)

end RieszChaos.ProofsB
