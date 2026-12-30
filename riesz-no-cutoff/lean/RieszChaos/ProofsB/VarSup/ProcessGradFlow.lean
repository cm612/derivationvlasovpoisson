module

public import RieszChaos.ProofsB.ShlPairEst
public import RieszChaos.ProofsB.ShlPointB

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- The phase derivative in a velocity direction is uniformly bounded for
short times, and its position component is proportional to the elapsed time. -/
theorem varSup_grad_flow {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ H : ℝ, 0 < H ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ u : ℝ, 0 < u → u ≤ H →
      ∀ x : Phase, ∀ v : Pos,
        let w := fderiv ℝ (Φ (s+u) s) x (0,v)
        ‖w‖ ≤ 2 * ‖v‖ ∧ ‖w.1‖ ≤ 2 * u * ‖v‖ := by
  obtain ⟨L, hL, hLip⟩ := shl_field_lip hf
  have hLp : 0 < 8 * (L + 1) := by positivity
  refine ⟨min (1/4) (1 / (8*(L+1))), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hs u hu huH x v
  have hu14 : u ≤ 1/4 := huH.trans (min_le_left _ _)
  have huL := (le_div_iff₀ hLp).mp (huH.trans (min_le_right _ _))
  have huL1 : (L+1) * u ≤ 1 := by nlinarith
  have huL8 : L * u ≤ 1/8 := by nlinarith [hu.le]
  have huL2 : 2 * L * u ≤ 1 := by linarith
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have ht' : s+u ∈ profileTimeInterval T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  let F : Phase → Phase := Φ (s+u) s
  let γ : Pos → Phase := fun a => (x.1,a)
  have hpair (a b : Pos) :
      ‖(F (γ a)).1 - (F (γ b)).1‖ ≤ 2*u*‖a-b‖ ∧
      ‖(F (γ a)).2 - (F (γ b)).2‖ ≤ 2*‖a-b‖ := by
    let Y (r : ℝ) := position (Φ (s+r) s (γ a)) - position (Φ (s+r) s (γ b))
    let W (r : ℝ) := velocity (Φ (s+r) s (γ a)) - velocity (Φ (s+r) s (γ b))
    let G (r : ℝ) := rieszField α f (s+r) (position (Φ (s+r) s (γ a))) -
      rieszField α f (s+r) (position (Φ (s+r) s (γ b)))
    have hY : Y 0 = 0 := by simp [Y, hΦ.characteristics.identity s hs', γ, position]
    have hW : W 0 = a-b := by simp [W, hΦ.characteristics.identity s hs', γ, velocity]
    obtain ⟨hw, hy⟩ := shl_pair_E hf hΦ hs (zi := γ a) (zj := γ b)
      (Y := Y) (W := W) (G := G) (r := 0) (u0 := 0)
      hL hLip hu.le hu14 huL8 huL1 le_rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      ⟨le_rfl, hu.le⟩ (by simp [hY])
    have hwu := hw u ⟨hu.le, le_rfl⟩
    have hyu := hy u ⟨hu.le, le_rfl⟩
    simp only [hY, hW, mul_zero, zero_add, sub_zero, abs_of_nonneg hu.le] at hwu hyu
    have hb : 2 * L * (u * ‖a-b‖) * u ≤ u * ‖a-b‖ := by
      calc
        _ = (2 * L * u) * (u * ‖a-b‖) := by ring
        _ ≤ 1 * (u * ‖a-b‖) := mul_le_mul_of_nonneg_right huL2 (by positivity)
        _ = _ := one_mul _
    constructor
    · change ‖Y u‖ ≤ _
      calc
        ‖Y u‖ ≤ ‖Y u - u • (a-b)‖ + ‖u • (a-b)‖ := by
          simpa only [sub_add_cancel] using norm_add_le (Y u - u • (a-b)) (u • (a-b))
        _ ≤ (u * ‖a-b‖) + (u * ‖a-b‖) := by
          rw [norm_smul, Real.norm_of_nonneg hu.le]
          exact add_le_add (hyu.trans hb) le_rfl
        _ = _ := by ring
    · change ‖W u‖ ≤ _
      calc
        ‖W u‖ ≤ ‖W u - (a-b)‖ + ‖a-b‖ := by
          simpa only [sub_add_cancel] using norm_add_le (W u - (a-b)) (a-b)
        _ ≤ u * ‖a-b‖ + ‖a-b‖ := add_le_add (hwu.trans hb) le_rfl
        _ ≤ 2 * ‖a-b‖ := by
          have h := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (norm_nonneg (a-b))
          linarith
  have hfull : LipschitzWith 2 (F ∘ γ) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, max_le_iff]
    obtain ⟨hp, hv⟩ := hpair a b
    exact ⟨hp.trans (mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _)), by simpa using hv⟩
  have hpos : LipschitzWith (2*u).toNNReal (fun a => (F (γ a)).1) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    exact (hpair a b).1
  have hforward : ContDiff ℝ 1 (Φ (s+u) 0) := by
    have hm : ContDiffOn ℝ 1 (fun z : Phase => (s+u,z)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact contDiffOn_univ.mp (hΦ.characteristics.contDiffOn.comp hm
      (fun _ _ => ⟨ht', mem_univ _⟩))
  have hbackward : ContDiff ℝ 1 (Φ 0 s) := by
    have hm : ContDiffOn ℝ 1 (fun z : Phase => (s,z)) univ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact contDiffOn_univ.mp (hΦ.characteristics.contDiffOn_backward.comp hm
      (fun _ _ => ⟨hs', mem_univ _⟩))
  have hF : ContDiff ℝ 1 F := by
    have heq : F = Φ (s+u) 0 ∘ Φ 0 s := by
      funext z
      exact (hΦ.characteristics.composition _ ht' _ h0 _ hs' z).symm
    rw [heq]
    exact hforward.comp hbackward
  have hγ : HasFDerivAt γ (ContinuousLinearMap.inr ℝ Pos Pos) x.2 := by
    have heq : γ = fun a => (x.1, 0) + (ContinuousLinearMap.inr ℝ Pos Pos) a := by
      funext a
      simp [γ]
    rw [heq]
    exact (ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt.const_add _
  have hγx : γ x.2 = x := Prod.eta _
  have hdF : HasFDerivAt F (fderiv ℝ F x) (γ x.2) := by
    rw [hγx]
    exact ((hF.differentiable (by norm_num)) x).hasFDerivAt
  have hd := hdF.comp x.2 hγ
  have hdpos := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp x.2 hd
  have hn := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x.2) hfull
  have hp := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x.2) hpos
  change ‖fderiv ℝ F x (0,v)‖ ≤ _ ∧ ‖(fderiv ℝ F x (0,v)).1‖ ≤ _
  constructor
  · have h := (fderiv ℝ (F ∘ γ) x.2).le_opNorm v
    rw [hd.fderiv] at hn h
    exact h.trans (mul_le_mul_of_nonneg_right (by simpa using hn) (norm_nonneg _))
  · have he : (fun a => (F (γ a)).1) = (ContinuousLinearMap.fst ℝ Pos Pos) ∘ (F ∘ γ) := rfl
    have h := (fderiv ℝ (fun a => (F (γ a)).1) x.2).le_opNorm v
    rw [he, hdpos.fderiv] at hp h
    rw [Real.coe_toNNReal _ (by positivity)] at hp
    exact h.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end RieszChaos.ProofsB
