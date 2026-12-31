module

public import RieszChaos.ProofsB.Cut.AnnulusRegular

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set RieszChaos.Proofs
open scoped Topology

noncomputable def cut_annulus (α : ℝ) (χ : ℝ → ℝ) (a b : ℝ) : Pos → Pos :=
  regularisedKernel α χ a - regularisedKernel α χ b

theorem cut_annulus_profile {α : ℝ} {χ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : Pos) : cut_annulus α χ a b x =
      (χ ((‖x‖/a)/(b/a)) - χ (‖x‖/a)) • rieszKernel α x := by
  rw [cut_annulus,Pi.sub_apply,regularisedKernel_of_pos ha,regularisedKernel_of_pos (ha.trans_le hab),
    ← sub_smul,div_div_div_cancel_right₀ ha.ne',sub_sub_sub_cancel_left]

theorem cut_annulus_smooth {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContDiff ℝ (⊤ : ℕ∞) (cut_annulus α χ a b) :=
  (cut_annulus_regular_smooth hχ ha).sub (cut_annulus_regular_smooth hχ (ha.trans_le hab))

theorem cut_annulus_jet_zero {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) {x : Pos}
    (hx : ‖x‖ < a ∨ 2*b < ‖x‖) : iteratedFDeriv ℝ j (cut_annulus α χ a b) x = 0 := by
  have hb := ha.trans_le hab
  have hn : cut_annulus α χ a b =ᶠ[𝓝 x] fun _ => (0:Pos) := by
    rcases hx with hx|hx
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y (hy : ‖y‖ < a)
      rw [cut_annulus,Pi.sub_apply,rk_regKernel_eq_zero_of_norm_le hχ ha hy.le,
        rk_regKernel_eq_zero_of_norm_le hχ hb (hy.le.trans hab),sub_self]
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y (hy : 2*b < ‖y‖)
      rw [cut_annulus,Pi.sub_apply,rk_regKernel_eq_riesz_of_two_mul_le hχ ha (by linarith),
        rk_regKernel_eq_riesz_of_two_mul_le hχ hb hy.le,sub_self]
  rw [(hn.iteratedFDeriv ℝ j).eq_of_nhds]
  exact congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := Pos) (F := Pos) (n := j)) x

theorem cut_annulus_jets {α : ℝ} (hα : 0 ≤ α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (n : ℕ) :
    ∃ C ≥ 0, ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2*a → ∀ j ≤ n, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (cut_annulus α χ a b) x‖ ≤
        C * a^(-α-(j:ℝ)) * (if a ≤ ‖x‖ ∧ ‖x‖ ≤ 2*b then 1 else 0) := by
  obtain ⟨C,hC,H⟩ := cut_annulus_regular_jet (α := α) hχ n
  refine ⟨C+C,by positivity,?_⟩
  intro a b ha hab hb j hj x
  split
  · rename_i hx
    have h1 : ContDiff ℝ j (regularisedKernel α χ a) :=
      (cut_annulus_regular_smooth hχ ha).of_le (by simp)
    have h2 : ContDiff ℝ j (regularisedKernel α χ b) :=
      (cut_annulus_regular_smooth hχ (ha.trans_le hab)).of_le (by simp)
    rw [cut_annulus,iteratedFDeriv_sub h1 h2,Pi.sub_apply,mul_one,add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (H a ha j hj x (by linarith [hx.2]))
      ((H b (ha.trans_le hab) j hj x (by linarith [hx.2])).trans ?_))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hab (by linarith [Nat.cast_nonneg (α := ℝ) j])) hC
  · rename_i hx
    rw [cut_annulus_jet_zero hχ ha hab j (by grind),norm_zero,mul_zero]

end RieszChaos.ProofsB
