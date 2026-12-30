module

public import RieszChaos.ProofsB.M3.PointBilinear
public import RieszChaos.ProofsB.M3.PointCompose

@[expose] public section
namespace RieszChaos.ProofsB

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uncentred shell jets for a general symbol along two phase maps. Only the
symbol jets at the two evaluated marks are used, with linear dependence. -/
theorem mthree_symbol_shell_jets {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r u C A : ℝ, 0 < r → 0 ≤ u → 0 ≤ C → 0 ≤ A →
      ∀ (σ : Phase → Pos) (a b : E → Phase) (q : E),
      ContDiff ℝ 3 σ → ContDiff ℝ 3 a → ContDiff ℝ 3 b →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j a q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j b q‖ ≤ C) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (a y).1) q‖ ≤ C * u) →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (b y).1) q‖ ≤ C * u) →
      (∀ j ≤ 3, ‖iteratedFDeriv ℝ j σ (a q)‖ ≤ A) →
      (∀ j ≤ 3, ‖iteratedFDeriv ℝ j σ (b q)‖ ≤ A) →
      let F := fun y => ⟪σ (a y) - σ (b y), shellRieszKernel α χ r ((a y).1 - (b y).1)⟫_ℝ
      ContDiff ℝ 3 F ∧ ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k F q‖ ≤
          B * A * (1 + C) ^ 6 * ((r + u) / r) ^ k *
            (r ^ (-α) * (if ‖(a q).1 - (b q).1‖ ≤ 2 * r then 1 else 0)) := by
  obtain ⟨B, hB, hkernel⟩ := mthree_kernel_jet_bounds (α := α) hχ 3
  refine ⟨4608 * B, by positivity, ?_⟩
  intro r u C A hr hu hC hA σ a b q hσ ha hb haJ hbJ hxaJ hxbJ hσa hσb
  let X : E → Pos := fun y => (a y).1
  let Y : E → Pos := fun y => (b y).1
  let Z : E → Pos := fun y => X y - Y y
  let L := (r + u) / r
  let I : ℝ := if ‖Z q‖ ≤ 2 * r then 1 else 0
  let U := r ^ (-α) * I
  let S := 6 * (max 1 C) ^ 3 * A
  let M := 6 * (max 1 (2 * C)) ^ 3
  have hI : 0 ≤ I := by dsimp [I]; split <;> norm_num
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by linarith)
  have hX : ContDiff ℝ 3 X := contDiff_fst.comp ha
  have hY : ContDiff ℝ 3 Y := contDiff_fst.comp hb
  have hZ : ContDiff ℝ 3 Z := hX.sub hY
  have hZJ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      ‖iteratedFDeriv ℝ j Z q‖ ≤ (2 * C) * u := by
    unfold Z
    rw [fun_iteratedFDeriv_sub_apply (hX.of_le (by exact_mod_cast hj')).contDiffAt
      (hY.of_le (by exact_mod_cast hj')).contDiffAt]
    exact (norm_sub_le _ _).trans (by
      have hx : ‖iteratedFDeriv ℝ j X q‖ ≤ C * u := hxaJ j hj hj'
      have hy : ‖iteratedFDeriv ℝ j Y q‖ ≤ C * u := hxbJ j hj hj'
      linarith)
  let s := fun y => σ (a y) - σ (b y)
  let d := shellRieszKernel α χ r ∘ Z
  have hs : ContDiff ℝ 3 s := (hσ.comp ha).sub (hσ.comp hb)
  have hdc : ContDiff ℝ 3 (shellRieszKernel α χ r) :=
    (mthree_kernel_smooth hχ hr).of_le (by simp)
  have hsJ (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j s q‖ ≤ 2 * S := by
    change ‖iteratedFDeriv ℝ j (fun y => (σ ∘ a) y - (σ ∘ b) y) q‖ ≤ 2 * S
    rw [fun_iteratedFDeriv_sub_apply ((hσ.comp ha).of_le (by exact_mod_cast hj)).contDiffAt
      ((hσ.comp hb).of_le (by exact_mod_cast hj)).contDiffAt]
    have hja := mthree_uniform_comp_jets ha hσ q haJ hσa j hj
    have hjb := mthree_uniform_comp_jets hb hσ q hbJ hσb j hj
    exact (norm_sub_le _ _).trans ((add_le_add hja hjb).trans_eq (by dsimp [S]; ring))
  have hdJ : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j d q‖ ≤ (M * (B * U)) * L ^ j := by
    apply mthree_pos_comp_jets hZ hdc q (by positivity) hr hu hZJ
    intro j hj
    have h := hkernel r hr j hj (Z q)
    change ‖iteratedFDeriv ℝ j _ (Z q)‖ ≤ (B * U) * r ^ (-(j : ℝ))
    rw [sub_eq_add_neg, Real.rpow_add hr] at h
    exact h.trans_eq (by change B * (r ^ (-α) * r ^ (-(j : ℝ))) * I = _; unfold U; ring)
  change ContDiff ℝ 3 (fun y => ⟪s y, d y⟫_ℝ) ∧ _
  refine ⟨hs.inner ℝ (hdc.comp hZ), fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => ⟪s y, d y⟫_ℝ) q‖ ≤
    4608 * B * A * (1 + C) ^ 6 * L ^ k * U
  refine (mthree_inner_jets hs (hdc.comp hZ) q (by positivity) hL hsJ hdJ k hk).trans ?_
  have h₁ : max 1 C ≤ 1 + C := max_le (by linarith) (by linarith)
  have h₂ : max 1 (2 * C) ≤ 2 * (1 + C) := max_le (by linarith) (by linarith)
  have h₃ : (2 : ℝ) ^ k ≤ 8 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans_eq (by norm_num)
  have hL₀ := zero_le_one.trans hL
  calc
    _ ≤ 8 * (2 * (6 * (1 + C) ^ 3 * A)) *
        ((6 * (2 * (1 + C)) ^ 3) * (B * U)) * L ^ k := by
      dsimp [S, M]
      gcongr
    _ = _ := by ring

end RieszChaos.ProofsB
