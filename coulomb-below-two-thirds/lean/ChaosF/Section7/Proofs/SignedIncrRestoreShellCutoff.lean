module

public import ChaosF.Section7.Proofs.SignedIncrRestoreDyadic
public import ChaosF.Section7.Proofs.SignedIncrRadialJets

@[expose] public section
namespace ChaosF.S7
open Set

noncomputable def signedRestoreShellCutoff (φ : ℝ → ℝ) (ε : ℝ) (k : ℕ) (x : Pos) : ℝ :=
  match k with
  | 0 => φ (‖x‖/signedRestoreScale ε 0)
  | n+1 => φ (‖x‖/signedRestoreScale ε (n+1))-φ (‖x‖/signedRestoreScale ε n)

theorem signed_restore_piece_eq_cutoff (φ : ℝ → ℝ) (ε : ℝ) (D : Pos → Pos) (k : ℕ) :
    signedRestorePiece φ ε D k = fun x => signedRestoreShellCutoff φ ε k x • D x := by
  cases k with
  | zero => rfl
  | succ k =>
    funext x
    exact (sub_smul _ _ _).symm

theorem signed_restore_shell_cutoff_jets (φ : ℝ → ℝ) (hφ : RadialCutoff φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ε : ℝ), 0 < ε → ∀ k,
      ContDiff ℝ 2 (signedRestoreShellCutoff φ ε k) ∧
      ∀ x j, j ≤ (2:ℕ) → ‖iteratedFDeriv ℝ j (signedRestoreShellCutoff φ ε k) x‖ ≤
        B*((signedRestoreScale ε k)⁻¹)^j := by
  obtain ⟨C,hC,hc⟩ := signed_incr_radial_profile_jets φ 1 2 (by norm_num)
    (by norm_num) (hφ.smooth.of_le (by simp))
    (fun r hr => (hφ.inner r hr).trans (hφ.inner 0 (by norm_num)).symm)
    (fun r hr => (hφ.outer r hr).trans (hφ.outer 2 le_rfl).symm)
  let B := 5*(1+C)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro ε hε k
  let u (k : ℕ) (x : Pos) := φ (‖x‖/signedRestoreScale ε k)
  have hu (k : ℕ) := hc (signedRestoreScale ε k) (signed_restore_scale_pos hε k)
  have huJ (k : ℕ) (x : Pos) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (u k) x‖ ≤ (1+C)*((signedRestoreScale ε k)⁻¹)^j := by
    by_cases hj₀ : j=0
    · subst j
      rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hφ.range _).1,pow_zero,mul_one]
      exact (hφ.range _).2.trans (le_add_of_nonneg_right hC)
    · exact ((hu k).2 x j (by omega) hj).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg (inv_nonneg.mpr (signed_restore_scale_pos hε k).le) _))
  cases k with
  | zero =>
    refine ⟨(hu 0).1,fun x j hj => (huJ 0 x j hj).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith)
      (pow_nonneg (inv_nonneg.mpr (signed_restore_scale_pos hε 0).le) _)
  | succ k =>
    change ContDiff ℝ 2 (u (k+1)-u k) ∧ _
    have ha := (hu (k+1)).1
    have hb := (hu k).1
    refine ⟨ha.sub hb,?_⟩
    intro x j hj
    have hj' : (j:WithTop ENat) ≤ 2 := by exact_mod_cast hj
    have hz : 0 < signedRestoreScale ε (k+1) := signed_restore_scale_pos hε _
    change ‖iteratedFDeriv ℝ j (u (k+1)-u k) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((ha.of_le hj').contDiffAt) ((hb.of_le hj').contDiffAt)]
    have he : ((signedRestoreScale ε k)⁻¹)^j =
        (2:ℝ)^j*((signedRestoreScale ε (k+1))⁻¹)^j := by
      rw [←mul_pow,signed_restore_scale_succ]
      congr 1
      field_simp [(signed_restore_scale_pos hε k).ne']
    have hh : (2:ℝ)^j ≤ 4 := by interval_cases j <;> norm_num
    refine ((norm_sub_le _ _).trans (add_le_add (huJ (k+1) x j hj) (huJ k x j hj))).trans ?_
    rw [he]
    calc
      _ ≤ (1+C)*((signedRestoreScale ε (k+1))⁻¹)^j+
          (1+C)*(4*((signedRestoreScale ε (k+1))⁻¹)^j) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh (pow_nonneg (inv_nonneg.mpr hz.le) _)) (by positivity))
      _ = _ := by unfold B; ring

end ChaosF.S7
