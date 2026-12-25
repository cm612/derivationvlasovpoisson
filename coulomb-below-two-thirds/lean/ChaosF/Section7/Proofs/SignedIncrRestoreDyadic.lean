module

public import ChaosF.Section7.SignedDefs

@[expose] public section
namespace ChaosF.S7
open S6

/-- The scale of a dyadic shell, beginning at the physical core radius. -/
noncomputable def signedRestoreScale (ε : ℝ) (k : ℕ) : ℝ := 2^k*ε

noncomputable def signedRestorePrefix (φ : ℝ → ℝ) (ε : ℝ) (D : Pos → Pos)
    (k : ℕ) (x : Pos) : Pos := φ (‖x‖/signedRestoreScale ε k) • D x

/-- The first piece contains the core and each following piece is
identically zero around the origin. -/
noncomputable def signedRestorePiece (φ : ℝ → ℝ) (ε : ℝ) (D : Pos → Pos)
    (k : ℕ) : Pos → Pos :=
  match k with
  | 0 => signedRestorePrefix φ ε D 0
  | n+1 => signedRestorePrefix φ ε D (n+1)-signedRestorePrefix φ ε D n

theorem signed_restore_scale_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    0 < signedRestoreScale ε k := by unfold signedRestoreScale; positivity

theorem signed_restore_scale_succ (ε : ℝ) (k : ℕ) :
    signedRestoreScale ε (k+1) = 2*signedRestoreScale ε k := by
  unfold signedRestoreScale
  rw [pow_succ]
  ring

theorem signed_restore_dyadic_telescope (φ : ℝ → ℝ) (ε : ℝ) (D : Pos → Pos) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), signedRestorePiece φ ε D k) = signedRestorePrefix φ ε D n := by
  induction n with
  | zero => simp [signedRestorePiece]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    change signedRestorePrefix φ ε D k+(signedRestorePrefix φ ε D (k+1)-signedRestorePrefix φ ε D k)=_
    abel

theorem signed_restore_dyadic_sum (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (ε ρ : ℝ) (hε : 0 < ε) (D : Pos → Pos) (n : ℕ)
    (hn : ρ ≤ signedRestoreScale ε n) (hD : ∀ x, ρ < ‖x‖ → D x=0) :
    (∑ k ∈ Finset.range (n+1), signedRestorePiece φ ε D k) = D := by
  rw [signed_restore_dyadic_telescope]
  funext x
  unfold signedRestorePrefix
  by_cases hx : ‖x‖ ≤ ρ
  · rw [hφ.inner _ ((div_le_one₀ (signed_restore_scale_pos hε n)).2 (hx.trans hn)),one_smul]
  · rw [hD x (lt_of_not_ge hx),smul_zero]

theorem signed_restore_dyadic_support (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (ε : ℝ) (hε : 0 < ε) (D : Pos → Pos) (k : ℕ) (x : Pos)
    (hx : 2*signedRestoreScale ε k < ‖x‖) : signedRestorePiece φ ε D k x=0 := by
  have hz (i : ℕ) (hi : 2*signedRestoreScale ε i ≤ ‖x‖) : signedRestorePrefix φ ε D i x=0 := by
    unfold signedRestorePrefix
    rw [hφ.outer _ ((le_div_iff₀ (signed_restore_scale_pos hε i)).2 hi),zero_smul]
  cases k with
  | zero => exact hz 0 hx.le
  | succ k =>
    change signedRestorePrefix φ ε D (k+1) x - signedRestorePrefix φ ε D k x=0
    rw [hz (k+1) hx.le,hz k ?_,sub_zero]
    rw [signed_restore_scale_succ] at hx
    linarith only [hx,signed_restore_scale_pos hε k]

theorem signed_restore_dyadic_inner (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (ε : ℝ) (hε : 0 < ε) (D : Pos → Pos) (k : ℕ) (x : Pos)
    (hx : ‖x‖ ≤ signedRestoreScale ε k) : signedRestorePiece φ ε D (k+1) x=0 := by
  have hone (i : ℕ) (hi : ‖x‖ ≤ signedRestoreScale ε i) :
      signedRestorePrefix φ ε D i x=D x := by
    unfold signedRestorePrefix
    rw [hφ.inner _ ((div_le_one₀ (signed_restore_scale_pos hε i)).2 hi),one_smul]
  change signedRestorePrefix φ ε D (k+1) x - signedRestorePrefix φ ε D k x=0
  rw [hone (k+1) ?_,hone k hx,sub_self]
  rw [signed_restore_scale_succ]
  linarith only [hx,signed_restore_scale_pos hε k]

end ChaosF.S7
