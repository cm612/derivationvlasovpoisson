module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.MissPath

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

/-- At each step time the total position deviation of the omitted labels,
including one step length per label, is controlled by the omitted budget. -/
theorem arr_step_dev {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    {pad Cf cf κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}
    (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (b : Bool) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
    (∑ k ∈ Sᶜ, (L.I.h + ‖(Z u k).1 - (L.I.ref F.E Z b u k).1‖)) ≤
      (2 + |Cf|) * L.I.h * (Λ₁ * L.I.P) := by
  let s := L.I.from' b
  let V := fun k : Fin N => ∫ t in L.I.a..L.I.b, ‖(Z t k).2‖
  let A := fun k : Fin N => 1 + ‖(Z s k).2‖ + L.I.h⁻¹ * V k
  let H := L.I.h
  have hV (k : Fin N) : 0 ≤ V k :=
    intervalIntegral.integral_nonneg ht.order (fun _ _ => norm_nonneg _)
  have hA (k : Fin N) : 1 ≤ A k := by
    dsimp only [A]
    linarith only [norm_nonneg (Z s k).2, mul_nonneg (inv_nonneg.mpr hh.le) (hV k)]
  have hcoef : 0 ≤ (2 + |Cf|) * H := mul_nonneg (by positivity) hh.le
  have hpoint (k : Fin N) : H + ‖(Z u k).1 - (L.I.ref F.E Z b u k).1‖ ≤
      (2 + |Cf|) * H * A k := by
    have hp := miss_physical_move F.E Z h.sol L.I.a L.I.b s u (miss_from_mem ht b) hu k
    have hr := miss_reference_move L.I F.E Z hE ht hh b k u hu
    have htri : ‖(Z u k).1 - (L.I.ref F.E Z b u k).1‖ ≤
        ‖(Z u k).1 - (Z s k).1‖ + ‖(L.I.ref F.E Z b u k).1 - (Z s k).1‖ := by
      rw [show (Z u k).1 - (L.I.ref F.E Z b u k).1 =
        ((Z u k).1 - (Z s k).1) - ((L.I.ref F.E Z b u k).1 - (Z s k).1) by abel]
      exact norm_sub_le _ _
    have hAH : H * A k = H + H * ‖(Z s k).2‖ + V k := by
      dsimp only [H, A]
      field_simp [hh.ne']
    have hCf : Cf * H ≤ |Cf| :=
      (mul_le_of_le_one_right hE.data.C_pos.le hh₁).trans (le_abs_self _)
    have hHV := mul_le_mul_of_nonneg_left hCf hh.le
    have hHA : H ≤ H * A k := le_mul_of_one_le_right hh.le (hA k)
    calc
      _ ≤ H + (V k + H * (‖(Z s k).2‖ + Cf * H)) :=
        add_le_add le_rfl (htri.trans (add_le_add hp hr))
      _ ≤ H * A k + H * |Cf| := by
        rw [hAH]
        linarith only [hHV]
      _ ≤ H * A k + |Cf| * (H * A k) := by
        rw [mul_comm H |Cf|]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hHA (abs_nonneg _))
      _ ≤ _ := by
        have hnonneg := mul_nonneg hh.le (zero_le_one.trans (hA k))
        linarith only [hnonneg]
  calc
    _ ≤ ∑ k ∈ Sᶜ, (2 + |Cf|) * H * A k := Finset.sum_le_sum fun k _ => hpoint k
    _ = (2 + |Cf|) * H * ∑ k ∈ Sᶜ, A k := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.omitted b) hcoef

end ChaosF.Proofs
