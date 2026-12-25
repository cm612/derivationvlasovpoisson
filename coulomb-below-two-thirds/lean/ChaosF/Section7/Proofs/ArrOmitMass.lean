module

public import ChaosF.Section7.Proofs.ArrOmitKernel
public import ChaosF.Section7.Proofs.PthOmitMass

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

/-- The omitted-source shell mass controls a kernel evaluated on the nearby array. -/
theorem arr_omit_mass {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (w : Phase) (R : Finset ℝ) {Bs : ℕ → ℝ} (hK : IsTrunc Bs (scRf N) F.KR)
    (hR : 0 < scRf N) (hpos : ∀ r ∈ R, 0 < r) (hone : 1 ∈ R)
    (hcover : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ r ∈ R, x ≤ r ∧ r ≤ 2 * max (scRf N) x)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) (v : Pos)
    (hv : ‖((F.path (L.I.from' b) X i t).1 - (F.E.φ t (L.I.from' b) w).1) - v‖ ≤
      3 * scRf N) :
    ‖F.KR v‖ ≤ 64 * max 1 (Bs 0) * pth_omit_mass F L b X R w i := by
  classical
  let x := (F.path (L.I.from' b) X i t).1 - (F.E.φ t (L.I.from' b) w).1
  have hex : ∃ r ∈ R, pth_omit_hit F L b X w r i ∧ r ≤ 2 * max (scRf N) ‖x‖ := by
    by_cases hx : ‖x‖ ≤ 1
    · obtain ⟨r, hr, hxr, hcomp⟩ := hcover _ (norm_nonneg x) hx
      exact ⟨r, hr, Or.inr ⟨t, ht, hxr⟩, hcomp⟩
    · refine ⟨1, hone, Or.inl rfl, ?_⟩
      linarith only [lt_of_not_ge hx, le_max_right (scRf N) ‖x‖]
  obtain ⟨r, hr, hhit, hcomp⟩ := hex
  have hmass : (r ^ 2)⁻¹ ≤ pth_omit_mass F L b X R w i := by
    unfold pth_omit_mass
    calc
      _ = (if pth_omit_hit F L b X w r i then (r ^ 2)⁻¹ else 0) :=
        (ite_eq_left hhit).symm
      _ ≤ _ := by
        apply Finset.single_le_sum _ hr
        intro r' _
        split
        · exact inv_nonneg.mpr (sq_nonneg r')
        · exact le_rfl
  calc
    _ ≤ 64 * max 1 (Bs 0) / r ^ 2 := arr_omit_kernel hK hR x v hv r (hpos r hr) hcomp
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)

end ChaosF.Proofs
