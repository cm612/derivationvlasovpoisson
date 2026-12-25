module

public import ChaosF.Section7.RestartDefs

/-! # A far reference pair lies outside the radial cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_ref_far {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : Bool) (i j : Fin N)
    (hD : 0 < dPlus L.I.h N) (hab : L.I.a ≤ L.I.b)
    (hf : ∀ u ∈ Icc L.I.a L.I.b,
      dPlus L.I.h N ≤ ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖) :
    (∫ u in L.I.a..L.I.b, charge N *
      ‖radialForce χ (F.E.K N) (dPlus L.I.h N / 4)
        ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) = 0 := by
  rw [← intervalIntegral.integral_zero (a := L.I.a) (b := L.I.b)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu' : u ∈ Icc L.I.a L.I.b := by simpa only [uIcc_of_le hab] using hu
  have hratio : 2 ≤ ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖ / (dPlus L.I.h N / 4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hf u hu'])
  simp only [radialForce, hχ.outer _ hratio, zero_smul, norm_zero, mul_zero]

theorem pth_ref_far_sep {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (b : Bool) (i j : Fin N) (hε : F.E.ε N ≤ dPlus L.I.h N)
    (hfar : ¬ L.I.near F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    ∀ u ∈ Icc L.I.a L.I.b, dPlus L.I.h N ≤
      ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖ := by
  intro u hu
  have hpr : L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) ≤
      max (F.E.ε N) ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖ := by
    apply csInf_le
    · refine ⟨F.E.ε N, ?_⟩
      intro a ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact le_max_left _ _
    · exact ⟨u, hu, rfl⟩
  have hstrict := (lt_of_not_ge hfar).trans_le hpr
  exact ((lt_max_iff.mp hstrict).resolve_left (not_lt_of_ge hε)).le

end ChaosF.Proofs
