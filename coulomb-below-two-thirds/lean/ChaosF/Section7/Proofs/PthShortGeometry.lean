module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.MissPath

/-! # Comparing the locations of a retained target during a short step -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

def pth_short_close (C : Finset Pos) (i : Fin N) : Prop :=
  ∃ b, ∃ v ∈ C, ‖(Z (L.I.from' b) i).1 - v‖ ≤ logScale N ^ 3 * L.I.h / 2

def pth_short_drop (C : Finset Pos) (i j : Fin N) : Prop :=
  pth_short_close L Z C i ∨ pth_short_close L Z C j

def pth_short_far (C : Finset Pos) (i : Fin N) := ¬ pth_short_close L Z C i

theorem pth_short_gap (a X x v : Pos) {M h : ℝ} (hh : 0 < h) (hm : 8 ≤ M)
    (hmv : ‖a-X‖ ≤ M*h/8) (hv : ‖x-v‖ ≤ h) (hx : M*h/2 < ‖X-v‖) :
    h ≤ ‖a-x‖ ∧ ‖X-x‖ ≤ 2*‖a-x‖ := by
  have h₀ := mul_le_mul_of_nonneg_right hm hh.le
  have h₁ := norm_sub_le_norm_sub_add_norm_sub X x v
  have h₂ := norm_sub_le_norm_sub_add_norm_sub X a x
  rw [norm_sub_rev X a] at h₂
  constructor <;> linarith

theorem pth_short_move {χ : ℝ → ℝ} (hE : F.E.Good pad Cf cf)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h) (hlog : 2 + logScale N^2 + Cf ≤ logScale N^3/8)
    (b : Bool) (i : Fin N) (hi : i ∈ S) (t : ℝ) (hu : t ∈ Icc L.I.a L.I.b) :
    ‖(Z t i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N^3 * L.I.h/8 ∧
    ∀ a, ‖(L.I.ref F.E Z a t i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N^3 * L.I.h/8 := by
  let X := (Z (L.I.from' b) i).1
  have hbd := (miss_reference_move L.I F.E Z hE ht hh b i t hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((h.tests b).visits.speed i hi)
      (mul_le_of_le_one_right hE.data.C_pos.le hh₁)) hh.le)
  have ha (a) := (h.list.contact.error i ((h.tests b).sub hi) t hu a).trans hd
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub (Z t i).1 (L.I.ref F.E Z b t i).1 X).trans
    (add_le_add (ha b) hbd)
  have h₂ := mul_le_mul_of_nonneg_right hlog hh.le
  refine ⟨h₁.trans (by linarith),?_⟩
  intro a
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z t i).1 _).trans ?_
  rw [norm_sub_rev _ (Z t i).1]
  exact (add_le_add (ha a) h₁).trans (by linarith)

end ChaosF.Proofs
