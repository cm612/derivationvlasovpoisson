module

public import ChaosF.Section7.RestartDefs

/-! # A common ball for the two reference separations and the varied separation -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_regular_ball {x y u v : Pos} {R : ℝ} (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ R/8) (hv : ‖v‖ ≤ R/8)
    (X : Pos) (hX : X = x ∨ X = y) (hd : ‖x-y‖ ≤ (R+‖X‖)/4) :
    ‖x + u - v - X‖ ≤ (R+‖X‖)/2 ∧ ‖y-X‖ ≤ (R+‖X‖)/2 := by
  have hx : ‖x-X‖ ≤ (R+‖X‖)/4 := by
    rcases hX with rfl|rfl
    · rw [sub_self,norm_zero]; positivity
    · exact hd
  constructor
  · rw [show x + u - v - X = x-X+(u-v) by abel]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le u v,norm_nonneg X]
  · rcases hX with rfl|rfl
    · rw [norm_sub_rev]; linarith [norm_nonneg X]
    · rw [sub_self,norm_zero]; positivity

theorem pth_regular_sep {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N}
    {S : Finset (Fin N)} {i j k : Fin N} {K c A : ℝ} (hR : 0 ≤ scRf N)
    (hA : 0 < A) (hc : c ≤ 1 / (8 * A)) (hr : RegPair F L Z K c S i j)
    (hk : k ∈ (S.erase i).erase j) (back : Bool) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (hflow : ∀ l, ‖(F.path L.I.b (Z L.I.b) l t).1 - (F.path L.I.a (Z L.I.a) l t).1‖ ≤
      scTau N * (A * dvv F L Z l)) :
    ‖(F.rel L.I.a (Z L.I.a) i k t).1 - (F.rel L.I.b (Z L.I.b) i k t).1‖ ≤
      (scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1‖)/4 := by
  let X := (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1
  have hR' : 0 ≤ scRf N + ‖X‖ := by positivity
  have hc' : A*c ≤ 1/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*A)).mp hc
    linarith
  have hk' := Finset.mem_erase.mp hk
  have hk'' := Finset.mem_erase.mp hk'.2
  have hthird := hr.third i (by simp) k hk''.2 hk''.1 hk'.1 back t ht
  have hbound (l : Fin N) {B : ℝ} (hB : 0 ≤ B) (hb : scTau N * dvv F L Z l ≤ c * B) :
      ‖(F.path L.I.b (Z L.I.b) l t).1 - (F.path L.I.a (Z L.I.a) l t).1‖ ≤ (1/8) * B := by
    refine (hflow l).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hb hA.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc' hB)
  have hi := hbound i hR hr.small.1
  have hk₁ := hbound k hR' hthird
  rw [norm_sub_rev]
  simp only [Pred.rel,Prod.fst_sub]
  rw [show ∀ a b c d : Pos, a - b - (c - d) = a - c - (b - d) by intros; abel]
  refine (norm_sub_le _ _).trans ((add_le_add hi hk₁).trans ?_)
  change _ ≤ (scRf N + ‖X‖)/4
  linarith [norm_nonneg X]

end ChaosF.Proofs
