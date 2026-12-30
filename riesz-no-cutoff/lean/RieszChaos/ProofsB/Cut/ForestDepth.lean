module

public import RieszChaos.ProofsB.Cut.TreePreimageForest
public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Bound the largest displacement by the largest output increment.
The error allowance can depend on the depth but never on N. -/
theorem cut_forest_depth {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    (X : Fin N → Pos) (Y : ι → Pos) (D : ℝ) (hD : 0 ≤ D)
    (hroot : ∀ k, T.depth k = 0 → X k = 0)
    (hmax : D ≤ ‖fun a => X (T.child a)‖)
    (hstep : ∀ a, ‖Y a - (X (T.child a) - X (T.parent (T.child a)))‖ ≤
      2 * (1 / (4 * 4^m)) * D) :
    D ≤ 2 * 4^m * ‖Y‖ := by
  let E := ‖Y‖ + 2 * (1 / (4 * 4^m)) * D
  have hE : 0 ≤ E := by unfold E; positivity
  have hb (k : Fin N) (hk : 0 < T.depth k) :
      ‖X k‖ ≤ 3 * ‖X (T.parent k)‖ + E := by
    obtain ⟨a,rfl⟩ := T.cover k hk
    have he := hstep a
    rw [norm_sub_rev] at he
    have hm := norm_le_norm_sub_add (X (T.child a) - X (T.parent (T.child a))) (Y a)
    have hn := norm_le_norm_sub_add (X (T.child a)) (X (T.parent (T.child a)))
    have hy : ‖Y a‖ ≤ ‖Y‖ := norm_le_pi_norm Y a
    unfold E
    linarith only [he,hm,hn,hy,norm_nonneg (X (T.parent (T.child a)))]
  have hdep := cut_tree_preimage_depth T.depth T.parent (fun k => ‖X k‖) hE
    (fun k hk => by rw [hroot k hk,norm_zero]) T.lower hb
  have hmul : D ≤ 4^m * E := by
    refine hmax.trans ((pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ 4^m * E)).mpr ?_)
    intro a
    exact (hdep _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (T.bound _)) hE)
  have hid : 4^m * E = 4^m * ‖Y‖ + D/2 := by
    unfold E
    rw [mul_add]
    congr 1
    field_simp
    ring
  linarith only [hid,hmul]

end RieszChaos.ProofsB
