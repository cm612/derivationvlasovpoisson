module

public import ChaosF.Section9.Proofs.LngCPartTrack

/-! # A physical encounter gives a tube visit after restarting -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block sc ref)
open S9 Set

variable {N : ℕ}

private theorem lngC_part_triangle (hN : 2 ≤ N) (h8 : 8 ≤ sc lngC_part_δ N)
    (x y x' y' : Pos) (e : ℝ) (h : ‖x-y‖ ≤ sc (e+2*lngC_part_δ) N)
    (hx : ‖x-x'‖ ≤ 2*sc (e+2*lngC_part_δ) N)
    (hy : ‖y-y'‖ ≤ 2*sc (e+2*lngC_part_δ) N) :
    ‖x'-y'‖ ≤ sc (e+4*lngC_part_δ) N := by
  refine le_trans ?_ (lngC_part_absorb hN h8
    (show lngC_part_δ+(e+2*lngC_part_δ) ≤ e+4*lngC_part_δ by linarith [lngC_part_δ_pos]))
  rw [norm_sub_rev x x'] at hx
  linarith only [h, hx, hy, norm_sub_le_norm_sub_add_norm_sub x' x y',
    norm_sub_le_norm_sub_add_norm_sub x y y', dps_sc_pos hN (e+2*lngC_part_δ)]

private theorem lngC_part_width (hN : 2 ≤ N) {l a r w : ℝ}
    (hl : l ≤ 2*sc (xT-r) N) (hw : w ≤ a+r) :
    l * sc (-a+2*lngC_part_δ) N ≤ 2 * sc (xT-w+2*lngC_part_δ) N := by
  refine (mul_le_mul_of_nonneg_right hl (dps_sc_pos hN _).le).trans ?_
  rw [mul_assoc, lngC_part_mul hN]
  exact mul_le_mul_of_nonneg_left (dps_sc_mono (by omega) (by linarith only [hw])) (by norm_num)

theorem lngC_part_tube (hN : 2 ≤ N) (h8 : 8 ≤ sc lngC_part_δ N)
    {D : Block N} (hf : lngC_PartFlow D) {i j : Fin N} {a b x u s t r q w : ℝ}
    (h : lngC_PartTouch D a b x i j u) (hs : s ∈ Icc 0 u) (ht : t ∈ Icc 0 u)
    (his : u-s ≤ 2*sc (xT-r) N) (hjt : u-t ≤ 2*sc (xT-q) N)
    (hwa : w ≤ a+r) (hwb : w ≤ b+q) (hcore : xb ≤ xT-w)
    (hxa : x ≤ a) (hxb : x ≤ b) :
    let z := D.φ (D.t₀+u) (D.t₀+s) (D.γ s i)
    let z' := D.φ (D.t₀+u) (D.t₀+t) (D.γ t j)
    ‖z.1-z'.1‖ ≤ sc (xT-w+4*lngC_part_δ) N ∧ ‖z.2-z'.2‖ ≤ sc (-x+4*lngC_part_δ) N := by
  intro z z'
  obtain ⟨hu,hi,hj,hr,hv⟩ := h
  obtain ⟨hi₁,hi₂⟩ := hf.restart i u a hu hi s hs
  obtain ⟨hj₁,hj₂⟩ := hf.restart j u b hu hj t ht
  have hspeed (e : ℝ) (he : x ≤ e) : sc (-e+2*lngC_part_δ) N ≤ 2*sc (-x+2*lngC_part_δ) N :=
    (dps_sc_mono (by omega) (show -e+2*lngC_part_δ ≤ -x+2*lngC_part_δ by linarith only [he])).trans
      (le_mul_of_one_le_left (dps_sc_pos hN _).le (by norm_num))
  exact ⟨lngC_part_triangle hN h8 _ _ _ _ _
    (hr.trans (dps_sc_mono (by omega) (by linarith only [hcore,lngC_part_δ_pos])))
    (hi₁.trans (lngC_part_width hN his hwa)) (hj₁.trans (lngC_part_width hN hjt hwb)),
    lngC_part_triangle hN h8 _ _ _ _ _ hv (hi₂.trans (hspeed a hxa)) (hj₂.trans (hspeed b hxb))⟩

end ChaosF.Proofs
