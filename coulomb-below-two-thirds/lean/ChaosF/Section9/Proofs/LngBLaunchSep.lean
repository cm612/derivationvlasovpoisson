module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Separation of launch velocities for nearby regular labels (L10132–10141) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_launch_sep (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f)
    (i j : Fin N) (hout : j ∉ grp D i) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (hclose : D.r u i j ≤ 20 * sc (xT + xr) N)
    (hi : ∀ v ∈ Icc 0 u, ‖(D.γ v i).2 - (D.γ 0 i).2‖ ≤ sc xr N)
    (hj : ∀ v ∈ Icc 0 u, ‖(D.γ v j).2 - (D.γ 0 j).2‖ ≤ sc xr N) :
    10 * sc xr N < ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have ht : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  have htr : sc (xT + xr) N = sc xT N * sc xr N := Real.rpow_add hn _ _
  by_contra! hslow
  let X := fun v => (D.γ v i).1 - (D.γ v j).1
  let V := fun v => (D.γ v i).2 - (D.γ v j).2
  have hder (v) (hv : v ∈ Icc 0 u) : HasDerivWithinAt X (V v) (Icc 0 u) v := by
    have hs : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
    have hpos (l) := (hD.system.position l (Finset.mem_univ _) v (hs hv)).mono hs
    exact (hpos i).sub (hpos j)
  have hvel (v) (hv : v ∈ Icc 0 u) : ‖V v‖ ≤ 12 * sc xr N := by
    have h := norm_sub_le_norm_sub_add_norm_sub (D.γ v i).2 (D.γ 0 i).2 (D.γ v j).2
    have h' := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 i).2 (D.γ 0 j).2 (D.γ v j).2
    rw [norm_sub_rev (D.γ 0 j).2] at h'
    unfold V
    linarith [hi v hv, hj v hv]
  have hmove := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hvel (convex_Icc 0 u)
    (show u ∈ Icc 0 u from ⟨hu.1,le_rfl⟩) (show (0 : ℝ) ∈ Icc 0 u from ⟨le_rfl,hu.1⟩)
  rw [Real.norm_eq_abs, zero_sub, abs_neg, abs_of_nonneg hu.1] at hmove
  have hlaunch : ‖X 0‖ ≤ 200 * sc (xT + xr) N := by
    have hbound := mul_le_mul_of_nonneg_left (hu.2.trans hD.range.2) (by positivity : 0 ≤ 12 * sc xr N)
    change ‖X u‖ ≤ _ at hclose
    rw [htr] at hclose ⊢
    have htri := norm_sub_le_norm_sub_add_norm_sub (X 0) (X u) (0 : Pos)
    simp only [sub_zero] at htri
    nlinarith [mul_pos ht hr]
  have hne : i ≠ j := fun e => hout (e ▸ lngA_grp_self D i)
  have hadj : (linkG D).Adj i j := by
    rw [linkG, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨hlaunch, by linarith⟩⟩
  exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩)

end ChaosF.Proofs
