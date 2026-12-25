module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7

/-- Two relative positions within half their cutoff radii of a common physical position have
comparable cutoff radii. -/
theorem pth_large_radius_point {ε : ℝ} {p x y : Pos}
    (hx : ‖p-x‖ ≤ (1/2 : ℝ) * max ε ‖x‖)
    (hy : ‖p-y‖ ≤ (1/2 : ℝ) * max ε ‖y‖) : max ε ‖x‖ ≤ 3 * max ε ‖y‖ := by
  have hxn : 0 ≤ max ε ‖x‖ := (norm_nonneg _).trans (le_max_right _ _)
  have hyn : 0 ≤ max ε ‖y‖ := (norm_nonneg _).trans (le_max_right _ _)
  have hxp : ‖x‖ ≤ ‖p‖ + ‖p-x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le p (p-x)
  have hyp : ‖p‖ ≤ ‖y‖ + ‖p-y‖ := by
    have h := norm_sub_le y (y-p)
    rwa [sub_sub_cancel, norm_sub_rev y p] at h
  have hlow : max ε ‖x‖ ≤ max ε ‖p‖ + (1/2 : ℝ) * max ε ‖x‖ := by
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) ?_
    exact hxp.trans (add_le_add (le_max_right _ _) hx)
  have hupp : max ε ‖p‖ ≤ (3/2 : ℝ) * max ε ‖y‖ := by
    apply max_le
    · linarith only [le_max_left ε ‖y‖, hyn]
    · linarith only [hyp, hy, le_max_right ε ‖y‖]
  linarith

/-- The opposite launch changes the impact radius by at most a factor of three. -/
theorem pth_large_radius {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (i j : Fin N)
    (hab : L.I.a ≤ L.I.b)
    (hrel : ∀ back, ∀ u ∈ Icc L.I.a L.I.b,
      ‖((Z u i).1 - (Z u j).1) - ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u j).1)‖ ≤
        (1 / 2 : ℝ) * max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u j).1‖)
    (b b' : Bool) :
    L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) ≤
      3 * L.I.pr F.E b' (Z (L.I.from' b') i) (Z (L.I.from' b') j) := by
  let ρ := fun back u => max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u j).1‖
  let J := Icc L.I.a L.I.b
  have hbb : BddBelow (ρ b '' J) := by
    refine ⟨F.E.ε N, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact le_max_left _ _
  have hne : (ρ b' '' J).Nonempty := (nonempty_Icc.mpr hab).image (ρ b')
  change sInf (ρ b '' J) ≤ 3 * sInf (ρ b' '' J)
  have hdiv : sInf (ρ b '' J) / 3 ≤ sInf (ρ b' '' J) := by
    apply le_csInf hne
    rintro _ ⟨u, hu, rfl⟩
    apply (div_le_iff₀ (by norm_num)).mpr
    have hpt : ρ b u ≤ 3 * ρ b' u := pth_large_radius_point (hrel b u hu) (hrel b' u hu)
    simpa only [mul_comm] using (csInf_le hbb ⟨u, hu, rfl⟩).trans hpt
  simpa only [mul_comm] using (div_le_iff₀ (by norm_num)).mp hdiv

end ChaosF.Proofs
