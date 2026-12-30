module

public import RieszChaos.ProofsB.M3.VelocityIntegrals
public import RieszChaos.ProofsB.M3.VelocityBound
public import RieszChaos.ProofsB.M3.MarkHyp

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The triangular primitive has the required measurable and bounded mixed
velocity jets. The same constant works for all radii and horizons. -/
theorem mthree_primitive_jets_actual {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 T →
      mthree_primitive_jets (shlP T h α χ r f Φ s)
        (mthree_moment_envelope α C r h Φ s) (2 * (h / r)) := by
  obtain ⟨C, hC, hvel⟩ := mthree_velocity_bound_actual hα hf hΦ hχ
  refine ⟨C, hC, ?_⟩
  intro r h s hr hrh hh1 hs
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hb := hf.toBaseProfile
  have hj := mthree_velocity_integrals hb hα hΦ hχ hC hvel hr hrh hh1 hs
  have hcap := mthree_major_cap_integral hb hΦ hC hr hh.le hh1 hs
  refine ⟨?_, ?_, ?_⟩
  · have hp := mid_primitive_joint_reg hα hb hΦ hχ hr hh
    have hm := hp.continuousOn.comp_continuous
      (show Continuous (fun q : Phase × Phase => (s,q)) by fun_prop)
      (fun _ => ⟨hs',mem_univ _⟩)
    exact hm.measurable
  · let L := fun k => h * mthree_cap α C r h k
    refine ⟨max 0 (max (L 0) (L 1)), le_max_left _ _, fun i j => ⟨?_, ?_⟩⟩
    · have hp := (hj i.1 j.1).1.2 (i.2,j.2) 0 (by decide)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hp
      exact hp.trans ((hcap i j 0).trans (le_max_of_le_right (le_max_left _ _)))
    · have h1 := hcap i j 1
      rw [mthree_major_one hr i j] at h1
      exact h1.trans (le_max_of_le_right (le_max_right _ _))
  · intro x y
    exact ⟨(hj x y).1.1, fun v w k hk =>
      ((hj x y).1.2 (v,w) (k+1) (by omega)).trans
        (mthree_major_scale hb hΦ hC hr hrh hh1 hs (x,v) (y,w) k)⟩

end RieszChaos.ProofsB
