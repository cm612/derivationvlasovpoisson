module

public import RieszChaos.ProofsB.InfoGram.VelocitySlices
public import RieszChaos.ProofsB.InfoGram.EncounterNormal

/-! # Relative velocity geometry for the opposite oscillatory slices -/

@[expose] public section
namespace RieszChaos
open Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def infoGram_axis : Pos := EuclideanSpace.single 0 (1:ℝ)

/-- The two velocity boxes keep the relative speed uniformly in [1,4].
They also keep the relative velocity nearly orthogonal to the oscillatory
axis; the resulting transverse unit normal is the measurable projection. -/
theorem infoGram_velocity_geometry (L ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1/32)
    {v v' : Pos} (hv : v ∈ infoGram_velocitySlice false L ε)
    (hv' : v' ∈ infoGram_velocitySlice true L ε) :
    let w := v-v'
    let e := infoGram_transverse infoGram_axis w
    1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ ‖e‖ = 1 ∧ ⟪e,w⟫_ℝ = 0 ∧ 3/4 ≤ ⟪infoGram_axis,e⟫_ℝ ∧
      3/4 ≤ Real.cos (L*v 0) ∧ Real.cos (L*v' 0) ≤ -3/4 := by
  let w := v-v'
  have hv₀ : v 0 ∈ Icc (-ε) ε ∧ 3/4 ≤ Real.cos (L*v 0) := by
    simpa [infoGram_sliceInterval] using hv 0
  have hv'₀ : v' 0 ∈ Icc (-ε) ε ∧ Real.cos (L*v' 0) ≤ -3/4 := by
    have h : v' 0 ∈ Icc (-ε) ε ∧ 3/4 ≤ -(Real.cos (L*v' 0)) := by
      simpa [infoGram_sliceInterval] using hv' 0
    exact ⟨h.1,by linarith [h.2]⟩
  have hv₁ : v 1 ∈ Icc (1-ε) (1+ε) := by
    simpa [infoGram_sliceInterval,show (1:Fin 3) ≠ 0 by decide] using hv 1
  have hv'₁ : v' 1 ∈ Icc (-1-ε) (-1+ε) := by
    simpa [infoGram_sliceInterval,show (1:Fin 3) ≠ 0 by decide] using hv' 1
  have hv₂ : v 2 ∈ Icc (-ε) ε := by
    simpa [infoGram_sliceInterval,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] using hv 2
  have hv'₂ : v' 2 ∈ Icc (-ε) ε := by
    simpa [infoGram_sliceInterval,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] using hv' 2
  have hw₀ : |w 0| ≤ 2*ε := by
    change |v 0-v' 0| ≤ _
    exact abs_le.mpr ⟨by linarith [hv₀.1.1,hv'₀.1.2],by linarith [hv₀.1.2,hv'₀.1.1]⟩
  have hw₂ : |w 2| ≤ 2*ε := by
    change |v 2-v' 2| ≤ _
    exact abs_le.mpr ⟨by linarith [hv₂.1,hv'₂.2],by linarith [hv₂.2,hv'₂.1]⟩
  have hw₁ : 1 ≤ w 1 ∧ w 1 ≤ 3 := by
    change 1 ≤ v 1-v' 1 ∧ v 1-v' 1 ≤ 3
    exact ⟨by linarith [hv₁.1,hv'₁.2],by linarith [hv₁.2,hv'₁.1]⟩
  have hwlow : 1 ≤ ‖w‖ := hw₁.1.trans
    ((le_abs_self _).trans (PiLp.norm_apply_le w 1))
  have hwup : ‖w‖ ≤ 4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    have h₀ : (w 0)^2 ≤ 1 := by nlinarith [abs_le.mp hw₀, sq_abs (w 0)]
    have h₂ : (w 2)^2 ≤ 1 := by nlinarith [abs_le.mp hw₂, sq_abs (w 2)]
    have h₁ : (w 1)^2 ≤ 9 := by nlinarith [hw₁.1,hw₁.2]
    linarith
  have hn : ‖infoGram_axis‖ = 1 := by simp [infoGram_axis]
  have hiv : ⟪infoGram_axis,w⟫_ℝ = w 0 := by
    rw [infoGram_axis,EuclideanSpace.inner_single_left]
    simp
  have hsmall : |⟪infoGram_axis,w⟫_ℝ| ≤ ‖w‖/8 := by rw [hiv]; linarith
  exact ⟨hwlow,hwup,infoGram_transverse_properties infoGram_axis w hn (by linarith) hsmall |>.1,
    (infoGram_transverse_properties infoGram_axis w hn (by linarith) hsmall).2.1,
    (infoGram_transverse_properties infoGram_axis w hn (by linarith) hsmall).2.2,hv₀.2,hv'₀.2⟩

end RieszChaos
