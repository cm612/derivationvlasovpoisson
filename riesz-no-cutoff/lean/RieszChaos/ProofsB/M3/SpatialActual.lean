module

public import RieszChaos.ProofsB.M3.SpatialTime
public import RieszChaos.ProofsB.M3.SpatialIntegral
public import RieszChaos.ProofsB.M3.SpatialScaleFlow
public import RieszChaos.ProofsB.M3.SpatialHyp
public import RieszChaos.ProofsB.M3.Advected

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option maxHeartbeats 500000 in
/-- The spatial jet package for the actual triangular shell primitive. -/
theorem mthree_spatial_actual {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    mthree_spatial_pointwise α T f Φ χ := by
  obtain ⟨C, hC, hpoint⟩ := mthree_spatial_flow_shell hα hf hχ hΦ
  refine ⟨1, one_pos, C, hC, ?_⟩
  intro r h s hr hrh hh1 hs p g D
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hb := hf.toBaseProfile
  obtain ⟨Q,hQ,hcap,hBi,hE⟩ := mthree_spatial_time hb hΦ hC hr hh.le hh1 hs
  let F := mthree_advected T α χ r f Φ s
  let B := mthree_spatial_bound α C r Φ s
  let L := 2 * (h / r)
  have hL : 0 ≤ L := by unfold L; positivity
  have hjet (u : ℝ) (hu : u ∈ Icc 0 h) (i j : Phase) :
      let q := fun z => F u z j
      let G := fun v : Pos => fderiv ℝ (fun a : Pos => q (a,v)) i.1
      ContDiff ℝ 3 q ∧ ‖q i‖ ≤ r * B i j u ∧ ‖G i.2‖ ≤ B i j u ∧
        ‖fderiv ℝ G i.2‖ ≤ L * B i j u := by
    have ht : s+u ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 (hu.2.trans hh1)⟩
    simp only [F, mthree_advected, micClamp_of_mem ht]
    exact hpoint r h s u hr hrh hh1 hs hu i j
  have hF := mthree_advected_continuous hb hα hΦ hχ hr hs'
  have hP (u : ℝ) (hu : u ∈ Icc 0 h) (i j : Phase) : ‖F u i j‖ ≤ r * Q :=
    (hjet u hu i j).2.1.trans (mul_le_mul_of_nonneg_left (hcap u hu i j) hr.le)
  have hmF (j : Phase) := hF.measurable.comp (show Measurable
    (fun q : ℝ × Phase => (q.1,q.2,j)) by fun_prop)
  have hj (x : Pos) (j : Phase) := mthree_spatial_integral (F := fun u i => F u i j)
    (B := fun u i => B i j u) hh hL
    (hmF j)
    (fun u hu => (hjet u hu 0 j).1) (fun u hu i => hP u hu i j)
    (fun u hu i => hcap u hu i j) (fun i => hBi i j)
    (fun u hu a v => (hjet u hu (a,v) j).2.2) x
  have hpd (v : Pos) (j : Phase) : Differentiable ℝ (fun a : Pos => p (a,v) j) :=
    (hj 0 j).1 v
  have hgc (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos => g (x,v) j) :=
    (hj x j).2.1
  have hpm : Measurable (Function.uncurry p) := by
    have hp := mid_primitive_joint_reg hα hb hΦ hχ hr hh
    have hm := hp.continuousOn.comp_continuous
      (show Continuous (fun q : Phase × Phase => (s,q)) by fun_prop)
      (fun _ => ⟨hs',mem_univ _⟩)
    exact hm.measurable
  let R := fun (a : Pos × Phase) (x : Pos) => p (x,a.1) a.2
  have hRm0 := hpm.comp (show Measurable (fun z : (Pos × Phase) × Pos =>
    ((z.2,z.1.1),z.1.2)) by fun_prop)
  have hRm : Measurable (Function.uncurry R) := hRm0
  have hgm0 := (mthree_measurable_fderiv (f := R) hRm (fun a => hpd a.1 a.2)).comp
    (show Measurable (fun q : Phase × Phase => ((q.1.2,q.2),q.1.1)) by fun_prop)
  have hgm : Measurable (Function.uncurry g) := hgm0
  have hDm := mthree_measurable_first_velocity (p := g) hgm
    (fun x j => (hgc x j).differentiable one_ne_zero)
  have hg (i j : Phase) : ‖g i j‖ ≤ mthree_spatial_envelope α C r h Φ s i j :=
    ((hj i.1 j).2.2 i.2).1
  have hD (i j : Phase) : ‖D i j‖ ≤ L * mthree_spatial_envelope α C r h Φ s i j :=
    ((hj i.1 j).2.2 i.2).2
  refine ⟨hpd,hpm,hgm,hgc,hDm,?_,hg,hD⟩
  refine ⟨h*(r*Q),h*Q,L*(h*Q),by positivity,by positivity,by positivity,?_,
    fun i j => (hg i j).trans (hE i j),
    fun i j => (hD i j).trans (mul_le_mul_of_nonneg_left (hE i j) hL)⟩
  intro i j
  change ‖∫ u in (0:ℝ)..h, (1 - u/h) • F u i j‖ ≤ _
  have he : h*(r*Q) = ∫ _ in (0:ℝ)..h, r*Q := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [he]
  apply intervalIntegral.norm_integral_le_of_norm_le hh.le _ intervalIntegrable_const
  refine ae_of_all _ fun u hu => ?_
  have h₀ := div_nonneg hu.1.le hh.le
  have h₁ := (div_le_one hh).mpr hu.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
    (hP u (Ioc_subset_Icc_self hu) i j)

end RieszChaos.ProofsB
