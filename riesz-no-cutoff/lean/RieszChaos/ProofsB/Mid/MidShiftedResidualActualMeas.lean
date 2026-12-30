module
public import RieszChaos.ProofsB.Mid.MidShiftedDensityMeas
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidRetainedFirstRow
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas
public import RieszChaos.ProofsB.IndDBnd0
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Actual measurable representative of the shifted residual,
expressed using the globally clamped correction. -/
noncomputable def midPhysicalE2Density {N : ℕ} (α T : ℝ) (f : ℝ→Phase→ℝ) (Φ : ℝ→ℝ→Phase→Phase) (χ : ℝ→ℝ) (sc : MidScales)
    (s : ℝ) (X : Config N) : ℝ :=
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let A := midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ s
  let F := micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s
  let U (i k : Phase) := (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k
  let R := centredKernel α f χ (sc.B N) (sc.c N) (sc.nu N) Φ s s
  (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity α f s p A F U R X)

/-- Abstract fixed-time slice of joint continuity. -/
theorem mid_continuous_time_slice {E : Type} [TopologicalSpace E] (F : ℝ→Phase→Phase→E) {I : Set ℝ}
    (hF : ContinuousOn (fun q : ℝ×Phase×Phase=>F q.1 q.2.1 q.2.2) (I ×ˢ (univ : Set (Phase×Phase))))
    {s : ℝ} (hs : s∈I) : Continuous (Function.uncurry (F s)) := by
  change Continuous ((fun q : ℝ×Phase×Phase=>F q.1 q.2.1 q.2.2) ∘ (fun q : Phase×Phase=>(s,q)))
  exact hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)

theorem mid_physical_E2_p_continuous {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Continuous (Function.uncurry (shlP T (sc.h N) α χ (sc.r N) f Φ s)) := by
  obtain ⟨hr,hh,_,_,_,_,_,_⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hp0 := mid_primitive_joint_reg hα hb hframe hχ hr hh
  exact mid_continuous_time_slice (shlP T (sc.h N) α χ (sc.r N) f Φ) hp0.continuousOn hs'

theorem mid_physical_E2_A_continuous {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Continuous (Function.uncurry (midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ s)) := by
  obtain ⟨_,_,_,hc,hcB,hν,hL,_⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hA0 := mid_A_clamped_joint_reg hα hb hframe hχ hc hcB hν hL
  exact mid_continuous_time_slice (midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ) hA0.continuousOn hs'

theorem mid_physical_E2_F_measurable {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Measurable (Function.uncurry (micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s)) := by
  obtain ⟨hr,hh,_,_,_,_,_,_⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hdiff := msh_shell_differentiableAt hα hb hχ hr hs'
  have hβ : Continuous (fun q : Phase×Phase=>shellSymmetrisedKernel α χ (sc.r N) f s q.1 q.2) :=
    continuous_iff_continuousAt.mpr fun w=>(hdiff w).continuousAt
  exact ((continuous_const.mul (indd_shlHint_continuous hα hb hframe hχ hr hs)).sub hβ).measurable

theorem mid_physical_E2_U_measurable {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Measurable (Function.uncurry (fun i k=> (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k)) := by
  obtain ⟨_,_,_,hc,hcB,hν,hL,hL1⟩ := hsc
  have H := (mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun _=>1) measurable_const (fun _ _=>by norm_num)).1
  simp only [one_smul] at H
  exact (measurable_const (a:=(sc.L N)⁻¹)).smul H

/-- Physical input kernels of the shifted residual have the stated
continuity/measurability. -/
theorem mid_physical_E2_inputs_measurable {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let A := midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ s
    let F := micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s
    let U (i k : Phase) := (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k
    let R := centredKernel α f χ (sc.B N) (sc.c N) (sc.nu N) Φ s s
    Continuous (Function.uncurry p) ∧ Continuous (Function.uncurry A) ∧ Measurable (Function.uncurry F) ∧
    Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry R) := by
  intro p A F U R
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨C,hC,HR⟩ := mid_retained_first_row hα hb hframe hχ
  exact ⟨mid_physical_E2_p_continuous hα hb hframe hχ ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ hs,
    mid_physical_E2_A_continuous hα hb hframe hχ ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ hs,
    mid_physical_E2_F_measurable hα hb hframe hχ ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ hs,
    mid_physical_E2_U_measurable hα hb hframe hχ ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ hs,
    (HR s hs _ _ _ hc hcB hν).1⟩

/-- The shifted residual density is genuinely measurable; the
arbitrary values of the actual flow on collisions need not be. -/
theorem mid_physical_E2_density_measurable {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Measurable (midPhysicalE2Density (N:=N) α T f Φ χ sc s) := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let A := midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ s
  let F := micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s
  let U (i k : Phase) := (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k
  let R := centredKernel α f χ (sc.B N) (sc.c N) (sc.nu N) Φ s s
  obtain ⟨hp,hA,hF,hU,hR⟩ := mid_physical_E2_inputs_measurable hα hb hframe hχ ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ hs
  have hV := mid_shifted_density_measurable (N:=N) (α:=α) (s:=s) (f:=f) p A F U R hp hA hF hU hR (ind_force_measurable hα hb hs')
  unfold midPhysicalE2Density midTripleSum
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by split_ifs; exact hV i j k; exact measurable_const))))

/-- AE equality transfers the physical density to the actual
transport derivative. No assumption on the flow at collisions. -/
theorem mid_physical_E2_ae {N : ℕ} {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    ∀ᵐ X : Config N ∂(productLaw f s N),
      particleTransportDerivative T S (midPhysicalZ α T f Φ χ sc) s X-midPhysicalW α T f Φ χ sc s X=
        midPhysicalE2Density α T f Φ χ sc s X := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hnull : productLaw f s N (collisionSet N)=0 :=
    productMeasure_collisionSet_eq_zero (hb.schwartz.contDiff s hs').continuous.measurable N
  have hae : ∀ᵐ X : Config N ∂(productLaw f s N),IsCollisionFree X := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro X hX
    exact Classical.byContradiction (fun hc=>hX ((isCollisionFree_iff_not_mem_collisionSet X).mpr hc))
  filter_upwards [hae] with X hX
  have H := mid_raw_shifted_residual hα hb hframe hχ hc hcB hν hL hL1 hr hh hS hs X hX
  simp only [midPhysicalZ,midPhysicalW,midPhysicalE2Density,sub_neg_eq_add]
  dsimp only at H
  rw [micClamp_of_mem hs'] at H
  exact H
end RieszChaos.ProofsB
