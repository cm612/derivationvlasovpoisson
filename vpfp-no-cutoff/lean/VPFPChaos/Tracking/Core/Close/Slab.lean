module

public import VPFPChaos.Tracking.Core.Interface
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Calculus on the slab `[0,t] × V`: a joint derivative from continuous partial derivatives

Let `S = Icc 0 t ×ˢ univ`.  If `F : ℝ × V → E'` has, at each `(s,z) ∈ S`, the within-`Icc 0 t`
derivative `ft (s,z)` in the time variable and the Fréchet derivative `fz (s,z)` in the phase
variable, and if `ft`, `fz` are continuous on `S`, then `F` is differentiable within `S` with
derivative `(σ,h) ↦ σ • ft p + fz p h`.  Then `F` is `C¹` on `S`.

Main declarations: `trkCL_slabDeriv`, `trkCL_hasFDerivWithinAt_slab`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology Metric

variable {V E' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The candidate derivative `(σ,h) ↦ σ • ft p + fz p h` on `ℝ × V`. -/
noncomputable def trkCL_slabDeriv (ft : ℝ × V → E') (fz : ℝ × V → (V →L[ℝ] E')) (p : ℝ × V) :
    (ℝ × V) →L[ℝ] E' :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight (ft p)
    + (fz p).comp (ContinuousLinearMap.snd ℝ ℝ V)

lemma trkCL_slabDeriv_apply (ft : ℝ × V → E') (fz : ℝ × V → (V →L[ℝ] E')) (p q : ℝ × V) :
    trkCL_slabDeriv ft fz p q = q.1 • ft p + fz p q.2 := by
  simp [trkCL_slabDeriv]

/-- The two-step estimate: for `q` near `p` in the slab, the remainder is `≤ c ‖q - p‖`. -/
theorem trkCL_hasFDerivWithinAt_slab {t : ℝ} {F : ℝ × V → E'} {ft : ℝ × V → E'}
    {fz : ℝ × V → (V →L[ℝ] E')}
    (hft : ContinuousOn ft (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hfz : ContinuousOn fz (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hs : ∀ z : V, ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => F (r, z)) (ft (s, z)) (Icc (0 : ℝ) t) s)
    (hz : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, HasFDerivAt (fun y => F (s, y)) (fz (s, z)) z)
    (p : ℝ × V) (hp : p ∈ Icc (0 : ℝ) t ×ˢ (univ : Set V)) :
    HasFDerivWithinAt F (trkCL_slabDeriv ft fz p) (Icc (0 : ℝ) t ×ˢ (univ : Set V)) p := by
  obtain ⟨s, z⟩ := p
  have hsI : s ∈ Icc (0 : ℝ) t := hp.1
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / 4 := by positivity
  obtain ⟨η1, hη1, hη1'⟩ := Metric.continuousWithinAt_iff.1 (hft (s, z) hp) (c / 4) hε
  obtain ⟨η2, hη2, hη2'⟩ := Metric.continuousWithinAt_iff.1 (hfz (s, z) hp) (c / 4) hε
  set η : ℝ := min η1 η2 / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min hη1 hη2)
  have hηη1 : η < η1 := by
    have := min_le_left η1 η2; linarith
  have hηη2 : η < η2 := by
    have := min_le_right η1 η2; linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun q hq hqS => ?_⟩
  obtain ⟨s', z'⟩ := q
  have hs's : s' ∈ Icc (0 : ℝ) t := hqS.1
  have hdist := hq
  rw [Prod.dist_eq] at hdist
  have hds : dist s' s < η := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdz : dist z' z < η := lt_of_le_of_lt (le_max_right _ _) hdist
  set I' : Set ℝ := Icc (0:ℝ) t ∩ closedBall s (dist s' s) with hI'
  have hIconv : Convex ℝ I' := (convex_Icc 0 t).inter (convex_closedBall s _)
  have hsI' : s ∈ I' := ⟨hsI, mem_closedBall_self dist_nonneg⟩
  have hs'I' : s' ∈ I' := ⟨hs's, mem_closedBall.2 le_rfl⟩
  have hA : ‖F (s', z') - F (s, z') - (s' - s) • ft (s, z)‖ ≤ c / 4 * ‖s' - s‖ := by
    set g : ℝ → E' := fun r => F (r, z') - r • ft (s, z) with hg
    have hderiv : ∀ r ∈ I', HasDerivWithinAt g (ft (r, z') - ft (s, z)) I' r := by
      intro r hr
      have h1 : HasDerivWithinAt (fun r => F (r, z')) (ft (r, z')) I' r :=
        (hs z' r hr.1).mono inter_subset_left
      have h2 : HasDerivWithinAt (fun r : ℝ => r • ft (s, z)) (ft (s, z)) I' r := by
        simpa using (hasDerivWithinAt_id r I').smul_const (ft (s, z))
      exact h1.sub h2
    have hbound : ∀ r ∈ I', ‖ft (r, z') - ft (s, z)‖ ≤ c / 4 := by
      intro r hr
      have hrS : (r, z') ∈ Icc (0:ℝ) t ×ˢ (univ : Set V) := ⟨hr.1, mem_univ _⟩
      have hdr : dist r s < η := lt_of_le_of_lt (mem_closedBall.1 hr.2) hds
      have hd : dist (r, z') (s, z) < η1 := by
        rw [Prod.dist_eq]
        exact max_lt (by linarith) (by linarith)
      have := hη1' hrS hd
      rw [dist_eq_norm] at this
      exact this.le
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hIconv hsI' hs'I'
    have hgeq : g s' - g s = F (s', z') - F (s, z') - (s' - s) • ft (s, z) := by
      simp only [hg, sub_smul]; abel
    rw [← hgeq]
    exact key
  have hB : ‖F (s, z') - F (s, z) - fz (s, z) (z' - z)‖ ≤ c / 4 * ‖z' - z‖ := by
    set J : Set V := closedBall z η with hJ
    have hJconv : Convex ℝ J := convex_closedBall z η
    have hzJ : z ∈ J := mem_closedBall_self hη.le
    have hz'J : z' ∈ J := mem_closedBall.2 (le_of_lt hdz)
    have hderiv : ∀ y ∈ J, HasFDerivWithinAt (fun y => F (s, y) - fz (s, z) y)
        (fz (s, y) - fz (s, z)) J y := by
      intro y _
      exact ((hz s hsI y).sub (fz (s, z)).hasFDerivAt).hasFDerivWithinAt
    have hbound : ∀ y ∈ J, ‖fz (s, y) - fz (s, z)‖ ≤ c / 4 := by
      intro y hy
      have hyS : (s, y) ∈ Icc (0:ℝ) t ×ˢ (univ : Set V) := ⟨hsI, mem_univ _⟩
      have hd : dist (s, y) (s, z) < η2 := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt (by linarith) (lt_of_le_of_lt (mem_closedBall.1 hy) hηη2)
      have := hη2' hyS hd
      rw [dist_eq_norm] at this
      exact this.le
    have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hJconv hzJ hz'J
    have heq : F (s, z') - F (s, z) - fz (s, z) (z' - z)
        = (F (s, z') - fz (s, z) z') - (F (s, z) - fz (s, z) z) := by
      simp only [map_sub]; abel
    rw [heq]
    exact key
  have hnorm : ‖(s', z') - (s, z)‖ = max ‖s' - s‖ ‖z' - z‖ := by
    rw [Prod.norm_def]; simp
  have hmain : F (s', z') - F (s, z) - trkCL_slabDeriv ft fz (s, z) ((s', z') - (s, z))
      = (F (s', z') - F (s, z') - (s' - s) • ft (s, z))
        + (F (s, z') - F (s, z) - fz (s, z) (z' - z)) := by
    rw [trkCL_slabDeriv_apply]
    simp only [Prod.fst_sub, Prod.snd_sub]
    abel
  rw [hmain, hnorm]
  have h1 := le_max_left ‖s' - s‖ ‖z' - z‖
  have h2 := le_max_right ‖s' - s‖ ‖z' - z‖
  calc ‖(F (s', z') - F (s, z') - (s' - s) • ft (s, z))
        + (F (s, z') - F (s, z) - fz (s, z) (z' - z))‖
      ≤ ‖F (s', z') - F (s, z') - (s' - s) • ft (s, z)‖
        + ‖F (s, z') - F (s, z) - fz (s, z) (z' - z)‖ := norm_add_le _ _
    _ ≤ c / 4 * ‖s' - s‖ + c / 4 * ‖z' - z‖ := add_le_add hA hB
    _ ≤ c * max ‖s' - s‖ ‖z' - z‖ := by
        nlinarith [mul_nonneg hc.le (sub_nonneg.2 h1), mul_nonneg hc.le (sub_nonneg.2 h2),
          mul_nonneg hc.le (le_trans (norm_nonneg _) h1)]


/-- The linear map `v ↦ (fst).smulRight v`. -/
noncomputable def trkCL_smulR : E' →L[ℝ] ((ℝ × V) →L[ℝ] E') :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × V) E' (ContinuousLinearMap.fst ℝ ℝ V)

lemma trkCL_smulR_apply (v : E') (q : ℝ × V) :
    trkCL_smulR v q = q.1 • v := by
  simp [trkCL_smulR]

lemma trkCL_slabDeriv_eq (ft : ℝ × V → E') (fz : ℝ × V → (V →L[ℝ] E')) :
    trkCL_slabDeriv ft fz = fun p => trkCL_smulR (ft p)
      + (fz p).comp (ContinuousLinearMap.snd ℝ ℝ V) := by
  funext p
  refine ContinuousLinearMap.ext fun q => ?_
  simp [trkCL_slabDeriv, trkCL_smulR]

/-- Continuity of the candidate derivative. -/
lemma trkCL_slabDeriv_continuousOn {S : Set (ℝ × V)} {ft : ℝ × V → E'}
    {fz : ℝ × V → (V →L[ℝ] E')} (hft : ContinuousOn ft S) (hfz : ContinuousOn fz S) :
    ContinuousOn (trkCL_slabDeriv ft fz) S := by
  rw [trkCL_slabDeriv_eq]
  exact ((trkCL_smulR (V := V) (E' := E')).continuous.comp_continuousOn hft).add
    (hfz.clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ ℝ V)))

/-- Continuity of the candidate derivative, `C¹` version. -/
lemma trkCL_slabDeriv_contDiffOn {S : Set (ℝ × V)} {ft : ℝ × V → E'}
    {fz : ℝ × V → (V →L[ℝ] E')} (hft : ContDiffOn ℝ 1 ft S) (hfz : ContDiffOn ℝ 1 fz S) :
    ContDiffOn ℝ 1 (trkCL_slabDeriv ft fz) S := by
  rw [trkCL_slabDeriv_eq]
  have hsm : ContDiff ℝ 1 (trkCL_smulR (V := V) (E' := E')) :=
    ContinuousLinearMap.contDiff _
  exact (hsm.comp_contDiffOn hft).add
    (ContDiffOn.clm_comp hfz (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ V)))

/-- A function with within-derivative `L` continuous on `S` is `C¹` on `S`. -/
lemma trkCL_contDiffOn_one_of_deriv {S : Set (ℝ × V)} (hS : UniqueDiffOn ℝ S) {F : ℝ × V → E'}
    {L : ℝ × V → ((ℝ × V) →L[ℝ] E')}
    (hL : ∀ p ∈ S, HasFDerivWithinAt F (L p) S p) (hLc : ContinuousOn L S) :
    ContDiffOn ℝ 1 F S := by
  have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hS).2
    ⟨fun h => absurd h (by simp), L, contDiffOn_zero.2 hLc, hL⟩
  simpa using h

/-- A function with within-derivative `L` which is `C¹` on `S` is `C²` on `S`. -/
lemma trkCL_contDiffOn_two_of_deriv {S : Set (ℝ × V)} (hS : UniqueDiffOn ℝ S) {F : ℝ × V → E'}
    {L : ℝ × V → ((ℝ × V) →L[ℝ] E')}
    (hL : ∀ p ∈ S, HasFDerivWithinAt F (L p) S p) (hLc : ContDiffOn ℝ 1 L S) :
    ContDiffOn ℝ 2 F S := by
  have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) hS).2
    ⟨fun h => absurd h (by simp), L, hLc, hL⟩
  convert h using 1
  norm_num

/-- The slab lemma in `C¹` form: `F` is `C¹` on `S` from the partial derivatives. -/
theorem trkCL_contDiffOn_one_slab {t : ℝ} (ht : 0 < t) {F : ℝ × V → E'} {ft : ℝ × V → E'}
    {fz : ℝ × V → (V →L[ℝ] E')}
    (hft : ContinuousOn ft (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hfz : ContinuousOn fz (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hs : ∀ z : V, ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => F (r, z)) (ft (s, z)) (Icc (0 : ℝ) t) s)
    (hz : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, HasFDerivAt (fun y => F (s, y)) (fz (s, z)) z) :
    ContDiffOn ℝ 1 F (Icc (0 : ℝ) t ×ˢ (univ : Set V)) :=
  trkCL_contDiffOn_one_of_deriv ((UniqueDiffOn.prod (uniqueDiffOn_Icc ht) uniqueDiffOn_univ))
    (fun p hp => trkCL_hasFDerivWithinAt_slab hft hfz hs hz p hp)
    (trkCL_slabDeriv_continuousOn hft hfz)

/-- The slab lemma in `C²` form. -/
theorem trkCL_contDiffOn_two_slab {t : ℝ} (ht : 0 < t) {F : ℝ × V → E'} {ft : ℝ × V → E'}
    {fz : ℝ × V → (V →L[ℝ] E')}
    (hft : ContDiffOn ℝ 1 ft (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hfz : ContDiffOn ℝ 1 fz (Icc (0 : ℝ) t ×ˢ (univ : Set V)))
    (hs : ∀ z : V, ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt (fun r => F (r, z)) (ft (s, z)) (Icc (0 : ℝ) t) s)
    (hz : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : V, HasFDerivAt (fun y => F (s, y)) (fz (s, z)) z) :
    ContDiffOn ℝ 2 F (Icc (0 : ℝ) t ×ˢ (univ : Set V)) :=
  trkCL_contDiffOn_two_of_deriv ((UniqueDiffOn.prod (uniqueDiffOn_Icc ht) uniqueDiffOn_univ))
    (fun p hp => trkCL_hasFDerivWithinAt_slab hft.continuousOn hfz.continuousOn hs hz p hp)
    (trkCL_slabDeriv_contDiffOn hft hfz)

end VPFPChaos.Tracking.Core
