module

public import RieszChaos.ProofsB.VarSup.FrameGenerator

@[expose] public section

open MeasureTheory Set RieszChaos.Proofs
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- A strict bound on a sum of integrals persists on a neighborhood when
the integrands are jointly continuous on an open set containing the compact slice. -/
theorem varSup_shift_integral_open {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [FirstCountableTopology Y] {a d : ℝ} (had : a ≤ d)
    {D : Set (Y × ℝ)} (hD : IsOpen D)
    {y : Y} (hy : {y} ×ˢ Icc a d ⊆ D) {F G : Y × ℝ → ℝ}
    (hF : ContinuousOn F D) (hG : ContinuousOn G D) {b : ℝ}
    (hb : (∫ u in Icc a d, F (y,u)) + (∫ u in Icc a d, G (y,u)) < b) :
    ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ ∀ z ∈ N,
      (∫ u in Icc a d, F (z,u)) + (∫ u in Icc a d, G (z,u)) < b := by
  obtain ⟨W, J, hW, _, hyW, hIJ, hWJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hD hy
  let _ : LocallyCompactSpace W := hW.locallyCompactSpace
  let L (z : W) := (∫ u in Icc a d, F (z.val,u)) + (∫ u in Icc a d, G (z.val,u))
  let c (u : ℝ) := max a (min u d)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcmem (u : ℝ) : c u ∈ Icc a d :=
    ⟨le_max_left _ _, max_le had (min_le_right _ _)⟩
  have hceq (u : ℝ) (hu : u ∈ Icc a d) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hint (K : Y × ℝ → ℝ) (hK : ContinuousOn K D) :
      Continuous (fun z : W => ∫ u in Icc a d, K (z.val,u)) := by
    have hcont : Continuous (fun p : W × ℝ => K (p.1.val,c p.2)) :=
      hK.comp_continuous ((continuous_subtypeVal.comp continuous_fst).prodMk
        (hc.comp continuous_snd)) (fun p => hWJ ⟨p.1.property, hIJ (hcmem p.2)⟩)
    have h := continuous_parametric_integral_of_continuous
      (f := fun (z : W) (u : ℝ) => K (z.val, c u)) (μ := volume) hcont
      (s := Icc a d) isCompact_Icc
    refine h.congr ?_
    intro z
    exact setIntegral_congr_fun measurableSet_Icc fun u hu => by rw [hceq u hu]
  have hL : Continuous L := (hint F hF).add (hint G hG)
  let N : Set Y := Subtype.val '' (L ⁻¹' Iio b)
  refine ⟨N, hW.isOpenMap_subtypeVal _ (isOpen_Iio.preimage hL), ?_, ?_⟩
  · exact ⟨⟨y, hyW (mem_singleton _)⟩, hb, rfl⟩
  · rintro z ⟨z', hz', rfl⟩
    exact hz'

/-- A strict upper bound on the signed generator integrated from `s` to `t`
persists near a pair with distinct positions throughout that interval. -/
theorem varSup_shift_open {α T s t : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s < t)
    (x z : Phase)
    (hsep : ∀ r ∈ Icc s t, position (Φ r 0 x) ≠ position (Φ r 0 z))
    (b : ℝ)
    (hb : (∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) x z) +
      (∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) z x) < b) :
    ∃ U V : Set Phase, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ z ∈ V ∧
      ∀ x' ∈ U, ∀ z' ∈ V,
        (∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) x' z') +
        (∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) z' x') < b := by
  let τ (u : ℝ) := s + max 0 (min u (t-s))
  have hτ : Continuous τ := continuous_const.add
    (continuous_const.max (continuous_id.min continuous_const))
  have hm (u : ℝ) : τ u ∈ Icc s t := by
    constructor
    · have h := le_max_left 0 (min u (t-s))
      dsimp [τ]
      linarith
    · have h := max_le (sub_nonneg.mpr hst.le) (min_le_right u (t-s))
      dsimp [τ]
      linarith
  have hτeq (u : ℝ) (hu : u ∈ Icc 0 (t-s)) : τ u = s+u := by
    simp [τ, min_eq_left hu.2, max_eq_right hu.1]
  have hprofile (r : ℝ) (hr : r ∈ Icc s t) : r ∈ profileTimeInterval T :=
    ⟨hs.1.trans hr.1, by linarith [hr.2, ht.2]⟩
  let a := fun p : (Phase × Phase) × ℝ => τ p.2
  have ha : Continuous a := hτ.comp continuous_snd
  have hpa (p : (Phase × Phase) × ℝ) : a p ∈ profileTimeInterval T :=
    hprofile _ (hm p.2)
  let P := fun p : (Phase × Phase) × ℝ => Φ (a p) 0 p.1.1
  let Q := fun p : (Phase × Phase) × ℝ => Φ (a p) 0 p.1.2
  have hflow {g : (Phase × Phase) × ℝ → Phase} (hg : Continuous g) :
      Continuous (fun p => Φ (a p) 0 (g p)) :=
    hΦ.characteristics.contDiffOn.continuousOn.comp_continuous (ha.prodMk hg)
      (fun p => ⟨hpa p, mem_univ _⟩)
  have hP : Continuous P := hflow continuous_fst.fst
  have hQ : Continuous Q := hflow continuous_fst.snd
  let D := {p | position (P p) ≠ position (Q p)}
  have hD : IsOpen D := isOpen_ne_fun hP.fst hQ.fst
  have hcenter : {(x,z)} ×ˢ Icc 0 (t-s) ⊆ D := by
    rintro ⟨p,u⟩ ⟨hp, _⟩
    have hp' : p = (x,z) := hp
    subst p
    exact hsep _ (hm u)
  let F := fun p => -linearisedKernel α f (a p) (P p) (Q p)
  let G := fun p => -linearisedKernel α f (a p) (Q p) (P p)
  have hkernel {X Y : (Phase × Phase) × ℝ → Phase}
      (hX : Continuous X) (hY : Continuous Y) (hXY : ∀ p ∈ D, position (X p) ≠ position (Y p)) :
      ContinuousOn (fun p => -linearisedKernel α f (a p) (X p) (Y p)) D := by
    have hscore := (pr_score_continuousOn hf.toC2).comp_continuous (ha.prodMk hX)
      (fun p => ⟨hpa p, mem_univ _⟩)
    have hfield := (rieszField_continuousOn hα hf.toC2).comp_continuous (ha.prodMk hX.fst)
      (fun p => ⟨hpa p, mem_univ _⟩)
    have hforce : ContinuousOn (fun p => rieszKernel α (position (X p) - position (Y p))) D := by
      intro p hp
      exact ((contDiffAt_rieszKernel_one hα.one_lt (sub_ne_zero.mpr (hXY p hp))).continuousAt.comp
        (f := fun q => position (X q) - position (Y q)) (hX.fst.sub hY.fst).continuousAt).continuousWithinAt
    exact (hscore.continuousOn.inner (𝕜 := ℝ) (hforce.sub hfield.continuousOn)).neg
  have hF (p : Phase × Phase) : (∫ u in Icc 0 (t-s), F (p,u)) =
      ∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) p.1 p.2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    have h := hprofile _ (hm u)
    rw [hτeq u hu] at h
    change F (p,u) = varSupGenerator α T f Φ (s+u) p.1 p.2
    rw [varSupGenerator_eq h]
    simp only [F, P, Q, a, pulledBackKernel, hτeq u hu]
  have hG (p : Phase × Phase) : (∫ u in Icc 0 (t-s), G (p,u)) =
      ∫ u in Icc 0 (t-s), varSupGenerator α T f Φ (s+u) p.2 p.1 := hF (p.2,p.1)
  obtain ⟨N, hN, hxz, hbN⟩ := varSup_shift_integral_open (sub_nonneg.mpr hst.le) hD hcenter
    (hkernel hP hQ fun _ hp => hp) (hkernel hQ hP fun _ hp => Ne.symm hp)
    (b := b) (by rw [hF, hG]; exact hb)
  obtain ⟨U, V, hU, hx, hV, hz, hUV⟩ := mem_nhds_prod_iff'.mp (hN.mem_nhds hxz)
  refine ⟨U, V, hU, hV, hx, hz, fun x' hx' z' hz' => ?_⟩
  have h := hbN (x',z') (hUV ⟨hx',hz'⟩)
  change (∫ u in Icc 0 (t-s), F ((x',z'),u)) +
    (∫ u in Icc 0 (t-s), G ((x',z'),u)) < b at h
  rwa [hF, hG] at h

end RieszChaos.ProofsB
