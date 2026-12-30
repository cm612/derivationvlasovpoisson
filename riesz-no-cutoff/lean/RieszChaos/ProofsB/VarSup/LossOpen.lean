module

public import RieszChaos.ProofsB.VarSup.FrameGenerator

@[expose] public section

open MeasureTheory Set RieszChaos.Proofs
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- A strict upper bound on the signed integrated generator persists on an open
rectangle around a pair whose positions stay separated throughout the interval. -/
theorem varSup_loss_open {α T t : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (ht : t ∈ Ioc 0 T)
    (x z : Phase)
    (hsep : ∀ s ∈ Icc 0 t, position (Φ s 0 x) ≠ position (Φ s 0 z))
    (b : ℝ)
    (hb : (∫ s in Icc 0 t, varSupGenerator α T f Φ s x z) +
      (∫ s in Icc 0 t, varSupGenerator α T f Φ s z x) < b) :
    ∃ U V : Set Phase, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ z ∈ V ∧
      ∀ x' ∈ U, ∀ z' ∈ V,
        (∫ s in Icc 0 t, varSupGenerator α T f Φ s x' z') +
        (∫ s in Icc 0 t, varSupGenerator α T f Φ s z' x') < b := by
  let τ (s : ℝ) := max 0 (min s t)
  have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  have hτmem (s : ℝ) : τ s ∈ Icc 0 t :=
    ⟨le_max_left _ _, max_le ht.1.le (min_le_right _ _)⟩
  have hτeq (s : ℝ) (hs : s ∈ Icc 0 t) : τ s = s := by
    simp [τ, min_eq_left hs.2, max_eq_right hs.1]
  have hprofile {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hflow {Y : Type} [TopologicalSpace Y] {a : Y → ℝ} {g : Y → Phase}
      (ha : Continuous a) (hg : Continuous g) :
      Continuous (fun p => Φ (τ (a p)) 0 (g p)) :=
    hΦ.characteristics.contDiffOn.continuousOn.comp_continuous
      ((hτc.comp ha).prodMk hg) (fun p => ⟨hprofile (hτmem _), mem_univ _⟩)
  let S : Set (ℝ × Phase × Phase) :=
    {p | position (Φ (τ p.1) 0 p.2.1) ≠ position (Φ (τ p.1) 0 p.2.2)}
  have hS : IsOpen S := by
    change IsOpen {p : ℝ × Phase × Phase |
      (Φ (τ p.1) 0 p.2.1).1 ≠ (Φ (τ p.1) 0 p.2.2).1}
    exact isOpen_ne_fun (hflow (Y := ℝ × Phase × Phase) continuous_fst continuous_snd.fst).fst
      (hflow (Y := ℝ × Phase × Phase) continuous_fst continuous_snd.snd).fst
  have hprod : Icc 0 t ×ˢ {(x, z)} ⊆ S := by
    rintro ⟨s, p⟩ ⟨hs, hp⟩
    have hp' : p = (x, z) := hp
    subst p
    change position (Φ (τ s) 0 x) ≠ position (Φ (τ s) 0 z)
    exact hsep _ (hτmem s)
  obtain ⟨J, W, _, hW, hJ, hWcenter, hJW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hS hprod
  let _ : LocallyCompactSpace W := hW.locallyCompactSpace
  let center : W := ⟨(x, z), hWcenter (mem_singleton _)⟩
  let P (p : W × ℝ) := Φ (τ p.2) 0 p.1.val.1
  let Q (p : W × ℝ) := Φ (τ p.2) 0 p.1.val.2
  have hP : Continuous P := hflow continuous_snd (continuous_subtypeVal.comp continuous_fst).fst
  have hQ : Continuous Q := hflow continuous_snd (continuous_subtypeVal.comp continuous_fst).snd
  have hPQ (p : W × ℝ) : position (P p) ≠ position (Q p) := by
    have hp : (τ p.2, p.1.val) ∈ S := hJW ⟨hJ (hτmem p.2), p.1.property⟩
    have hτ := hτeq (τ p.2) (hτmem p.2)
    simpa only [S, mem_ofPred_eq, hτ, P, Q] using hp
  have hkernel (F G : W × ℝ → Phase) (hF : Continuous F) (hG : Continuous G)
      (hne : ∀ p, position (F p) ≠ position (G p)) :
      Continuous (fun p => -linearisedKernel α f (τ p.2) (F p) (G p)) := by
    have ha := hτc.comp (continuous_snd (X := W) (Y := ℝ))
    have hscore := (pr_score_continuousOn hf.toC2).comp_continuous (ha.prodMk hF)
      (fun p => ⟨hprofile (hτmem p.2), mem_univ _⟩)
    have hfield := (rieszField_continuousOn hα hf.toC2).comp_continuous (ha.prodMk hF.fst)
      (fun p => ⟨hprofile (hτmem p.2), mem_univ _⟩)
    have hforce : Continuous (fun p => rieszKernel α (position (F p) - position (G p))) :=
      continuous_iff_continuousAt.mpr fun p =>
        (contDiffAt_rieszKernel_one hα.one_lt (sub_ne_zero.mpr (hne p))).continuousAt.comp
          (f := fun q => position (F q) - position (G q))
          ((hF.fst.sub hG.fst).continuousAt (x := p))
    exact (hscore.inner (𝕜 := ℝ) (hforce.sub hfield)).neg
  let F (p : W) (s : ℝ) := -linearisedKernel α f (τ s) (P (p,s)) (Q (p,s))
  let G (p : W) (s : ℝ) := -linearisedKernel α f (τ s) (Q (p,s)) (P (p,s))
  let L (p : W) := (∫ s in Icc 0 t, F p s) + (∫ s in Icc 0 t, G p s)
  have hL : Continuous L :=
    (continuous_parametric_integral_of_continuous (f := F) (μ := volume)
      (hkernel P Q hP hQ hPQ) isCompact_Icc).add
    (continuous_parametric_integral_of_continuous (f := G) (μ := volume)
      (hkernel Q P hQ hP (fun p => (hPQ p).symm)) isCompact_Icc)
  have hLeq (p : W) : L p = (∫ s in Icc 0 t, varSupGenerator α T f Φ s p.val.1 p.val.2) +
      (∫ s in Icc 0 t, varSupGenerator α T f Φ s p.val.2 p.val.1) := by
    apply congrArg₂ (· + ·) <;> apply setIntegral_congr_fun measurableSet_Icc <;> intro s hs
    · simpa [F, P, Q, hτeq s hs, pulledBackKernel] using
        (varSupGenerator_eq (hprofile hs) p.val.1 p.val.2).symm
    · simpa [G, P, Q, hτeq s hs, pulledBackKernel] using
        (varSupGenerator_eq (hprofile hs) p.val.2 p.val.1).symm
  let N : Set (Phase × Phase) := Subtype.val '' (L ⁻¹' Iio b)
  have hN : IsOpen N := hW.isOpenMap_subtypeVal _ (isOpen_Iio.preimage hL)
  have hcenter : (x,z) ∈ N := by
    refine ⟨center, ?_, rfl⟩
    change L center < b
    rw [hLeq]
    exact hb
  obtain ⟨U, V, hU, hx, hV, hz, hUV⟩ := mem_nhds_prod_iff'.mp (hN.mem_nhds hcenter)
  refine ⟨U, V, hU, hV, hx, hz, fun x' hx' z' hz' => ?_⟩
  obtain ⟨p, hp, heq⟩ := hUV (show (x',z') ∈ U ×ˢ V from ⟨hx', hz'⟩)
  change L p < b at hp
  rw [hLeq, heq] at hp
  exact hp

end RieszChaos.ProofsB
