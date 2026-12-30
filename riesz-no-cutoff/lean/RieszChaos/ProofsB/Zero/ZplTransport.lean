module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.Linearised
public import RieszChaos.Variants.ZeroDensityDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- A density on `[0, T+1] × Phase` solving the linear transport equation of a
GIVEN field `E` (no assumption that `E` is the Riesz field of `F`).  Same
fields as `IsClassicalVlasovOnInterval`, with `E` in place of `rieszField`. -/
structure ZplTransported (α T : ℝ) (F : ℝ → Phase → ℝ) (E : ℝ → Pos → Pos) : Prop where
  /-- Joint `C¹` regularity on `[0, T+1] × Phase`. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => F p.1 p.2)
    ((profileTimeInterval T) ×ˢ Set.univ)
  /-- Positivity on `[0, T+1] × Phase`. -/
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < F t z
  /-- The transport equation `∂_t F + v·∇_x F + E_t(x)·∇_v F = 0` with field `E`. -/
  equation : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2)
      ((profileTimeInterval T) ×ˢ Set.univ) (t, z)
      (1, (velocity z, E t (position z))) = 0
/-- `G_t(z) = g0(Φ_{0,t} z)` is constant along the characteristic through `(t, z)`:
its derivative in the transport direction `(1, (v, E_t(x)))` vanishes. -/
theorem zpl_G_equation {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hcf : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T) (g0 : Phase → ℝ)
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, rieszField α f t (position z))) = 0 := by
  set S := (profileTimeInterval T) ×ˢ (Set.univ : Set Phase) with hSdef
  have hI : UniqueDiffOn ℝ (profileTimeInterval T) := uniqueDiffOn_Icc (by linarith)
  have hu : UniqueDiffWithinAt ℝ S (t, z) :=
    (hI t ht).prod uniqueDiffWithinAt_univ
  have hGd : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2)) S (t, z) :=
    (hG.differentiableOn one_ne_zero) (t, z) ⟨ht, Set.mem_univ _⟩
  have hGF := hGd.hasFDerivWithinAt
  have hd := hcf.deriv t ht t ht z
  rw [hcf.identity t ht z] at hd
  have hc : HasDerivWithinAt (fun r : ℝ => (r, Φ r t z))
      ((1 : ℝ), vlasovField α f t z) (profileTimeInterval T) t :=
    (hasDerivWithinAt_id t _).prodMk hd
  have hmaps : Set.MapsTo (fun r : ℝ => (r, Φ r t z)) (profileTimeInterval T) S :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hl : HasFDerivWithinAt (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
      (fderivWithin ℝ (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2)) S (t, z)) S
      ((fun r : ℝ => (r, Φ r t z)) t) := by
    show HasFDerivWithinAt (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
      (fderivWithin ℝ (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2)) S (t, z)) S (t, Φ t t z)
    rw [hcf.identity t ht z]
    exact hGF
  have hcomp := hl.comp_hasDerivWithinAt t hc hmaps
  have hval : ∀ r ∈ profileTimeInterval T,
      (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2)) (r, Φ r t z) = g0 (Φ 0 t z) := by
    intro r hr
    show g0 (Φ 0 r (Φ r t z)) = g0 (Φ 0 t z)
    rw [hcf.composition 0 ⟨le_rfl, by linarith⟩ r hr t ht z]
  have hconst : HasDerivWithinAt (fun r : ℝ => (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2)) (r, Φ r t z))
      (0 : ℝ) (profileTimeInterval T) t := by
    refine (hasDerivWithinAt_const t (profileTimeInterval T) (g0 (Φ 0 t z))).congr ?_ ?_
    · intro r hr
      exact hval r hr
    · exact hval t ht
  exact UniqueDiffWithinAt.eq_deriv (profileTimeInterval T) (hI t ht) hcomp hconst

/-- The mixture `F_t = (1-η) f_t + η g0 ∘ Φ_{0,t}` solves the linear transport equation
of the Riesz field of `f` exactly (both parts are transported by the same flow). -/
theorem zpl_mix_transported {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hcf : IsVlasovCharacteristicFamily α T f Φ)
    (g0 : Phase → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g0) (hgpos : ∀ z, 0 < g0 z)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ZplTransported α T (fun t z => (1 - η) * f t z + η * g0 (Φ 0 t z)) (rieszField α f) := by
  have hT : 0 < T := h.hT
  have hg1 : ContDiff ℝ 1 g0 := hg.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    hg1.comp_contDiffOn hcf.contDiffOn_backward
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (1 - η) * f p.1 p.2 + η * g0 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    (contDiffOn_const.mul h.classical.contDiffOn).add (contDiffOn_const.mul hG)
  refine { contDiffOn := hF, positive := ?_, equation := ?_ }
  · intro t ht z
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (h.nonnegative t ht z))
      (mul_pos hη (hgpos _))
  · intro t ht z
    have hmem : (t, z) ∈ (profileTimeInterval T) ×ˢ (Set.univ : Set Phase) :=
      ⟨ht, Set.mem_univ _⟩
    have hu : UniqueDiffWithinAt ℝ ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z) :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1) t ht).prod uniqueDiffWithinAt_univ
    have hAd := (h.classical.contDiffOn.differentiableOn one_ne_zero (t, z) hmem).hasFDerivWithinAt
    have hGF := ((hG.differentiableOn one_ne_zero) (t, z) hmem).hasFDerivWithinAt
    have hsum := (hAd.const_mul (1 - η)).add (hGF.const_mul η)
    have hfd : fderivWithin ℝ (fun p : ℝ × Phase => (1 - η) * f p.1 p.2 + η * g0 (Φ 0 p.1 p.2))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z) =
        (1 - η) • fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
            ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z) +
          η • fderivWithin ℝ (fun p : ℝ × Phase => g0 (Φ 0 p.1 p.2))
            ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z) :=
      hsum.fderivWithin hu
    have hEf := h.classical.equation t ht z
    have hEG := zpl_G_equation hcf hT g0 hG ht z
    show fderivWithin ℝ (fun p : ℝ × Phase => (1 - η) * f p.1 p.2 + η * g0 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, rieszField α f t (position z))) = 0
    rw [hfd]
    simp [hEf, hEG]

end RieszChaos.ProofsB
