module

public import RieszChaos.ProofsB.Zero.ZplTransport
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.Zero.ZlgSetup

/-! # Transport constancy along characteristics (for `zsp_1_basic`) -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- A solution of the transport equation of `E` is constant along the characteristics of `E`:
`F t z = F 0 (Φ_{0,t} z)`. -/
theorem zsp1_const_char {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {F : ℝ → Phase → ℝ}
    (hF : ZplTransported α T F (rieszField α f))
    (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    F t z = F 0 (Φ 0 t z) := by
  set S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase) with hS
  set G : ℝ → ℝ := fun r => F r (Φ r t z) with hG
  have hder : ∀ r ∈ profileTimeInterval T, HasDerivWithinAt G 0 (profileTimeInterval T) r := by
    intro r hr
    have hFd : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => F p.1 p.2) S (r, Φ r t z) :=
      (hF.contDiffOn.differentiableOn one_ne_zero) (r, Φ r t z) ⟨hr, Set.mem_univ _⟩
    have hc : HasDerivWithinAt (fun r' : ℝ => (r', Φ r' t z))
        ((1 : ℝ), vlasovField α f r (Φ r t z)) (profileTimeInterval T) r :=
      (hasDerivWithinAt_id r _).prodMk (hΦ.deriv r hr t ht z)
    have hmaps : Set.MapsTo (fun r' : ℝ => (r', Φ r' t z)) (profileTimeInterval T) S :=
      fun r' hr' => ⟨hr', Set.mem_univ _⟩
    have hcomp := hFd.hasFDerivWithinAt.comp_hasDerivWithinAt r hc hmaps
    have hzero : fderivWithin ℝ (fun p : ℝ × Phase => F p.1 p.2) S (r, Φ r t z)
        ((1 : ℝ), vlasovField α f r (Φ r t z)) = 0 := hF.equation r hr (Φ r t z)
    rw [hzero] at hcomp
    exact hcomp
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have hcont : ContinuousOn G (Icc 0 t) := fun r hr =>
    ((hder r ⟨hr.1, hr.2.trans ht.2⟩).continuousWithinAt).mono
      (fun y hy => ⟨hy.1, hy.2.trans ht.2⟩)
  have hderiv : ∀ x ∈ Ico (0 : ℝ) t, HasDerivWithinAt G 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := ⟨hx.1, (hx.2.le).trans ht.2⟩
    refine (hder x hxI).mono_of_mem_nhdsWithin ?_
    have hx' : x < T + 1 := lt_of_lt_of_le hx.2 ht.2
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hx') ?_
    intro y hy
    exact ⟨hx.1.trans hy.1, hy.2⟩
  have key := constant_of_has_deriv_right_zero hcont hderiv t ⟨ht0, le_rfl⟩
  have e1 : G t = F t z := by
    simp only [hG]
    rw [hΦ.identity t ht z]
  have e2 : G 0 = F 0 (Φ 0 t z) := rfl
  calc F t z = G t := e1.symm
    _ = G 0 := key
    _ = F 0 (Φ 0 t z) := e2


end RieszChaos.ProofsB
