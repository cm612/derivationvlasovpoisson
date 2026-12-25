module

public import ChaosF.Section7.Proofs.SignedIncrProjectedShift

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Time-regular extensions of both suffix shifts, with the same
actual velocity on the suffix, including its endpoints. -/
theorem signed_incr_time_geometry {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh Z : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) :
    ∃ Q₁ Q₂ V₁ V₂ : ℝ → Pos, Continuous V₁ ∧ Continuous V₂ ∧
      ∀ t∈Icc L.I.b L.T',
      let U := Uhat F L χ Zh Z
      Q₁ t=shiftQ F L U Z i j t ∧ Q₂ t=shiftQ F L U Z j i t ∧
      HasDerivAt Q₁ (V₁ t) t ∧ HasDerivAt Q₂ (V₂ t) t ∧
      V₁ t=signedIncrShiftVel (F:=F) L U Z i j t ∧
      V₂ t=signedIncrShiftVel (F:=F) L U Z j i t := by
  let W := Jhat F L χ Zh
  let Q (l k : Fin N) := signedShiftExt F L Z W l k
  let V (l k : Fin N) (t : ℝ) :=
    charge N • ∑ a ∈ (Finset.univ.erase l).erase k,
      ∫ u in L.I.b..t,signedShiftForceExt F L Z W l a u
  have hV (l k : Fin N) : Continuous (V l k) := by
    unfold V
    refine (continuous_const (y:=charge N)).smul ?_
    apply continuous_finsetSum
    intro a ha
    exact continuous_iff_continuousAt.2 fun t =>
      ((signed_shift_force_ext_continuous F L h.env h.ok Z W l a).integral_hasStrictDerivAt L.I.b t).hasDerivAt.continuousAt
  have ha : L.I.a∈Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hb : L.I.b∈Icc 0 F.E.T :=
    ⟨ha.1.trans hL.order,hL.suffix.trans (hL.stop.trans h.ok.stop)⟩
  refine ⟨Q i j,Q j i,V i j,V j i,hV i j,hV j i,?_⟩
  intro t ht
  have ht' : t∈Icc 0 F.E.T := ⟨hb.1.trans ht.1,ht.2.trans (hL.stop.trans h.ok.stop)⟩
  have he (l k : Fin N) := signedShiftExt_eq F L χ Z Zh ht' ha hb l k
  have hd (l k : Fin N) : HasDerivAt (Q l k) (V l k t) t :=
    signed_shift_ext_deriv F L h.env h.ok Z W l k t
  have hder (l k : Fin N) := signed_shift_ext_deriv_eq F L χ h.env h.ok Z Zh l k t ht' ha hb
  exact ⟨he i j,he j i,hd i j,hd j i,(hd i j).unique (hder i j),(hd j i).unique (hder j i)⟩

end ChaosF.S7
