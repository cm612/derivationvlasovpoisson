module

public import RieszChaos.ProofsB.Dense.DiagonalRelative
public import RieszChaos.ProofsB.Dense.DiagonalRadialDefs

/-! # Actual two-time radial product on one retained portion of phase space -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- At ordered times (s,s+h), transport the retained initial cells to
time (s) and use the exact relative-coordinate shear. The second
force uses the actual (Phi_{s+h,s}), not free transport. -/
theorem dense_radial_section {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (H : IsVlasovFrame α T f Φ) {s h d F : ℝ} (h0 : (0:ℝ)∈profileTimeInterval T)
    (hs : s∈profileTimeInterval T) (hh : s+h∈profileTimeInterval T) (hF : 0≤F)
    [SFinite (vlasovMeasure f 0)] [SFinite (vlasovMeasure f s)]
    {U : Set (Phase×Phase)} (hU : MeasurableSet U) {X V W : Set Pos}
    (hX : MeasurableSet X) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hf : Measurable (f s)) (hb : ∀ z,f s z≤F)
    (hΦ : Measurable (Φ (s+h) s))
    (hcell : ∀ p∈U, let q := densePairFlow Φ s 0 p
      q.1.1∈X ∧ q.1.2∈V ∧ q.2.2-q.1.2∈W) :
    (∫⁻ p in U, ENNReal.ofReal
        (denseRadial d (densePairFlow Φ s 0 p)*denseRadial d (densePairFlow Φ (s+h) 0 p))
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤
      ENNReal.ofReal (F^2) *
        ∫⁻ y in X,∫⁻ v in V,∫⁻ w in W,∫⁻ z : Pos,ENNReal.ofReal
          (denseRadial d ((y,v),(y+z,v+w)) *
            denseRadial d (densePairFlow Φ (s+h) s ((y,v),(y+z,v+w)))) := by
  let S : Set (Phase×Phase) := {p | p.1.1∈X ∧ p.1.2∈V ∧ p.2.2-p.1.2∈W}
  let G (p : Phase×Phase) :=
    ENNReal.ofReal (denseRadial d p*denseRadial d (densePairFlow Φ (s+h) s p))
  have hS : MeasurableSet S := (hX.preimage (measurable_fst.comp measurable_fst)).inter
    ((hV.preimage (measurable_snd.comp measurable_fst)).inter
      (hW.preimage ((measurable_snd.comp measurable_snd).sub (measurable_snd.comp measurable_fst))))
  have hΦm : Measurable (densePairFlow Φ (s+h) s) :=
    (hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((dense_radial_measurable d).mul ((dense_radial_measurable d).comp hΦm))
  have he (p : Phase×Phase) : densePairFlow Φ (s+h) s (densePairFlow Φ s 0 p) =
      densePairFlow Φ (s+h) 0 p := by
    unfold densePairFlow
    rw [H.characteristics.composition (s+h) hh s hs 0 h0,
      H.characteristics.composition (s+h) hh s hs 0 h0]
  have H' := dense_diagonal_pair_transport H hs hF hU hS hcell hf
    (fun p _=>⟨hb p.1,hb p.2⟩) hG
  change (∫⁻ p in U,G (densePairFlow Φ s 0 p) ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤
    ENNReal.ofReal (F^2)*(∫⁻ p in S,G p) at H'
  rw [dense_diagonal_relative hX hV hW hG] at H'
  simpa only [G,he] using H'

end RieszChaos.ProofsB
