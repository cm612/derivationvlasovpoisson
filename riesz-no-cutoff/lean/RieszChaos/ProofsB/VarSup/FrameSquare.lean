module

public import RieszChaos.ProofsB.VarSup.Physical
public import RieszChaos.ProofsB.VarSup.RealSquare

/-! # The short-time Hilbert–Schmidt square in the Vlasov frame (TeX 2917–2954) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

noncomputable def varSupFrameP (α : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (x y : Phase) : ℝ :=
  ∫ s in Icc 0 t, (1 + ‖(Φ s 0 x).1 - (Φ s 0 y).1‖ ^ (-α))

private theorem section_meas {X : Type} [MeasurableSpace X] (K : ℝ → X → X → ℝ≥0∞)
    (h : Measurable (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)) (x y : X) :
    Measurable (fun s => K s x y) :=
  h.comp (show Measurable (fun s : ℝ => (s,x,y)) from measurable_id.prodMk measurable_const)

theorem varSupFrameP_eq (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ≤ T) (x y : Phase) :
    varSupFrameP α Φ t x y = (varSupP (varSupFrameKernel α T Φ) t x y).toReal := by
  let K := fun s => varSupFrameKernel α T Φ s x y
  have hm : Measurable K := section_meas (varSupFrameKernel α T Φ)
    (varSupFrameKernel_meas hf hΦ) x y
  have hfin (s) : K s < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩
  change _ = (∫⁻ s in Icc 0 t, K s).toReal
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ hfin)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hi : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  simp only [K]
  rw [varSupFrameKernel_eq hi, varSupSing, ENNReal.toReal_add ENNReal.one_ne_top
    ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- For a common initial profile and frame, the square of the integrated
singular kernel is Hilbert–Schmidt throughout a nonempty short interval. -/
theorem varSup_frame_square_HS (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hα : 2 < α ∧ α < 3) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ, IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (fun x z => ∫ y, varSupFrameP α Φ t x y * varSupFrameP α Φ t y z ∂vlasovMeasure f 0) := by
  let := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨δ,hδ,R,hR,hrows⟩ := varSup_frame_rows hf hΦ hα
  refine ⟨δ,hδ,?_⟩
  intro t ht
  simp_rw [varSupFrameP_eq hf hΦ (ht.2.trans hδ.2)]
  exact varSup_real_square_HS (hrows t ⟨ht.1.le,ht.2⟩) hα ht.1 hR

end RieszChaos.ProofsB
