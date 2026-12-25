module

public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.VarSup.Generator

/-! # A measurable representative of the signed Vlasov generator -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set Proofs
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The generator is minus the pulled-back kernel. Clamping only specifies
values outside the time interval of the profile. -/
noncomputable def varSupGenerator (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x z : Phase) : ℝ :=
  -pulledBackKernel α f Φ (max 0 (min s (T+1))) x z

theorem varSupGenerator_eq {s : ℝ} (hs : s ∈ profileTimeInterval T) (x z : Phase) :
    varSupGenerator α T f Φ s x z = -pulledBackKernel α f Φ s x z := by
  simp only [varSupGenerator,min_eq_left hs.2,max_eq_right hs.1]

theorem varSupGenerator_meas (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    Measurable (fun p : ℝ × Phase × Phase => varSupGenerator α T f Φ p.1 p.2.1 p.2.2) := by
  let τ : ℝ × Phase × Phase → ℝ := fun p => max 0 (min p.1 (T+1))
  have ht : Continuous τ := by unfold τ; fun_prop
  have hi (p) : τ p ∈ profileTimeInterval T :=
    ⟨le_max_left _ _,max_le (by linarith [hf.hT]) (min_le_right _ _)⟩
  have hflow (g : ℝ × Phase × Phase → Phase) (hg : Continuous g) :
      Continuous (fun p => Φ (τ p) 0 (g p)) :=
    hΦ.characteristics.contDiffOn.continuousOn.comp_continuous (ht.prodMk hg)
      (fun p => ⟨hi p, mem_univ _⟩)
  have hx := hflow _ continuous_snd.fst
  have hz := hflow _ continuous_snd.snd
  have hs := (pr_score_continuousOn hf.toC2).comp_continuous (ht.prodMk hx)
    (fun p => ⟨hi p, mem_univ _⟩)
  have he := (rieszField_continuousOn hα hf.toC2).comp_continuous (ht.prodMk hx.fst)
    (fun p => ⟨hi p, mem_univ _⟩)
  have hk := (pr_rieszKernel_measurable α).comp (hx.fst.sub hz.fst).measurable
  exact (hs.measurable.inner (𝕜 := ℝ) (hk.sub he.measurable)).neg

end RieszChaos.ProofsB
