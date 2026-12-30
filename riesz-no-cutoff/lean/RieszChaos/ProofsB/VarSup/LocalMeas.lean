module

public import RieszChaos.ProofsB.VarSup.FrameGenerator
public import RieszChaos.ProofsB.VarSup.Physical

/-! # Measurability from continuity on a local Vlasov time interval -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function Set Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem varSup_local_frame_meas (hT : 0 ≤ T + 1) (hΦ : IsVlasovFrame α T f Φ) :
    Measurable (fun p : ℝ × Phase × Phase => varSupFrameKernel α T Φ p.1 p.2.1 p.2.2) := by
  let F : ℝ × Phase → ℝ × Phase := fun p => (max 0 (min p.1 (T+1)), p.2)
  have hc : Continuous F := by unfold F; fun_prop
  have hi (p) : F p ∈ (profileTimeInterval T) ×ˢ (univ : Set Phase) :=
    ⟨⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩, mem_univ _⟩
  have hm : Continuous (uncurry (varSupX T Φ)) :=
    (hΦ.characteristics.contDiffOn.continuousOn.comp_continuous hc hi).fst
  have hx : Continuous (fun p : ℝ × Phase × Phase => varSupX T Φ p.1 p.2.1) :=
    hm.comp (continuous_fst.prodMk continuous_snd.fst)
  have hy : Continuous (fun p : ℝ × Phase × Phase => varSupX T Φ p.1 p.2.2) :=
    hm.comp (continuous_fst.prodMk continuous_snd.snd)
  unfold varSupFrameKernel varSupSing
  exact measurable_const.add (((hx.sub hy).norm.measurable).pow_const (-α)).ennreal_ofReal

theorem varSup_local_generator_meas (hT : 0 ≤ T + 1) (hΦ : IsVlasovFrame α T f Φ)
    (hscore : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos))) :
    Measurable (fun p : ℝ × Phase × Phase => varSupGenerator α T f Φ p.1 p.2.1 p.2.2) := by
  let τ : ℝ × Phase × Phase → ℝ := fun p => max 0 (min p.1 (T + 1))
  have ht : Continuous τ := by unfold τ; fun_prop
  have hi (p) : τ p ∈ profileTimeInterval T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hflow (g : ℝ × Phase × Phase → Phase) (hg : Continuous g) :
      Continuous (fun p => Φ (τ p) 0 (g p)) :=
    hΦ.characteristics.contDiffOn.continuousOn.comp_continuous (ht.prodMk hg)
      (fun p => ⟨hi p, mem_univ _⟩)
  have hx := hflow _ continuous_snd.fst
  have hz := hflow _ continuous_snd.snd
  have hs := hscore.comp_continuous (ht.prodMk hx)
    (fun p => ⟨hi p, mem_univ _⟩)
  have he := hfield.comp_continuous (ht.prodMk hx.fst)
    (fun p => ⟨hi p, mem_univ _⟩)
  have hk := (pr_rieszKernel_measurable α).comp (hx.fst.sub hz.fst).measurable
  exact (hs.measurable.inner (𝕜 := ℝ) (hk.sub he.measurable)).neg

end RieszChaos.ProofsB
