module

public import RieszChaos.ProofsB.InfoGram.CoordinateDensityEnvelope
public import RieszChaos.ProofsB.InfoGram.ClosedBoxScoreContinuity
public import RieszChaos.ProofsB.InfoGram.WithinFieldParameter
public import RieszChaos.ProofsB.InfoGram.WithinMassZero

/-! # Exact mass and force derivatives of a true active coordinate line -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 900000 in
theorem infoGram_coordinate_force_derivative {ell : ℕ} {T t d B H : ℝ}
    (hd : 0 < d) (hB : 0 ≤ B) (hH : 0 ≤ H) (ht : t∈softTimeInterval T)
    (f : Euc ell→ℝ→Phase→ℝ)
    (hf : ∀ η∈cube 0 d,SoftProfileCoulomb T (f η))
    (hmass : ∀ η∈cube 0 d,(∫ z,f η t z)=1)
    (hreg : ∀ z,ContDiffOn ℝ 3 (fun η=>Real.log (f η t z)) (cube 0 d))
    (hscore : ∀ η∈cube 0 d,∀ z i,|scoreCoord (cube 0 d) (fun y=>Real.log (f y t z)) η i| ≤ B)
    (hess : ∀ z η,η∈cube 0 d→∀ i j,|hessCoord (cube 0 d) (fun y=>Real.log (f y t z)) η i j| ≤ H)
    {η : Euc ell} (hη : η∈cube 0 d) (i : Fin ell) {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    let line := coordLine η d i
    let g' (s : ℝ) (z : Phase) :=
      f (line s) t z*(2*d*scoreCoord (cube 0 d) (fun y=>Real.log (f y t z)) (line s) i)
    (∀ s∈Icc (0:ℝ) 1,∀ z,HasDerivWithinAt (fun b=>f (line b) t z) (g' s z) (Icc 0 1) s) ∧
    Integrable (g' a) ∧ (∫ z,g' a z)=0 ∧
    ∀ x : Pos,Integrable (fun z : Phase=>g' a z • rieszKernel 2 (x-z.1)) ∧
      HasDerivWithinAt (fun s=>rieszField 2 (f (line s)) t x)
        (∫ z : Phase,g' a z • rieszKernel 2 (x-z.1)) (Icc 0 1) a := by
  intro line g'
  let C := (2*d*B)*Real.exp (2*d*B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hl (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : line s∈cube 0 d := coordLine_mem η d hd hη i s hs
  have hpos (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : Phase) :=
    SoftProfileCoulomb.positive_at (hf _ (hl s hs)) ht z
  have hE (z : Phase) := infoGram_coordinate_density_envelope hd hB (fun η=>f η t z)
    (fun η hη=>SoftProfileCoulomb.positive_at (hf η hη) ht z) (hreg z)
    (fun η hη i=>hscore η hη z i) η hη i
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : Phase) :
      HasDerivWithinAt (fun b=>f (line b) t z) (g' s z) (Icc 0 1) s :=
    (hE z).1 s hs
  have hG (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : Phase) : |g' s z| ≤ C*f (line a) t z :=
    ((hE z).2 a ha s hs).2.2
  have hM : Continuous (g' a) := by
    have hfC := ((hf _ (hl a ha)).regularity.slice_contDiff t ht).continuous
    have hS := infoGram_closed_box_score_continuity hd hH (fun η z=>Real.log (f η t z))
      (fun η hη=>((hf η hη).regularity.slice_contDiff t ht).continuous.log
        (fun z=>(SoftProfileCoulomb.positive_at (hf η hη) ht z).ne'))
      hreg hess (hl a ha) i
    exact hfC.mul (hS.const_mul _)
  have hi (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : Integrable (f (line s) t) :=
    (hf _ (hl s hs)).classical.integrable t ht
  have hI : Integrable (g' a) := ((hi a ha).const_mul C).mono' hM.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z=>by simpa only [Real.norm_eq_abs] using hG a ha z)
  have hz : (∫ z,g' a z)=0 := infoGram_within_mass_zero volume (convex_Icc 0 1) ha
    (uniqueDiffOn_Icc (by norm_num) a ha) (fun s=>f (line s) t) g' (fun z=>C*f (line a) t z)
    ((hi a ha).const_mul C) hi (fun s hs=>hmass _ (hl s hs))
    (Filter.Eventually.of_forall fun z s hs=>hD s hs z)
    (Filter.Eventually.of_forall fun z s hs=>by simpa only [Real.norm_eq_abs] using hG s hs z)
  refine ⟨hD,hI,hz,?_⟩
  intro x
  let K (z : Phase) := rieszKernel 2 (x-z.1)
  have hKm : Measurable K := (measurable_rieszKernel 2).comp (measurable_const.sub measurable_fst)
  have hK : Integrable (fun z=>f (line a) t z*‖K z‖) := by
    have h := soft_phase_riesz_kernel_integrable (hf _ (hl a ha)) ht x
    simpa only [norm_smul,Real.norm_of_nonneg (hpos a ha _).le] using h.norm
  have hDom (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (z : Phase) :
      |g' s z| * ‖K z‖ ≤ C*(f (line a) t z*‖K z‖) :=
    (mul_le_mul_of_nonneg_right (hG s hs z) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  refine ⟨(hK.const_mul C).mono' (hM.measurable.smul hKm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z=>by
      simpa only [norm_smul,Real.norm_eq_abs] using hDom a ha z),?_⟩
  exact infoGram_within_field_parameter ht x (fun s=>f (line s)) g'
    (convex_Icc 0 1) ha (fun s hs=>hf _ (hl s hs))
    (Filter.Eventually.of_forall fun z s hs=>hD s hs z) _ (hK.const_mul C)
    (Filter.Eventually.of_forall fun z s hs=>hDom s hs z)

end RieszChaos.ProofsB
