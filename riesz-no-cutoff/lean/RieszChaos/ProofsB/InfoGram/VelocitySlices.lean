module

public import RieszChaos.ProofsB.InfoGram.EncounterVolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Positive-volume opposite cosine slices in three-dimensional velocity boxes -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped ENNReal

noncomputable def infoGram_sliceInterval (neg : Bool) (L ε : ℝ) (i : Fin 3) : Set ℝ :=
  if i = 0 then Icc (-ε) ε ∩ {x : ℝ | 3/4 ≤ (if neg then -1 else 1 : ℝ) * Real.cos (L*x)}
  else
    let c : ℝ := if i = 1 then (if neg then -1 else 1) else 0
    Icc (c-ε) (c+ε)

noncomputable def infoGram_velocitySlice (neg : Bool) (L ε : ℝ) : Set Pos :=
  {v | ∀ i : Fin 3, v i ∈ infoGram_sliceInterval neg L ε i}

theorem infoGram_velocity_slice_mass (neg : Bool) (L ε : ℝ) (hL : 0 < L)
    (hε : 0 < ε) (hlen : 8*Real.pi ≤ L*(2*ε)) :
    MeasurableSet (infoGram_velocitySlice neg L ε) ∧
      ENNReal.ofReal ((2*ε)^3/48) ≤ volume (infoGram_velocitySlice neg L ε) := by
  let s := infoGram_sliceInterval neg L ε
  let p : Set (Fin 3 → ℝ) := (univ : Set (Fin 3)).pi s
  have hs (i) : MeasurableSet (s i) := by
    unfold s infoGram_sliceInterval
    split
    · refine measurableSet_Icc.inter (measurableSet_le measurable_const ?_)
      exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable
    · exact measurableSet_Icc
  have hp : MeasurableSet p := MeasurableSet.pi (to_countable _) (fun i _ => hs i)
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hvol : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have he : e ⁻¹' infoGram_velocitySlice neg L ε = p := by
    ext v
    simp [e,p,infoGram_velocitySlice,s]
  have hinv : e.symm ⁻¹' p = infoGram_velocitySlice neg L ε := by
    rw [← he,← preimage_comp]
    simp only [e,MeasurableEquiv.self_comp_symm,preimage_id]
  have hm : MeasurableSet (infoGram_velocitySlice neg L ε) := hinv ▸ hp.preimage e.symm.measurable
  refine ⟨hm,?_⟩
  rw [← hvol.measure_preimage hm.nullMeasurableSet,he,MeasureTheory.volume_pi_pi]
  have h0 : ENNReal.ofReal ((2*ε)/48) ≤ volume (s 0) := by
    have H := infoGram_cosine_mass neg hL (a := -ε) (b := ε) (by linarith)
    simpa only [s,infoGram_sliceInterval,if_true,sub_neg_eq_add,← two_mul] using H
  have hother (i : Fin 3) (hi : i ≠ 0) : volume (s i) = ENNReal.ofReal (2*ε) := by
    rw [show s i = _ from if_neg hi, Real.volume_Icc]
    congr 1
    ring
  rw [Fin.prod_univ_three,hother 1 (by decide),hother 2 (by decide)]
  calc
    ENNReal.ofReal ((2*ε)^3/48) =
        ENNReal.ofReal ((2*ε)/48) * ENNReal.ofReal (2*ε) * ENNReal.ofReal (2*ε) := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' h0 le_rfl) le_rfl

end RieszChaos
