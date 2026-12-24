module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A fibre exponential bound for the independent second colour passes
to the original array on any good event whose first-colour marks are
admissible. No selection or measure of the projected good set is
needed: one just supplies per-fibre bounds on a containing event. -/
theorem signed_fibre_laplace {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (p : ι → Prop) [DecidablePred p]
    (G : Set (ι → α)) (hG : MeasurableSet G)
    (H : (ι → α) → ℝ≥0∞) (hH : Measurable H) (B : ℝ≥0∞)
    (hfibre : ∀ v : {i // p i} → α, let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
      ∫⁻ w : {i // ¬p i} → α,
        G.indicator H (e.symm (v,w)) ∂(Measure.pi fun _ : {i // ¬p i} => μ) ≤ B) :
    ∫⁻ Z in G, H Z ∂(Measure.pi fun _ : ι => μ) ≤ B := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
  let μ₁ := Measure.pi fun _ : {i // p i} => μ
  let μ₂ := Measure.pi fun _ : {i // ¬p i} => μ
  let P := Measure.pi fun _ : ι => μ
  have hmp : MeasurePreserving e P (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  have hh : Measurable (G.indicator H) := hH.indicator hG
  change (∫⁻ Z in G, H Z ∂P) ≤ B
  rw [←lintegral_indicator hG,←(hmp.symm e).lintegral_comp_emb (e.symm.measurableEmbedding)
    (G.indicator H)]
  change (∫⁻ q, (G.indicator H ∘ e.symm) q ∂μ₁.prod μ₂) ≤ B
  rw [lintegral_prod _ (hh.comp e.symm.measurable).aemeasurable]
  exact (lintegral_mono hfibre).trans_eq (by simp)

/-- Average a Laplace inequality over any independent auxiliary
randomization and then apply a Chernoff threshold on the good event. -/
theorem signed_averaged_laplace_tail {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (μ : Measure Ω) [SFinite μ] (ρ : Measure C) [IsProbabilityMeasure ρ]
    (G : Set Ω) (hG : MeasurableSet G) (Y : Ω → ℝ) (hY : Measurable Y)
    (Z : Ω → C → ℝ≥0∞) (hZ : Measurable (Function.uncurry Z))
    (l s : ℝ) (hl : 0 ≤ l) (B : ℝ≥0∞)
    (hcomp : ∀ x∈G, ENNReal.ofReal (Real.exp (l*Y x)) ≤ ∫⁻ c, Z x c ∂ρ)
    (hbound : ∀ c, ∫⁻ x in G, Z x c ∂μ ≤ B) :
    μ (G ∩ {x | s ≤ Y x}) ≤ B / ENNReal.ofReal (Real.exp (l*s)) := by
  have hdom : (∫⁻ x in G, ENNReal.ofReal (Real.exp (l*Y x)) ∂μ) ≤ B := by
    calc
      _ ≤ ∫⁻ x in G, ∫⁻ c, Z x c ∂ρ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hG] with x hx
        exact hcomp x hx
      _ = ∫⁻ c, ∫⁻ x in G, Z x c ∂μ ∂ρ :=
        lintegral_lintegral_swap hZ.aemeasurable
      _ ≤ _ := (lintegral_mono hbound).trans_eq (by simp)
  let k := ENNReal.ofReal (Real.exp (l*s))
  have hk : 0 < k := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (l*Y x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul hY))
  have hsub : {x | s ≤ Y x} ⊆ {x | k ≤ ENNReal.ofReal (Real.exp (l*Y x))} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hl))
  rw [inter_comm,←Measure.restrict_apply' hG]
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hm.aemeasurable hk.ne'
    ENNReal.ofReal_ne_top).trans ?_)
  gcongr

end ChaosF.S7
