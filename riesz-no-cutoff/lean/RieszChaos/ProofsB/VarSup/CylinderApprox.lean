module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Approximation by continuous functions of finitely many coordinates (TeX 698–715) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ι → Ω → ℝ} {X Y : Ω → ℝ}

/-- A continuous function of a finite list of observations. -/
def VarSupCylinder (F : ι → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  ∃ (d : ℕ) (a : Fin d → ι) (g : (Fin d → ℝ) → ℝ),
    Continuous g ∧ ∀ z, X z = g (fun i => F (a i) z)

/-- An almost-sure limit of continuous cylinder functions. -/
def VarSupApprox (μ : Measure Ω) (F : ι → Ω → ℝ) (X : Ω → ℝ) : Prop :=
  ∃ U : ℕ → Ω → ℝ, (∀ n, VarSupCylinder F (U n)) ∧
    ∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (X z))

theorem varSup_cylinder_meas (h : VarSupCylinder F X) (hf : ∀ i, Measurable (F i)) :
    Measurable X := by
  obtain ⟨d,a,g,hg,he⟩ := h
  rw [show X = fun z => g (fun i => F (a i) z) from funext he]
  exact hg.measurable.comp (measurable_pi_iff.mpr fun i => hf (a i))

theorem varSup_approx_basic (μ : Measure Ω) (h : VarSupCylinder F X) : VarSupApprox μ F X :=
  ⟨fun _ => X, fun _ => h, ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem varSup_approx_const (μ : Measure Ω) (F : ι → Ω → ℝ) (c : ℝ) :
    VarSupApprox μ F (fun _ => c) :=
  varSup_approx_basic μ ⟨0, Fin.elim0, fun _ => c, continuous_const, fun _ => rfl⟩

theorem varSup_approx_coord (μ : Measure Ω) (F : ι → Ω → ℝ) (i : ι) :
    VarSupApprox μ F (F i) :=
  varSup_approx_basic μ ⟨1, fun _ => i, fun v => v 0, continuous_apply _, fun _ => rfl⟩

omit [MeasurableSpace Ω] in
theorem varSup_cylinder_combine (hx : VarSupCylinder F X) (hy : VarSupCylinder F Y)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    VarSupCylinder F (fun z => g (X z,Y z)) := by
  obtain ⟨d,a,u,hu,he⟩ := hx
  obtain ⟨e,b,v,hv,hf⟩ := hy
  refine ⟨d+e, Fin.append a b, fun w =>
    g (u (fun i => w (Fin.castAdd e i)), v (fun j => w (Fin.natAdd d j))), ?_, ?_⟩
  · exact hg.comp ((hu.comp (continuous_pi fun i => continuous_apply _)).prodMk
      (hv.comp (continuous_pi fun j => continuous_apply _)))
  · intro z
    simp only [he, hf, Fin.append_left, Fin.append_right]

theorem varSup_approx_combine (hx : VarSupApprox μ F X) (hy : VarSupApprox μ F Y)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    VarSupApprox μ F (fun z => g (X z,Y z)) := by
  obtain ⟨u,hu,hux⟩ := hx
  obtain ⟨v,hv,hvy⟩ := hy
  refine ⟨fun n z => g (u n z,v n z),fun n => varSup_cylinder_combine (hu n) (hv n) g hg,?_⟩
  filter_upwards [hux,hvy] with z hz hw
  exact (hg.tendsto _).comp (hz.prodMk_nhds hw)

end RieszChaos.ProofsB
