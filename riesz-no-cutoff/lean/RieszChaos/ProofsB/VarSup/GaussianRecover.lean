module

public import RieszChaos.ProofsB.VarSup.CylinderContinuity
public import RieszChaos.ProofsB.VarSup.GaussianLinear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

/-- A countable family with dense linear span determines every isonormal
coordinate as a measurable function of its observations, almost surely. -/
theorem varSup_gaussian_recover {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) (b : ℕ → H)
    (hb : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤) (x : H) :
    ∃ g : (ℕ → ℝ) → ℝ, Measurable g ∧ ∀ᵐ z ∂μ, g (fun i => W (b i) z) = W x z := by
  let B := Submodule.span ℝ (Set.range b)
  let obs (z : Ω) (i : ℕ) := W (b i) z
  have hspan (y : H) (hy : y ∈ B) :
      ∃ g : (ℕ → ℝ) → ℝ, Measurable g ∧ ∀ᵐ z ∂μ, g (obs z) = W y z := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨fun s => s i, measurable_pi_apply i, Eventually.of_forall fun _ => rfl⟩
    | zero =>
      refine ⟨fun _ => 0, measurable_const, ?_⟩
      simpa using (varSup_gaussian_linear hW (0 : H) 0 0 0).mono (fun _ h => h.symm)
    | add y v _ _ hy hv =>
      obtain ⟨gy, hgy, hey⟩ := hy
      obtain ⟨gv, hgv, hev⟩ := hv
      refine ⟨fun s => gy s + gv s, hgy.add hgv, ?_⟩
      have hlin : ∀ᵐ z ∂μ, W (y + v) z = W y z + W v z := by
        simpa only [one_smul, one_mul] using varSup_gaussian_linear hW y v 1 1
      filter_upwards [hey, hev, hlin] with z hz hz' hlin'
      rw [hz, hz', hlin']
    | smul r y _ hy =>
      obtain ⟨g, hg, he⟩ := hy
      refine ⟨fun s => r * g s, measurable_const.mul hg, ?_⟩
      have hlin : ∀ᵐ z ∂μ, W (r • y) z = r * W y z := by
        simpa only [zero_smul, add_zero, zero_mul] using varSup_gaussian_linear hW y 0 r 0
      filter_upwards [he, hlin] with z hz hlin'
      rw [hz, hlin']
  have hx : x ∈ closure (B : Set H) := by
    change x ∈ B.topologicalClosure
    rw [show B.topologicalClosure = ⊤ from hb]
    trivial
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨φ, _, hlim⟩ := varSup_cylinder_ae hW hulim
  choose g hg he using fun n => hspan (u (φ n)) (hu (φ n))
  refine ⟨fun s => limsup (fun n => g n s) atTop, Measurable.limsup hg, ?_⟩
  filter_upwards [ae_all_iff.2 he, hlim] with z hgz hz
  exact (hz.congr fun n => (hgz n).symm).limsup_eq

end RieszChaos.ProofsB
