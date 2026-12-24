module

public import RieszChaos.Proofs.TbGrid3
public import RieszChaos.Proofs.KernelAdjoint

/-!
# The kernel of `J_t` (brief `tb_link`, step 1)

For one time `s` in the profile interval, the symmetrised generator `b_s = T_s + T_s^*`
has the kernel `bKernel K s`:
`⟪g, b_s k⟫ = ∬ bKernel K s p.1 p.2 · k(p.2) · g(p.1) dμ dμ`.
This is the single-time identity; the time integral is handled in a later step.

Main result: `tb_inner_bs`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Single-time kernel identity for `b_s = T_s + T_s^*` (Schur integrability from
`IsSchurKernel`, representation from the propagator data). -/
theorem tb_inner_bs (D : LinearisedPropagatorData 2 T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    (hSch : IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel 2 f D.Φ s))
    (g k : Lp ℝ 2 (vlasovMeasure f 0)) :
    inner ℝ g (b_s D.Tfam s k) =
      ∫ p : Phase × Phase, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2 *
        (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  set K : Phase → Phase → ℝ := pulledBackKernel 2 f D.Φ s with hK
  have hrep : RepresentsIntegralOperator K (D.Tfam s) := D.propagator.represents s hs
  have hI : ∀ a b : Lp ℝ 2 (vlasovMeasure f 0), Integrable (fun p : Phase × Phase => K p.1 p.2 * (a : Phase → ℝ) p.2 *
      (b : Phase → ℝ) p.1) (((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    fun a b => RieszChaos.Proofs.op_integrable_schur_mul hSch.measurable hSch.row hSch.column a b
  -- first summand: ⟪g, T k⟫
  have h1 : inner ℝ g (D.Tfam s k) = ∫ p : Phase × Phase, K p.1 p.2 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1 ∂(((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [real_inner_comm]
    exact RieszChaos.Proofs.op_inner_eq_integral hrep k g (hI k g)
  -- second summand: ⟪g, T^* k⟫ = ⟪T g, k⟫
  have hsw : ∫ p : Phase × Phase, K p.2 p.1 * (g : Phase → ℝ) p.1 * (k : Phase → ℝ) p.2
      ∂(((vlasovMeasure f 0).prod (vlasovMeasure f 0))) = ∫ p : Phase × Phase, K p.1 p.2 * (g : Phase → ℝ) p.2 * (k : Phase → ℝ) p.1
      ∂(((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    integral_prod_swap (fun q : Phase × Phase => K q.1 q.2 * (g : Phase → ℝ) q.2 * (k : Phase → ℝ) q.1)
  have h2 : inner ℝ g ((ContinuousLinearMap.adjoint (D.Tfam s)) k) = ∫ p : Phase × Phase,
      K p.2 p.1 * (k : Phase → ℝ) p.2 * (g : Phase → ℝ) p.1 ∂(((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [ContinuousLinearMap.adjoint_inner_right,
      RieszChaos.Proofs.op_inner_eq_integral hrep g k (hI g k), ← hsw]
    congr 1
    ext p
    ring
  have hI2 : Integrable (fun p : Phase × Phase => K p.2 p.1 * (k : Phase → ℝ) p.2 *
      (g : Phase → ℝ) p.1) (((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    refine ((hI g k).swap).congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hb : b_s D.Tfam s k = D.Tfam s k + (ContinuousLinearMap.adjoint (D.Tfam s)) k := rfl
  rw [hb, inner_add_right, h1, h2, ← integral_add (hI k g) hI2]
  congr 1
  ext p
  simp only [bKernel, symmetrisedKernel, transposedKernel]
  ring

end RieszChaos
