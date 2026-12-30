module

public import RieszChaos.ProofsB.VarSup.Degree
public import RieszChaos.ProofsB.VarSup.OperatorSeries
public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.ProofsB.VarSup.Compose
public import RieszChaos.ProofsB.VarSup.Integrate

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProduct

private theorem varSup_rep_sections {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) μ := by
  obtain ⟨C,hC⟩ := hK.column
  have hf := Lp.aestronglyMeasurable f
  have hfi : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable (by norm_num)
  have hProd : Integrable (fun p : Phase × Phase => K p.1 p.2 * f p.2) (μ.prod μ) := by
    refine ⟨hK.measurable.aestronglyMeasurable.mul hf.comp_snd, ?_⟩
    change (∫⁻ p : Phase × Phase, ‖K p.1 p.2 * f p.2‖ₑ ∂μ.prod μ) < ⊤
    simp only [eNorm_mul]
    exact (op_schur_col hK.measurable C hC _ hf.eNorm).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hfi.2)
  exact hProd.prod_right_ae

private theorem varSup_rep_add {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K L : Phase → Phase → ℝ} {A B : VarSupOp μ}
    (hK : IsSchurKernel μ K) (hL : IsSchurKernel μ L)
    (hA : RepresentsIntegralOperator K A) (hB : RepresentsIntegralOperator L B) :
    RepresentsIntegralOperator (fun x z => K x z + L x z) (A + B) := by
  intro f
  filter_upwards [hA f, hB f, varSup_rep_sections hK f, varSup_rep_sections hL f,
    Lp.coeFn_add (A f) (B f)] with x hxA hxB hiK hiL hsum
  change (A f + B f : Lp ℝ 2 μ) x = _
  rw [hsum]
  change (A f : Phase → ℝ) x + (B f : Phase → ℝ) x = _
  rw [hxA,hxB]
  simp only [add_mul]
  exact (integral_add hiK hiL).symm

private theorem varSup_rep_finset_sum {μ : Measure Phase} [IsProbabilityMeasure μ]
    {ι : Type} (s : Finset ι) (K : ι → Phase → Phase → ℝ) (A : ι → VarSupOp μ)
    (hK : ∀ i ∈ s, ∃ R, VarSupUniform μ (K i) R)
    (hA : ∀ i ∈ s, RepresentsIntegralOperator (K i) (A i)) :
    (∃ R, VarSupUniform μ (fun x z => ∑ i ∈ s, K i x z) R) ∧
    RepresentsIntegralOperator (fun x z => ∑ i ∈ s, K i x z) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨0, measurable_const, ENNReal.zero_lt_top, fun x => by simp, fun z => by simp⟩, ?_⟩
    intro f
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    change (0 : Lp ℝ 2 μ) x = ∫ z : Phase, (0 : ℝ) * f z ∂μ
    rw [hx]
    simp
  | insert i s hi ih =>
    obtain ⟨⟨Q,hQ⟩,hrep⟩ := ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))
      (fun j hj => hA j (Finset.mem_insert_of_mem hj))
    obtain ⟨R,hR⟩ := hK i (Finset.mem_insert_self ..)
    simp only [Finset.sum_insert hi]
    exact ⟨⟨R+Q,hR.add hQ⟩,varSup_rep_add hR.schur hQ.schur (hA i (Finset.mem_insert_self ..)) hrep⟩

theorem varSup_degree_rep {μ : Measure Phase} [IsProbabilityMeasure μ] (B : ℕ → Phase → Phase → ℝ)
    (A : ℕ → VarSupOp μ) (hu : ∀ i, ∃ R, VarSupUniform μ (B i) R)
    (hr : ∀ i, RepresentsIntegralOperator (B i) (A i)) (n : ℕ) :
    RepresentsIntegralOperator (varSupDegree μ B n) (varSupOpDegree A n) := by
  choose R hR using hu
  have hAdj (i : ℕ) : RepresentsIntegralOperator (fun x z => B i z x) ((A i)†) :=
    representsIntegralOperator_adjoint_proof (hR i).schur (hr i)
  let K (i : ℕ) (x z : Phase) := ∫ y, B i y x * B (n-i) y z ∂μ
  let T (i : ℕ) := (A i)† * A (n-i)
  have huK (i : ℕ) : VarSupUniform μ (K i) (R i * R (n-i)) :=
    (hR i).flip.comp (hR (n-i))
  have hrK (i : ℕ) : RepresentsIntegralOperator (K i) (T i) :=
    varSup_rep_comp (hR i).flip.schur (hR (n-i)).schur (hAdj i) (hr (n-i))
  obtain ⟨⟨Q,hQ⟩,hsum⟩ := varSup_rep_finset_sum (Finset.range (n+1)) K T
    (fun i _ => ⟨_,huK i⟩) (fun i _ => hrK i)
  have hlin := varSup_rep_add (hR (n+1)).schur (hR (n+1)).flip.schur (hr (n+1)) (hAdj (n+1))
  exact varSup_rep_add ((hR (n+1)).add (hR (n+1)).flip).schur hQ.schur hlin hsum

end RieszChaos.ProofsB
