module

public import RieszChaos.ProofsB.Cut.RepSymMark
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Polynomial dependence on two initial marks allows any fixed moment
under the ordinary sampling law. -/
theorem cut_tree_mark_power {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (flow : IndependentVlasovFlow α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (k r : ℕ) :
    ∃ C ≥ 0, ∀ N : ℕ, ∀ s ∈ profileTimeInterval T, ∀ i j : Fin N,
    ∀ (P : Config N → ℝ), Measurable P → ∀ B : ℝ, 0 ≤ B →
    (∀ Z, |P Z| ≤ B * (japaneseBracket (Z i)^k + japaneseBracket (Z j)^k)) →
    Integrable (fun Z => |P Z|^r) (productLaw f s N) ∧
      (∫ Z, |P Z|^r ∂productLaw f s N) ≤ C * B^r := by
  obtain ⟨L,hL,H⟩ := cut_repeat_sym_mark_moment hf (r*k)
  refine ⟨(2:ℝ)^(r-1)*(L+L),by positivity,?_⟩
  intro N s hs i j P hP B hB hb
  let μ := productLaw f s N
  let _ : IsProbabilityMeasure (vlasovMeasure f s) := hf.isProbabilityMeasure_vlasovMeasure hframe hs
  let g := fun i (Z : Config N) => japaneseBracket (Z i)^(r*k)
  have hi (i : Fin N) : Integrable (g i) μ := cut_repeat_sym_integrable_eval hf hs N i _
  have hg (i : Fin N) : (∫ Z, g i Z ∂μ) ≤ L := by
    unfold g μ
    rw [cut_repeat_sym_moment_eval (T := T)]
    exact H s hs
  let K := B^r * (2:ℝ)^(r-1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpt (Z : Config N) : |P Z|^r ≤ K * (g i Z + g j Z) := by
    let a := japaneseBracket (Z i)^k
    let b := japaneseBracket (Z j)^k
    have ha : 0 ≤ a := pow_nonneg (japaneseBracket_pos _).le _
    have hbb : 0 ≤ b := pow_nonneg (japaneseBracket_pos _).le _
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb Z) r).trans ?_
    change (B*(a+b))^r ≤ K*(g i Z+g j Z)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (add_pow_le ha hbb r) (pow_nonneg hB _)).trans_eq ?_
    simp only [K,g,a,b,pow_mul,Nat.mul_comm k r]
    ring
  have hI := ((hi i).add (hi j)).const_mul K
  have hp : Integrable (fun Z => |P Z|^r) μ := by
    have hm : Measurable (fun Z : Config N => |P Z|^r) := by
      simpa only [Real.norm_eq_abs] using hP.norm.pow_const r
    refine hI.mono' hm.aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt Z
  refine ⟨hp,(integral_mono hp hI hpt).trans ?_⟩
  rw [integral_const_mul]
  change K * (∫ Z, g i Z + g j Z ∂μ) ≤ _
  rw [integral_add (hi i) (hi j)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hg i) (hg j)) hK).trans_eq (by dsimp [K]; ring)

end RieszChaos.ProofsB
