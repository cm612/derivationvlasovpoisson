module

public import RieszChaos.ProofsB.Cut.SymbolProjectionShift

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

/-- Every spatial derivative lands on the smooth marginal. In particular
the radius exponent is independent of the derivative order and the
constant is uniform in the phase truncation. -/
noncomputable def cut_symbol_marginal_field (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ) (x : Pos) :=
  ∫ w, ⟪a t w,shellRieszKernel α χ r (x-position w)⟫_ℝ ∂vlasovMeasure f t

set_option maxHeartbeats 450000 in
theorem cut_symbol_field_uniform {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T,
      let G := cut_symbol_marginal_field α χ r f (mthree_truncated_symbol χ R a) t
      ContDiff ℝ n G ∧ ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m G x‖ ≤ C*r^(3-α) := by
  obtain ⟨A,hA,HA⟩ := cut_symbol_truncated_schwartz hf.schwartz ha hχ n 8
  obtain ⟨B,hB,HB⟩ := cut_symbol_shell_integral (α := α) hχ
  let V := ∫ v : Pos, (1+‖v‖^2)^(-(4:ℝ))
  have hV : 0 ≤ V := integral_nonneg fun _ => by positivity
  refine ⟨B*(A*V),by positivity,?_⟩
  intro R hR r hr t ht G
  let b := mthree_truncated_symbol χ R a
  let Q := f t • b t
  have hQ : ContDiff ℝ n Q := ((hf.schwartz.contDiff t ht).smul
    (mthree_truncated_symbol_smooth ha hχ R t ht)).of_le (by simp)
  have hbound : ∀ z, ∀ j ≤ n, japaneseBracket z^8*‖iteratedFDeriv ℝ j Q z‖ ≤ A := HA R hR t ht
  obtain ⟨hi,hv⟩ := cut_symbol_weighted_integrable hQ.continuous hA
    (fun z => by simpa only [norm_iteratedFDeriv_zero] using hbound z 0 (Nat.zero_le n))
  obtain ⟨hc,hj⟩ := cut_symbol_velocity_jets hQ hA hbound
  have he : G = cut_symbol_convolution (shellRieszKernel α χ r)
      (fun z : Pos => ∫ v : Pos, Q (z,v)) :=
    funext (cut_symbol_projection_shift hf ht hχ hr (a := b t) hi hv)
  obtain ⟨hk,hL⟩ := HB r hr
  obtain ⟨hcont,H⟩ := cut_symbol_convolution_jets (mthree_kernel_smooth hχ hr).continuous
    hk hc (show 0 ≤ A*V by positivity) hj
  rw [he]
  refine ⟨hcont,fun m hm x => (H m hm x).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hL (show 0 ≤ A*V by positivity)).trans_eq (by ring)

end RieszChaos.ProofsB
