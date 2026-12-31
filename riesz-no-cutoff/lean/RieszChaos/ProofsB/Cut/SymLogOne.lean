module
public import RieszChaos.ProofsB.Cut.SymLogPhase
public import RieszChaos.ProofsB.Cut.SymMidTrial

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The common translation argument uses just the first phase derivative. -/
structure cut_sym_profile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop extends BaseProfile α T f where
  log_one : ∃ M ≥ 0, ∀ t ∈ profileTimeInterval T, ∀ z,
    ‖iteratedFDeriv ℝ 1 (Real.log ∘ f t) z‖ ≤ M

theorem cut_sym_profile_of_base {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hp : UniformPolynomialLogDerivativeBounds T f) (hflo : IsVlasovFrame α T f Φ) :
    cut_sym_profile α T f := by
  obtain ⟨C,hC,HC⟩ := cut_sym_log_initial hf hflo
  obtain ⟨hcd,⟨B,hB,HB⟩,_⟩ := cut_symbol_flow_uniform hα hf hp hflo (m:=1) le_rfl
  have h0 : (0:ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  refine ⟨hf,C*B,by positivity,?_⟩
  intro t ht z
  have hl : LipschitzWith (C*B).toNNReal (Real.log ∘ f t) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have hd (q : Phase) : ‖fderiv ℝ (Φ 0 t) q‖ ≤ B := by
      rw [← norm_iteratedFDeriv_one]
      exact HB 0 h0 t ht 1 le_rfl le_rfl q
    have hxy := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := Φ 0 t)
      (fun q _ => (hcd 0 h0 t ht).differentiable (by simp) q) (fun q _ => hd q)
      (mem_univ y) (mem_univ x)
    rw [Real.coe_toNNReal _ (by positivity),Real.norm_eq_abs,Function.comp_apply,
      Function.comp_apply,cut_sym_density_transport hf hflo ht,cut_sym_density_transport hf hflo ht,
      mul_assoc]
    exact (HC _ _).trans (mul_le_mul_of_nonneg_left hxy hC)
  rw [norm_iteratedFDeriv_one]
  exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_eq (Real.coe_toNNReal _ (by positivity))

theorem cut_sym_data.profile {D : CutTrial} {R : ℕ → ℝ} (h : cut_sym_data D R) :
    cut_sym_profile 2 D.T D.g :=
  cut_sym_profile_of_base (by constructor <;> norm_num) h.base h.poly h.frame

end RieszChaos.ProofsB
