module

public import RieszChaos.ProofsB.Cut.SymbolProjection
public import RieszChaos.ProofsB.Cut.SymbolTailPair
public import RieszChaos.ProofsB.M3.SymShell

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs Set
open scoped InnerProductSpace

noncomputable def cut_symbol_mean (μ : Measure Phase) (α : ℝ) (χ : ℝ → ℝ)
    (r : ℝ) (a : Phase → Pos) (z : Phase) :=
  ∫ w, mthree_raw_symbol_shell α χ r a z w ∂μ

theorem cut_symbol_mean_formula {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {a : Phase → Pos} (ha : Continuous a) {M : ℝ} (hM : ∀ z, ‖a z‖ ≤ M) (z : Phase) :
    cut_symbol_mean (vlasovMeasure f s) α χ r a z =
      ⟪a z,shellRieszField α χ r f s (position z)⟫_ℝ -
        ∫ w, ⟪a w,shellRieszKernel α χ r (position z-position w)⟫_ℝ ∂vlasovMeasure f s := by
  let K := shellRieszKernel α χ r
  have hm : Measurable K := (mthree_kernel_smooth hχ hr).continuous.measurable
  obtain ⟨C,hC,H⟩ := mthree_kernel_jet_bounds (α := α) hχ 0
  have hk (x : Pos) : ‖K x‖ ≤ C*r^(-α) := by
    have h := H r hr 0 le_rfl x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by split <;> norm_num))
  let x := position z
  let μ := vlasovMeasure f s
  have hi : Integrable (fun y : Phase => K (x-position y)) μ := by
    unfold μ
    rw [pr_vlasov_integrable hf.toC2 hs]
    exact pr_bounded_integrable hf.toC2 hs hm hk x
  have hj : Integrable (fun w : Phase => ⟪a w,K (x-position w)⟫_ℝ) μ := by
    refine (hi.norm.const_mul M).mono'
      (ha.measurable.inner (hm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _))
  have he : (∫ y : Phase, K (x-position y) ∂μ) = shellRieszField α χ r f s x := by
    unfold μ
    rw [pr_vlasov_integral hf.toC2 hs]
    exact pr_fubini_bounded hf.toC2 hs hm hk x
  unfold cut_symbol_mean
  have h := mthree_symbol_shell_first_mean (α := α) (r := r) (χ := χ) (a := a) z hi hj
  change (∫ w, mthree_raw_symbol_shell α χ r a z w ∂μ) =
    ⟪a z,∫ y : Phase, K (x-position y) ∂μ⟫_ℝ - _ at h
  rw [he] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cut_symbol_scalar_jets {p : E → Pos} {g : Pos → ℝ}
    (hp : ContDiff ℝ 3 p) (hg : ContDiff ℝ 3 g) (q : E)
    {C B r u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hu : 0 ≤ u)
    (hpB : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j p q‖ ≤ C * u)
    (hgB : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (p q)‖ ≤ B * r ^ (-(j : ℝ))) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (g ∘ p) q‖ ≤
      6 * (max 1 C) ^ 3 * B * ((r + u) / r) ^ k := by
  let L := (r + u) / r
  have hL : 1 ≤ L := (le_div_iff₀ hr).2 (by linarith)
  have hp' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 3) :
      ‖iteratedFDeriv ℝ j p q‖ ≤ C * r * L ^ j := by
    refine (hpB j hj hjn).trans ?_
    calc
      C * u ≤ C * (r + u) := by gcongr; linarith
      _ = C * r * L := by dsimp [L]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hL hj) (mul_nonneg hC hr.le)
  have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa only [h6, L] using
    mthree_norm_comp_jets hp hg q hr (zero_le_one.trans hL) hp' hgB

end RieszChaos.ProofsB
