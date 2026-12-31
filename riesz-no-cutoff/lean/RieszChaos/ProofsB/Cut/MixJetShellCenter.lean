module

public import RieszChaos.ProofsB.Cut.MixSymbolReg
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetShellField
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.MarkAddTransport
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- Separate centring of the shell kernel. Because the field terms are part of the kernel, only
the bound of the symbol is used, and no integration by parts. -/
theorem cut_mix_shell_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {r : ℝ} (hr : 0 < r)
    (ha : Continuous (D.a N t)) {S : ℝ} (hS : ∀ z, ‖D.a N t z‖ ≤ S) :
    IsSeparatelyCentred (vlasovMeasure (D.F N) t) (cut_mix_q D r N t) := by
  let μ := vlasovMeasure (D.F N) t
  let _ : IsProbabilityMeasure μ := D.prob N hN t ht
  let K := shellRieszKernel D.α D.χ r
  let E := shellRieszField D.α D.χ r (D.F N) t
  let c := cut_mix_c D r N t
  obtain ⟨C, hC, HK⟩ := mthree_kernel_jet_bounds (α := D.α) D.hχ 0
  obtain ⟨Cf, hCf, HE⟩ := cut_mix_shell_field_jets D hm
  obtain ⟨B, hB, HB⟩ := cut_mix_density_bracket D hm 0
  have hKm : Continuous K := (mthree_kernel_smooth D.hχ hr).continuous
  have hEm : Continuous E := (HE N hN r hr t ht).1.continuous
  have hG : Continuous (cut_mix_G D r N t) := cut_mix_G_continuous D hN ht hr ha hS
  have hKb (x : Pos) : ‖K x‖ ≤ C * r ^ (-D.α) := by
    have h := HK r hr 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    by_cases hx : ‖x‖ ≤ 2 * r
    · simpa [K, hx] using h
    · exact (by simpa [K, hx] using h : ‖K x‖ ≤ 0).trans (by positivity)
  have hEb (x : Pos) : ‖E x‖ ≤ Cf * r ^ (3 - D.α) := by
    have h := (HE N hN r hr t ht).2 0 (by omega) x
    simpa only [E, norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using h
  have hnn (z : Phase) : 0 ≤ D.F N t z := (HB N t ht z).1
  have hmeasF : Measurable (D.F N t) := D.meas N hN t ht
  -- bounds
  have hXb (x : Pos) (w : Phase) :
      ‖⟪D.a N t w, K (position w - x)⟫_ℝ‖ ≤ S * (C * r ^ (-D.α)) :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hS w) (hKb _) (norm_nonneg _) ((norm_nonneg _).trans (hS w)))
  have hYb (w : Phase) : ‖⟪D.a N t w, E (position w)⟫_ℝ‖ ≤ S * (Cf * r ^ (3 - D.α)) :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hS w) (hEb _) (norm_nonneg _) ((norm_nonneg _).trans (hS w)))
  have hLb (z w : Phase) :
      ‖cut_mix_lin D r N t z w‖ ≤ S * (C * r ^ (-D.α) + Cf * r ^ (3 - D.α)) := by
    unfold cut_mix_lin
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hS z) ((norm_sub_le _ _).trans (add_le_add (hKb _) (hEb _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hS z)))
  have hGb (x : Pos) : ‖cut_mix_G D r N t x‖ ≤ S * (C * r ^ (-D.α)) := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun w => hXb x w)
    rw [probReal_univ, mul_one] at h
    exact h
  -- continuity
  have hXc (x : Pos) : Continuous fun w : Phase => ⟪D.a N t w, K (position w - x)⟫_ℝ :=
    ha.inner (hKm.comp (continuous_fst.sub continuous_const))
  have hYc : Continuous fun w : Phase => ⟪D.a N t w, E (position w)⟫_ℝ :=
    ha.inner (hEm.comp continuous_fst)
  have hLzc (z : Phase) : Continuous fun w : Phase => cut_mix_lin D r N t z w := by
    unfold cut_mix_lin
    exact continuous_const.inner
      ((hKm.comp (continuous_const.sub continuous_fst)).sub continuous_const)
  have hLwc (z : Phase) : Continuous fun w : Phase => cut_mix_lin D r N t w z := by
    unfold cut_mix_lin
    exact ha.inner ((hKm.comp (continuous_fst.sub continuous_const)).sub (hEm.comp continuous_fst))
  have hGc : Continuous fun w : Phase => cut_mix_G D r N t (position w) :=
    hG.comp continuous_fst
  -- integrability of bounded continuous functions on the probability space
  have hint {E : Type} [NormedAddCommGroup E] (g : Phase → E) (hg : Continuous g) (B' : ℝ)
      (hB' : ∀ w, ‖g w‖ ≤ B') : Integrable g μ :=
    (integrable_const B').mono' hg.aestronglyMeasurable (ae_of_all _ hB')
  have hI1 (z : Phase) : Integrable (fun w => cut_mix_lin D r N t z w) μ :=
    hint _ (hLzc z) _ (fun w => hLb z w)
  have hI2 (z : Phase) : Integrable (fun w => cut_mix_lin D r N t w z) μ :=
    hint _ (hLwc z) _ (fun w => hLb w z)
  have hI4 : Integrable (fun w => cut_mix_G D r N t (position w)) μ :=
    hint _ hGc _ (fun w => hGb (position w))
  -- the kernel as a function of the second argument
  have hKint (y : Phase) : Integrable (fun w : Phase => K (position y - position w)) μ :=
    hint _ (hKm.comp (continuous_const.sub continuous_fst)) _ (fun w => hKb _)
  have hmean (y : Phase) : ∫ w, K (position y - position w) ∂μ = E (position y) :=
    cut_slice_kernel_fubini (f := D.F N) (s := t) hmeasF hnn (fun u : Pos => K (position y - u))
      (hKint y)
  -- first half: the linear term with the first argument fixed
  have hfirst (z : Phase) : ∫ w, cut_mix_lin D r N t z w ∂μ = 0 := by
    have hv : ∫ w, (K (position z - position w) - E (position z)) ∂μ = 0 := by
      rw [integral_sub (hKint z) (integrable_const _), hmean z, integral_const]
      simp
    have h := integral_inner (𝕜 := ℝ)
      (hKint z |>.sub (integrable_const (E (position z)))) (D.a N t z)
    calc ∫ w, cut_mix_lin D r N t z w ∂μ
        = ∫ w, ⟪D.a N t z, K (position z - position w) - E (position z)⟫_ℝ ∂μ := rfl
      _ = ⟪D.a N t z, ∫ w, (K (position z - position w) - E (position z)) ∂μ⟫_ℝ := h
      _ = 0 := by rw [hv, inner_zero_right]
  -- second half: the linear term with the second argument fixed
  have hsecond (z : Phase) :
      ∫ w, cut_mix_lin D r N t w z ∂μ = cut_mix_G D r N t (position z) - c := by
    have hXi : Integrable (fun w : Phase => ⟪D.a N t w, K (position w - position z)⟫_ℝ) μ :=
      hint _ (hXc (position z)) _ (fun w => hXb (position z) w)
    have hYi : Integrable (fun w : Phase => ⟪D.a N t w, E (position w)⟫_ℝ) μ :=
      hint _ hYc _ hYb
    calc ∫ w, cut_mix_lin D r N t w z ∂μ
        = ∫ w, (⟪D.a N t w, K (position w - position z)⟫_ℝ - ⟪D.a N t w, E (position w)⟫_ℝ) ∂μ := by
          congr 1
          funext w
          unfold cut_mix_lin
          exact inner_sub_right _ _ _
      _ = (∫ w, ⟪D.a N t w, K (position w - position z)⟫_ℝ ∂μ) -
            ∫ w, ⟪D.a N t w, E (position w)⟫_ℝ ∂μ := integral_sub hXi hYi
      _ = cut_mix_G D r N t (position z) - c := rfl
  -- the field term integrated against the law
  have hG3 : ∫ w, cut_mix_G D r N t (position w) ∂μ = c := by
    have hFc : Continuous fun p : Phase × Phase =>
        ⟪D.a N t p.2, K (position p.2 - position p.1)⟫_ℝ :=
      (ha.comp continuous_snd).inner
        (hKm.comp ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)))
    have hFint : Integrable (Function.uncurry fun x y : Phase =>
        ⟪D.a N t y, K (position y - position x)⟫_ℝ) (μ.prod μ) :=
      (integrable_const (S * (C * r ^ (-D.α)))).mono' hFc.aestronglyMeasurable
        (ae_of_all _ fun p => hXb (position p.1) p.2)
    have hinner (y : Phase) :
        ∫ x, ⟪D.a N t y, K (position y - position x)⟫_ℝ ∂μ = ⟪D.a N t y, E (position y)⟫_ℝ :=
      (integral_inner (𝕜 := ℝ) (hKint y) (D.a N t y)).trans (congrArg _ (hmean y))
    have hsw := integral_integral_swap (μ := μ) (ν := μ)
      (f := fun x y : Phase => ⟪D.a N t y, K (position y - position x)⟫_ℝ) hFint
    calc ∫ w, cut_mix_G D r N t (position w) ∂μ
        = ∫ x, ∫ y, ⟪D.a N t y, K (position y - position x)⟫_ℝ ∂μ ∂μ := rfl
      _ = ∫ y, ∫ x, ⟪D.a N t y, K (position y - position x)⟫_ℝ ∂μ ∂μ := hsw
      _ = ∫ y, ⟪D.a N t y, E (position y)⟫_ℝ ∂μ := by
          congr 1
          funext y
          exact hinner y
      _ = c := rfl
  -- separate centring in the first argument
  have hq (z : Phase) : ∫ w, cut_mix_q D r N t z w ∂μ = 0 := by
    have hA : Integrable (fun w => cut_mix_lin D r N t z w + cut_mix_lin D r N t w z) μ :=
      (hI1 z).add (hI2 z)
    have hB : Integrable
        (fun w => cut_mix_G D r N t (position z) + cut_mix_G D r N t (position w)) μ :=
      (integrable_const _).add hI4
    have h1 := hfirst z
    have h2 := hsecond z
    have hAB : Integrable (fun w => (cut_mix_lin D r N t z w + cut_mix_lin D r N t w z) -
        (cut_mix_G D r N t (position z) + cut_mix_G D r N t (position w))) μ := hA.sub hB
    unfold cut_mix_q
    rw [integral_add hAB (integrable_const _), integral_sub hA hB,
      integral_add (integrable_const _) hI4, integral_add (hI1 z) (hI2 z)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hG3]
  refine ⟨fun z => hq z, fun z' => ?_⟩
  have e : (fun z => cut_mix_q D r N t z z') = fun z => cut_mix_q D r N t z' z :=
    funext fun z => cut_mix_q_symm D r N t z z'
  show ∫ z, cut_mix_q D r N t z z' ∂μ = 0
  rw [e]
  exact hq z'

end RieszChaos.ProofsB
