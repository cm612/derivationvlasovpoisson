module

public import ChaosF.Section7.Proofs.MkrMajorant2
public import ChaosF.Section7.Proofs.MkrFactor1
public import ChaosF.Section6.Proofs.CoarseJcap
public import ChaosF.Section6.Proofs.FrozenWeight
public import ChaosF.Section6.Proofs.ProbeNearIdentity
public import ChaosF.Section6.Proofs.ProbeTime
public import ChaosF.Section6.Proofs.RestorePriceAssembly

/-! # Part F, marker block: auxiliary facts of the restoration (MkrRestAux)

* `mkr_phi_lipschitz`: the profile `φ` of `Prof.Ok` is globally Lipschitz.
* `mkr_scale_order`: `R ≤ Y_f`, `R ≤ Y_v`, `Y_v ≤ U_v` for large `N`.
* `mkr_case_unit`: the profiles of `MarkCase` take values in `[0,1]`.
* `mkr_cand_mono`: a candidate on a subinterval of the horizon is a candidate on `[α, θ]`.
* `mkr_integral_le_of_lintegral`: a nonnegative integrand whose lower integral is bounded.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped NNReal ENNReal RealInnerProductSpace
open S6

theorem mkr_phi_lipschitz (P : Prof) (hP : P.Ok) : ∃ L : ℝ≥0, LipschitzWith L P.φ := by
  have hd : Continuous (deriv P.φ) := hP.φ.smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.continuousOn (s := Icc (1:ℝ) 2))
  have hzero : ∀ r, r ∉ Icc (1:ℝ) 2 → deriv P.φ r = 0 := by
    intro r hr
    by_cases h1 : r < 1
    · have hev : P.φ =ᶠ[nhds r] fun _ => (1:ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds h1) (fun x hx => hP.φ.inner x (le_of_lt hx))
      rw [hev.deriv_eq, deriv_const]
    · have h2 : 2 < r := by
        by_contra h2
        exact hr ⟨not_lt.mp h1, not_lt.mp h2⟩
      have hev : P.φ =ᶠ[nhds r] fun _ => (0:ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) (fun x hx => hP.φ.outer x (le_of_lt hx))
      rw [hev.deriv_eq, deriv_const]
  refine ⟨Real.toNNReal (max M 0), lipschitzWith_of_nnNorm_deriv_le
    (hP.φ.smooth.differentiable (by simp)) (fun x => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · exact (hM x hx).trans (le_max_left M 0)
  · rw [hzero x hx, norm_zero]
    exact le_max_right M 0

theorem mkr_pow_le_scales (N : ℕ) (hN : 1 ≤ (N:ℝ)) :
    scRf N ≤ scYf N ∧ scRf N ≤ scYv N ∧ scYv N ≤ scUv N := by
  refine ⟨?_, ?_, ?_⟩
  · unfold scRf scYf powScale; exact mkr_pow_le _ _ (by norm_num) N hN
  · unfold scRf scYv powScale; exact mkr_pow_le _ _ (by norm_num) N hN
  · unfold scYv scUv powScale; exact mkr_pow_le _ _ (by norm_num) N hN

theorem mkr_case_unit {P : Prof} (hP : P.Ok) {N : ℕ} (hN : 0 < N) {a₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ : ℝ} (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    (∀ t, E₁ t ∈ Icc (0:ℝ) 1) ∧ (∀ t, E₂ t ∈ Icc (0:ℝ) 1) := by
  obtain ⟨K, hK⟩ := hP.φm.1
  obtain ⟨-, h1, h2, -⟩ := mkr_case_facts K hK hP.φm.2.1 hN hcase
  exact ⟨fun t => ⟨(h1 t).1, (h1 t).2⟩, fun t => ⟨(h2 t).1, (h2 t).2⟩⟩

theorem mkr_cand_mono {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N) (A : ℝ) {t₁ t₂ : ℝ}
    (ha : F.α ≤ t₁) (hb : t₂ ≤ F.θ) (i j : Fin N) (h : F.Cand s Zh A (Icc t₁ t₂) i j) :
    F.Cand s Zh A (Icc F.α F.θ) i j := by
  obtain ⟨hne, hfast, t, ht, hr⟩ := h
  exact ⟨hne, hfast, t, ⟨le_trans ha ht.1, le_trans ht.2 hb⟩, hr⟩

theorem mkr_integral_le_of_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (D : ℝ) (hD : 0 ≤ D)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal D) : (∫ x, f x ∂μ) ≤ D := by
  by_cases hA : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hA]
    exact ENNReal.toReal_le_of_le_ofReal hD h
  · rw [integral_undef (fun hi => hA hi.aestronglyMeasurable)]
    exact hD

end ChaosF.S7
