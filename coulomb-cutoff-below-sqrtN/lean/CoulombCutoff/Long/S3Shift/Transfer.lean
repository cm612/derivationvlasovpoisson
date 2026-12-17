module

public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Long.S3Shift.TransferAux
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Transfer of exceptional sets through the change of variables (rev3 §3.3)

Realises the last paragraph of rev3 §3 (L1069-1071, R3.3.10; node B.3.10): "the area formula for
`S` on this image, followed by Cauchy-Schwarz in `eq:det`, now transfers an exception of mass
`e^{-A'p}` at cost at most `e^{o(p) - A'p/2}`; take `A' > 2A`". Route
(`lintegral_abs_det_fderiv_eq_addHaar_image`): for `𝒮 ⊆ Config N` the set of original
configurations whose new variables lie in `𝒮 ∩ image` is `S(𝒮 ∩ image)`, and
`G_t(S(E)) = ∫_E G_t(S Z̃) |det DS(Z̃)| dZ̃ = ∫_E [G_t(S Z̃) det DS(Z̃)/G_t(Z̃)] dG_t(Z̃)`;
Cauchy-Schwarz bounds this by `G_t(E)^{1/2} (∫_{image} [..]² dG_t)^{1/2}`, and the second factor
is `e^{o(p)}` by `eq:det` and `exp_linear_term_le` with `c' = -2`.

Lean form: `G_t(S(𝒮 ∩ image)) ≤ e^{δ p - A' p/2}` for every `A' ∈ ℝ`, `δ > 0`, `N ≥ N₀(A', δ, …)`
and every `𝒮` with `G_t(𝒮) ≤ e^{-A' p}`; `image = ShiftImage` (B.3.9), `S = shiftInverse`
(B.3.3), `G_t = (g_t dz)^{⊗N}`; `o(p)` is `δ p` for every `δ > 0`.
Differs from the paper: stated for the image `ShiftImage` of the good set, as required by the
`det_expansion` and `exp_linear_term_le` (`|h| ≤ b̂` as hypothesis); good original configurations
are mapped into it by `velocityChange_exists` (B.3.7) and `shiftImage_of_good` (B.3.9); outer
measure (D3).

Proof (decomposition, `TransferAux.lean`): `S` is only Lipschitz, so the area formula
(`s3Transfer_abstract`) is applied on `ShiftImage ∩ D`, `D` the configurations at which every
pair map `d_{ik}` is differentiable (`s3Transfer_ae_pairDiff`: `μ(ShiftImage \ D) = 0`;
`s3Transfer_image_null_of_locallyLipschitz` with `shiftInverse_locallyLipschitz_of`: its image is
null); the pointwise Jacobian bound is `det_expansion` (at points where every `d_{ik}` is
differentiable) through `s3Transfer_ratio_le`; injectivity is `shiftInverse_injOn_shiftImage`;
measurability `shiftImage_measurableSet`; `G_t = λ.withDensity ∏ g_t` is
`initialLaw_eq_withDensity`; `exp_linear_term_le` with `c' = -2`, `δ`, and `eq:det` with `δ/2`.

Main declarations: `transfer_through_change`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Transfer through `S`** (rev3 L1069-1071, R3.3.10; B.3.10). -/
theorem transfer_through_change :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ CΛ c₀ C₁ C₂ : ℝ, 0 < c₀ →
    ∀ A' : ℝ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z y : Phase,
        |hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t z y| ≤
          bHat (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
            (CΛ * lScale N ^ σ) N (mLong β κ N) t z y) →
      ∀ S : Set (Config N),
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) S ≤
          ENNReal.ofReal (Real.exp (-(A' * pLong β κ N))) →
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
                (mLong β κ N) t ''
              (S ∩ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
                (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N)) ≤
          ENNReal.ofReal (Real.exp (δ * pLong β κ N - A' * pLong β κ N / 2)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨σ₁, hσ₁, H1⟩ := det_expansion ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨σ₂, hσ₂, H2⟩ := exp_linear_term_le ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨σ₃, hσ₃, H3⟩ := shiftInverse_injOn_shiftImage ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨N₄, H4⟩ := dPair_pair_locallyLipschitz ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  refine ⟨min σ₁ (min σ₂ σ₃), lt_min hσ₁ (lt_min hσ₂ hσ₃), ?_⟩
  intro σ hσ hσle Cσ CΛ c₀ C₁ C₂ hc₀ A' δ hδ
  have hs1 : σ ≤ σ₁ := hσle.trans (min_le_left _ _)
  have hs2 : σ ≤ σ₂ := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : σ ≤ σ₃ := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N₁, H1'⟩ := H1 σ hσ hs1 Cσ c₀ C₁ C₂ hc₀ (δ / 2) (by positivity)
  obtain ⟨N₂, H2'⟩ := H2 σ hσ hs2 Cσ CΛ c₀ C₁ C₂ hc₀ (-2) δ hδ
  obtain ⟨N₃, H3'⟩ := H3 σ hσ hs3 Cσ c₀ C₁ C₂ CΛ
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ 2)), ?_⟩
  intro f φ hsol N hN Kε hK t ht hb 𝒮 h𝒮
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3, hN4, hN5⟩ := hN
  obtain ⟨hgm, hgpos⟩ := s3Transfer_refDensity_facts hD hsol hN5 ht
  have hμ : Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) =
      (volume : Measure (Config N)).withDensity
        (fun Z => ∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (Z i))) :=
    initialLaw_eq_withDensity hgm
  have := s3Transfer_config_isAddHaar N
  have hFl := H4 f φ hsol N hN4 Kε hK t ht
  have hρm : Measurable
      (fun Z : Config N => ∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (Z i))) :=
    Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hgm.comp (measurable_pi_apply i))
  have hρ0 : ∀ Z : Config N, ∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (Z i)) ≠ 0 :=
    fun Z => Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 (hgpos _)).ne'
  have hρt : ∀ Z : Config N, ∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (Z i)) ≠ ⊤ :=
    fun Z => ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  have hDnull : (volume : Measure (Config N))
      (ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N \
        {Z : Config N | ∀ i k, i ≠ k → DifferentiableAt ℝ
          (fun p : Phase × Phase => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair
            Kε N (mLong β κ N) t p.1 p.2) (Z i, Z k)}) = 0 :=
    measure_mono_null (fun _ hx => hx.2) (ae_iff.1 (s3Transfer_ae_pairDiff hFl))
  have hpt : ∀ Zt ∈ ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N ∩
        {Z : Config N | ∀ i k, i ≠ k → DifferentiableAt ℝ
          (fun p : Phase × Phase => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair
            Kε N (mLong β κ N) t p.1 p.2) (Z i, Z k)},
      (∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t
          (shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (mLong β κ N) t Zt i))) *
        ENNReal.ofReal |(fderiv ℝ (shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N)
          f φ) Kε (mLong β κ N) t) Zt).det| ≤
      ENNReal.ofReal (Real.exp (δ / 2 * pLong β κ N - ∑ i, ∑ k ∈ Finset.univ.erase i,
          hShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
            (referenceDensity ϕ Cg W fin φ N) N (mLong β κ N) t (Zt i) (Zt k))) *
        ∏ i, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (Zt i)) := by
    rintro Zt ⟨⟨hgood, hη, -⟩, hdiff⟩
    obtain ⟨hdet, hlog⟩ := H1' f φ hsol N hN1 Kε hK t ht Zt hgood hη hdiff
    exact s3Transfer_ratio_le hgpos _ _ hdet hlog
  have hexp := H2' f φ hsol N hN2 Kε hK t ht hb
  rw [hμ] at hexp h𝒮
  rw [hμ]
  have key := s3Transfer_abstract (volume : Measure (Config N)) hρm hρ0 hρt
    (shiftImage_measurableSet ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN5 Kε hK t ht
      Cb σ Cσ c₀ C₁ C₂ CΛ)
    (s3Transfer_measurableSet_pairDiff _) hDnull
    (fun A _ hA => s3Transfer_image_null_of_locallyLipschitz _
      (shiftInverse_locallyLipschitz_of _ Kε _ t hFl) hA)
    (fun Zt hZt => shiftInverse_differentiableAt_of_pairDiff _ Kε _ t hZt.2)
    (H3' f φ hsol N hN3 Kε hK t ht) hpt hexp h𝒮
  refine key.trans (le_of_eq ?_)
  congr 2
  ring

end CoulombCutoff
