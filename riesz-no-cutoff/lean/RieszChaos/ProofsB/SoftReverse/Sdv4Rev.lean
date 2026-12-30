module

public import RieszChaos.ProofsB.SoftReverse.Sdv4Log
public import RieszChaos.ProofsB.SoftReverse.SdgRow

/-! # The reversed kernel term without the row hypothesis (prefix `sdv4_`, H5)

`sdv3_rev` and `sdv3_hs` take the row hypothesis `hrow` as part of `Sdv3Setup`.  Here `hrow` is
derived from the row bound `sdg_row` for the reversed data (`sdy_reverse`), with the choice
`ℓ = 1 + log (1/d)` (so that `1 ≤ ℓ` holds for every `d ∈ (0,1]`), and `Cr = sdv4_Cr C C₂`, the
constant of `sdg_row C C₂`.  All constants depend only on `C`, `C₂` (and `C₁` for the generic
bound), never on `d, T, t₀, χ, g, Φ`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The row constant `Cr = C'` of `sdg_row C C₂` (a choice of the existential). -/
noncomputable def sdv4_Cr (C C₂ : ℝ) : ℝ := (sdg_row C C₂).choose

/-- **Row bound for the reversed data.**  The hypothesis `hrow` of `Sdv3Setup`, with `ℓ = 1 + log(1/d)`,
follows from `sdg_row` applied to `sdy_reverse`. -/
lemma sdv4_hrow (C C₂ : ℝ) {d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    ∀ s ∈ softTimeInterval t₀, ∀ t ∈ softTimeInterval t₀, s ≤ t → ∀ z : Phase,
      ∫ z', (Ot.P s t z z') ^ 2 ∂(vlasovMeasure (sdyRevG t₀ g) 0)
        ≤ sdv4_Cr C C₂ * (t - s) * (1 + (1 + Real.log (1 / d))) := by
  intro s hs t ht' hst z
  have hr := sdy_reverse hD h0 ht
  have hb := (sdg_row C C₂).choose_spec.2 d t₀ χ (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) hr Ot s hs t ht'
    hst z
  have hC0 := (sdg_row C C₂).choose_spec.1
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hD.d_pos).2 hD.d_le)
  have h1 : sdv4_Cr C C₂ * (t - s) * (1 + Real.log (1 / d))
      ≤ sdv4_Cr C C₂ * (t - s) * (1 + (1 + Real.log (1 / d))) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0 (sub_nonneg.2 hst))
  exact hb.1.trans h1

/-- The setup of the reversed kernel term, with `hrow` derived and `ℓ = 1 + log(1/d)`. -/
noncomputable def sdv4_setup {C C₁ C₂ d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    Sdv3Setup C C₁ C₂ (sdv4_Cr C C₂) d T t₀ χ g Φ where
  hD := hD
  h0 := h0
  ht := ht
  O := O
  Ot := Ot
  ℓ := 1 + Real.log (1 / d)
  hℓ := by
    have := Real.log_nonneg ((one_le_div hD.d_pos).2 hD.d_le)
    linarith
  hrow := sdv4_hrow C C₂ hD h0 ht Ot

/-- **H5, the reversed kernel term (`sdv3_rev` without `hrow`).**  The constant `C'` depends only on
`C, C₁, C₂`; the term has the kernel `-Ot.P 0 t₀ (flip z) (flip w)`, and its operators are the
transports by the flip isometry of `A_t_R Ot.U t₀` and of `Ot.U 0 t₀ Ot.U 0 t₀* - 1`. -/
theorem sdv4_rev (C C₁ C₂ : ℝ) : ∃ C' : ℝ, ∀ (d T t₀ : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))),
    ∃ (r : RvsRevKernel (vlasovMeasure g t₀) (1 + Real.log (1 / d)) (C' / d) C' (C' * t₀))
      (E : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) ≃ₗᵢ[ℝ] Lp ℝ 2 (vlasovMeasure g t₀)),
      (∀ z w, r.H z w = -Ot.P 0 t₀ (sdyFlip z) (sdyFlip w)) ∧
      r.𝒞 = sdv3_conjE E (A_t_R Ot.U t₀) ∧
      r.D = sdv3_conjE E (Ot.U 0 t₀ ∘L ContinuousLinearMap.adjoint (Ot.U 0 t₀) - 1) ∧
      hsNorm r.D r.hsD = hsNorm (A_t_R O.U t₀) (sdv3_isHS_of_res (O.spectral t₀ ⟨h0.le, ht⟩)) :=
  ⟨sdv3_Cp C₂ (sdv4_Cr C C₂), fun _ _ _ _ _ _ hD h0 ht O Ot =>
    ⟨sdv3_term (sdv4_setup hD h0 ht O Ot), sdv3_E (sdv4_setup hD h0 ht O Ot),
      fun _ _ => rfl, rfl, rfl, sdv3_hs (sdv4_setup hD h0 ht O Ot)⟩⟩

/-- **H5, the Hilbert--Schmidt norm (`sdv3_hs` without `hrow`).**  For the term of `sdv4_setup`, the
norm of `D` is the norm of `A_t_R O.U t₀`; the term depends only on `C, C₂` through `sdv4_Cr C C₂`. -/
theorem sdv4_hs {C C₁ C₂ d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    hsNorm (sdv3_term (sdv4_setup hD h0 ht O Ot)).D (sdv3_term (sdv4_setup hD h0 ht O Ot)).hsD
      = hsNorm (A_t_R O.U t₀) (sdv3_isHS_of_res (O.spectral t₀ ⟨h0.le, ht⟩)) :=
  sdv3_hs (sdv4_setup hD h0 ht O Ot)

end RieszChaos.ProofsB
