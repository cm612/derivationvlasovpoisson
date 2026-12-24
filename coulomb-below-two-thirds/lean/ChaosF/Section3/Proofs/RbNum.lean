module

public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: the exponent inequalities of `reach_bound` (prefix `rch_`)

All exponents are real numbers in terms of `eta = 10⁻⁶`.  For `β ∈ BetaRange` and `c_* ≤ g ≤ E_*` each
inequality below holds with the margin `rch_delta = 10⁻⁵`; the expressions are affine in `(β, g)`, so the
proofs are linear arithmetic on the two intervals.  Names follow the plan (`n1` to `n9`); `rch_J2e g` is the
exponent of `J₂(g)`, and `θ_r`, `B_r`, `D'` are written out.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3

/-- The margin of every exponent inequality. -/
noncomputable def rch_delta : ℝ := 1 / 100000

/-- The exponent of `J₂(g)`: `J₂ = sc (rch_J2e g) N`. -/
noncomputable def rch_J2e (g : ℝ) : ℝ := (S3.T2 g / 3 - 1 / 1000) * eP

/-- n1: `N/ε · H_s/h₀ ≤ d₀` in exponents. -/
theorem rch_n1 (β : ℝ) (hβ : BetaRange β) : 2 * es β + eH - eh0 ≤ ed0 - rch_delta := by
  obtain ⟨h1, h2⟩ := hβ
  simp only [es, eH, eh0, ed0, eP, eta, rch_delta]
  norm_num
  linarith

/-- n2: `H D_c ≪ B_c`. -/
theorem rch_n2 : eH + ed0 ≤ eb - rch_delta := by
  simp only [eH, ed0, eb, eta, rch_delta]
  norm_num

/-- n3 (list 1): the size of the first list. -/
theorem rch_n3 (β g : ℝ) (hβ : BetaRange β) (hg : cStar ≤ g ∧ g ≤ EStar) :
    2 * es β + S3.T1 g * eP - eD cStar + v1 g * eP ≤ -rch_delta := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨hg1, hg2⟩ := hg
  simp only [es, eD, ed0, eP, eta, rch_delta, S3.T1, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n4 (list 2): the size of the second list. -/
theorem rch_n4 (β g : ℝ) (hβ : BetaRange β) (hg : cStar ≤ g ∧ g ≤ EStar) :
    2 * es β + S3.T2 g * eP - eD g + v2 g * eP ≤ -rch_delta := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨hg1, hg2⟩ := hg
  simp only [es, eD, ed0, eP, eta, rch_delta, S3.T2, v2, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 1`: `B₁ ≤ -2 v₁ P` exponent, with `B₁ = θ₁ + eW`, `θ₁ = eH - T₁ eP`. -/
theorem rch_n5a_one (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T1 g * eP + eW ≤ -2 * v1 g * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eW, eP, eta, rch_delta, S3.T1, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 1`, mesh: `B₁ + v₁ P ≤ θ₁ - δ`. -/
theorem rch_n5b_one (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T1 g * eP + eW + v1 g * eP ≤ eH - S3.T1 g * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eW, eP, eta, rch_delta, S3.T1, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 1`: `B₁ + v₁ P ≤ D' - δ`, with `D' = eH + (c - g) eP`. -/
theorem rch_n5c_one (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T1 g * eP + eW + v1 g * eP ≤ eH + (cStar - g) * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eW, eP, eta, rch_delta, S3.T1, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 1`, shift: `B₁` dominates the displacement scale `max(eb + E P, eH + ed0 + E P)`. -/
theorem rch_n5d_one (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eb + EStar * eP + rch_delta ≤ eH - S3.T1 g * eP + eW ∧
      eH + ed0 + EStar * eP + rch_delta ≤ eH - S3.T1 g * eP + eW := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eW, eb, ed0, eP, eta, rch_delta, S3.T1, affineLevel, cStar, EStar] at *
  norm_num at *
  constructor <;> linarith

/-- n5, `r = 2`: `B₂ ≤ -2 v₂ P - δ`, with `B₂ = θ₂ + eW - J₂`. -/
theorem rch_n5a_two (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T2 g * eP + eW - rch_J2e g ≤ -2 * v2 g * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [rch_J2e, eH, eW, eP, eta, rch_delta, S3.T2, v2, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 2`, mesh: `B₂ + v₂ P ≤ θ₂ - δ`. -/
theorem rch_n5b_two (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T2 g * eP + eW - rch_J2e g + v2 g * eP ≤ eH - S3.T2 g * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [rch_J2e, eH, eW, eP, eta, rch_delta, S3.T2, v2, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 2`: `B₂ + v₂ P ≤ D' - δ`. -/
theorem rch_n5c_two (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eH - S3.T2 g * eP + eW - rch_J2e g + v2 g * eP ≤ eH + (cStar - g) * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [rch_J2e, eH, eW, eP, eta, rch_delta, S3.T2, v2, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n5, `r = 2`, shift. -/
theorem rch_n5d_two (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) :
    eb + EStar * eP + rch_delta ≤ eH - S3.T2 g * eP + eW - rch_J2e g ∧
      eH + ed0 + EStar * eP + rch_delta ≤ eH - S3.T2 g * eP + eW - rch_J2e g := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [rch_J2e, eH, eW, eb, ed0, eP, eta, rch_delta, S3.T2, affineLevel, cStar, EStar] at *
  norm_num at *
  constructor <;> linarith

/-- n6: the mean sharp sum, `1 + ep + 4 es - eD c - eD g + (T₁+T₂) P + 3θ₁ + 3θ₂ + 4 eW - 2 J₂ - 3 D' ≤ -δ`. -/
theorem rch_n6 (β g : ℝ) (hβ : BetaRange β) (hg : cStar ≤ g ∧ g ≤ EStar) :
    1 + ep + 4 * es β - eD cStar - eD g + (S3.T1 g + S3.T2 g) * eP + 3 * (eH - S3.T1 g * eP) + 3 * (eH - S3.T2 g * eP)
      + 4 * eW - 2 * rch_J2e g - 3 * (eH + (cStar - g) * eP) ≤ -rch_delta := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨hg1, hg2⟩ := hg
  simp only [es, eD, ed0, ep, eH, eW, eP, eta, rch_delta, rch_J2e, S3.T1, S3.T2, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n7: `eH ≤ -v₁ P - δ`. -/
theorem rch_n7a (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) : eH + v1 g * eP ≤ -rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eP, eta, rch_delta, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n7: `eW + v₁ P ≤ -δ`. -/
theorem rch_n7b (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) : eW + v1 g * eP ≤ -rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eW, eP, eta, rch_delta, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n7: `-v₁ P ≤ -δ`. -/
theorem rch_n7c (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) : -(v1 g * eP) ≤ -rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eP, eta, rch_delta, v1, affineLevel, cStar, EStar] at *
  norm_num at *
  linarith

/-- n8: `2 eH ≤ D' - δ`. -/
theorem rch_n8 (g : ℝ) (hg : cStar ≤ g ∧ g ≤ EStar) : 2 * eH ≤ eH + (cStar - g) * eP - rch_delta := by
  obtain ⟨hg1, hg2⟩ := hg
  simp only [eH, eP, eta, rch_delta, cStar, EStar] at *
  norm_num at *
  linarith

/-- n9: `d_* E ≤ H - δ` and `d_* E ≤ d_s - δ`. -/
theorem rch_n9a : eD EStar ≤ eH - rch_delta := by
  simp only [eD, ed0, eH, eP, eta, rch_delta, EStar]
  norm_num

/-- n9: `D_E ≤ d_s - δ`. -/
theorem rch_n9b : eD EStar ≤ eds - rch_delta := by
  simp only [eD, ed0, eds, eP, eta, rch_delta, EStar]
  norm_num

/-- `2 c_* < E_*`, with margin. -/
theorem rch_n9c : (2 * cStar - EStar) * eP ≤ -rch_delta := by
  simp only [eP, eta, rch_delta, cStar, EStar]
  norm_num

/-- `a_* < 2 c_*`, with margin. -/
theorem rch_n9d : (aStar - 2 * cStar) * eP ≤ -rch_delta := by
  simp only [eP, eta, rch_delta, aStar, cStar]
  norm_num

/-- The exact identity `D' + D_g = H + D_c`. -/
theorem rch_dprime_eq (g : ℝ) : (eH + (cStar - g) * eP) + eD g = eH + eD cStar := by
  simp only [eD]
  ring

end ChaosF.Proofs
