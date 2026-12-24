module

public import ChaosF.Section3.Scales

/-! # Part F, Section 3: exponent inequalities for `displaced_recipients` (prefix `dp_`)

All scales are powers of `N`. Exponents: `eP`, `eH`, `eb`, `ed0`, `eU`, `es β = (β-1)/2` (so `s² = N^(2 es β)`),
`P^r = d₀/s²` gives the exponent `r * eP = ed0 - 2 * es β`. The charge is `q = 1/N` (mass, TeX L84), so `q = N^(-1)`.
Each lemma is one exponent comparison of the plan `dispbrief.md`, uniform in `β ∈ BetaRange`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3

lemma dp_eP_pos : 0 < eP := by
  unfold eP eta; norm_num

/-- `b P^(3E+ξ) ≪ H_s`. -/
lemma dp_e1 (β : ℝ) (hβ : BetaRange β) : eb + (3 * EStar + xiStar) * eP < eH := by
  obtain ⟨_, _⟩ := hβ
  unfold eb eP eH EStar xiStar eta; norm_num

/-- `B_E ≪ H_s U_*`. -/
lemma dp_e2 (β : ℝ) (hβ : BetaRange β) : eb + EStar * eP < eH + eU := by
  obtain ⟨_, _⟩ := hβ
  unfold eb eP eH eU EStar eta; norm_num

/-- `N H_s b² s² ≪ d₀`. -/
lemma dp_e3 (β : ℝ) (hβ : BetaRange β) : 1 + eH + 2 * eb + 2 * es β < ed0 := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es eb eH ed0 eta; norm_num; linarith

/-- `s²/U_* ≪ d₀`. -/
lemma dp_e4 (β : ℝ) (hβ : BetaRange β) : 2 * es β - eU < ed0 := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es eU ed0 eta; norm_num; linarith

/-- `N H_s b² ≪ P^r`, i.e. `1 + eH + 2 eb < r eP = ed0 - 2 es β`. -/
lemma dp_e5 (β : ℝ) (hβ : BetaRange β) : 1 + eH + 2 * eb < ed0 - 2 * es β := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es eb eH ed0 eta; norm_num; linarith

/-- `E - ξ < r`, i.e. `(E - ξ) eP < ed0 - 2 es β`. -/
lemma dp_e6 (β : ℝ) (hβ : BetaRange β) : (EStar - xiStar) * eP < ed0 - 2 * es β := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es ed0 eP EStar xiStar eta; norm_num; linarith

/-- `2 ξ < r`. -/
lemma dp_e7 (β : ℝ) (hβ : BetaRange β) : 2 * xiStar * eP < ed0 - 2 * es β := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es ed0 eP xiStar eta; norm_num; linarith

/-- `ξ < E/3`, `2c < E`. -/
lemma dp_e8 : 3 * xiStar < EStar ∧ 2 * cStar < EStar := by
  unfold xiStar EStar cStar; norm_num

/-- The exponent of the recipient cost `N p² b⁴ / H_s · P^(-2r) P^(4E+4ξ) ≪ p`. -/
lemma dp_e9 (β : ℝ) (hβ : BetaRange β) :
    1 + 2 * ep + 4 * eb - eH - 2 * (ed0 - 2 * es β) + (4 * EStar + 4 * xiStar) * eP < ep := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es ep eb eH ed0 EStar xiStar eP eta; norm_num; linarith

/-- The far part: `q P^r / (b U_*) ≪ d₀` with `q = N^(-1)`. -/
lemma dp_e10 (β : ℝ) (hβ : BetaRange β) : -1 + (ed0 - 2 * es β) - eb - eU < ed0 := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es eb eU ed0 eta; norm_num; linarith

/-- The far part: `q P^r / b · N H_s B_E² ≪ d₀` with `q = N^(-1)`. -/
lemma dp_e11 (β : ℝ) (hβ : BetaRange β) :
    -1 + (ed0 - 2 * es β) - eb + (1 + eH + 2 * (eb + EStar * eP)) < ed0 := by
  obtain ⟨h1, h2⟩ := hβ
  unfold es eb eH ed0 EStar eP eta; norm_num; linarith

/-- Combinatorial inequality, case `f + g - v ≥ ξ`. -/
lemma dp_comb1 (f g v : ℝ) (hf0 : 0 ≤ f) (hfE : f ≤ EStar) (hg0 : 0 ≤ g) (hgE : g ≤ EStar)
    (hv : 0 ≤ v) (hv3 : 3 * v ≤ 2 * f - g) (hfv : xiStar ≤ f + g - v) :
    max (2 * cStar - f) 0 - g + max v (f - g - xiStar) ≤ EStar - xiStar := by
  have hc : cStar = 10722 / 10000 := rfl
  have hE : EStar = 21473 / 10000 := rfl
  have hx : xiStar = 30 / 10000 := rfl
  rcases le_total (2 * cStar - f) 0 with h1 | h1 <;> rcases le_total v (f - g - xiStar) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; linarith
  · rw [max_eq_right h1, max_eq_left h2]; linarith
  · rw [max_eq_left h1, max_eq_right h2]; linarith
  · rw [max_eq_left h1, max_eq_left h2]; linarith

/-- Combinatorial inequality, case `f + g - v < ξ`: `2 max(f,g) < 2 r + 3g + v`, with `r > E - ξ`. -/
lemma dp_comb2 (f g v r : ℝ) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hv : 0 ≤ v) (hv3 : 3 * v ≤ 2 * f - g)
    (hfv : f + g - v < xiStar) (hr : EStar - xiStar < r) :
    2 * max f g < 2 * r + 3 * g + v := by
  unfold xiStar EStar at *
  have hr1 : (1 : ℝ) < r := by norm_num at hr; linarith
  rcases le_total f g with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

end ChaosF.Proofs
