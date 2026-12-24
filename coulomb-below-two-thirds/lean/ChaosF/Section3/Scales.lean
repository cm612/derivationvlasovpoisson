module

public import ChaosF.Setting.Scales

/-! # Part F, Section 3: the scales of L736-790 (node F-G1)

All scales are powers of `N`; the exponent of `x` is `x.exp` below, and `x ≪ y` is the strict inequality of the exponents.  `P = N^(20069 η) = W^(-1/4)`.
`section3_exponents` contains every displayed comparison of L766-783, uniformly for `7/10 ≤ β ≤ 739/1000`.
-/

@[expose] public section

namespace ChaosF

namespace S3

/-- `(a_*, c_*, E_*, ℓ_*)`. -/
noncomputable def aStar : ℝ := 21413 / 10000
noncomputable def cStar : ℝ := 10722 / 10000
noncomputable def EStar : ℝ := 21473 / 10000
noncomputable def lStar : ℝ := 10752 / 10000
/-- `ξ_* = 0.0030`. -/
noncomputable def xiStar : ℝ := 30 / 10000

/-- The affine function on `[c_*, E_*]` with the endpoint values `y₀`, `y₁`. -/
noncomputable def affineLevel (y₀ y₁ g : ℝ) : ℝ := y₀ + (g - cStar) / (EStar - cStar) * (y₁ - y₀)

noncomputable def v1 (g : ℝ) : ℝ := affineLevel (32434 / 10000) (29040 / 10000) g
noncomputable def v2 (g : ℝ) : ℝ := affineLevel (30 / 10000) (7188 / 10000) g
noncomputable def T1 (g : ℝ) : ℝ := affineLevel (30 / 10000) (3425 / 10000) g
noncomputable def T2 (g : ℝ) : ℝ := affineLevel (25397 / 10000) (29216 / 10000) g

/-- The exponent of `P`. -/
noncomputable def eP : ℝ := 20069 * eta
noncomputable def ep : ℝ := 100315 * eta
noncomputable def eH : ℝ := -173979 * eta
noncomputable def eh : ℝ := -260880 * eta
noncomputable def ed : ℝ := -370559 * eta
noncomputable def eW : ℝ := -80276 * eta
noncomputable def eWr : ℝ := -86549 * eta
noncomputable def ed0 : ℝ := -217305 * eta
noncomputable def eb : ℝ := -391223 * eta
noncomputable def eh0 : ℝ := -217614 * eta
noncomputable def eds : ℝ := -130440 * eta
noncomputable def ebs : ℝ := -304358 * eta
noncomputable def eU : ℝ := -43635 * eta
/-- `h_s = N^(-252000/10^6)`. -/
noncomputable def ehs : ℝ := -252000 * eta
/-- The exponent of `s`. -/
noncomputable def es (β : ℝ) : ℝ := (β - 1) / 2
/-- `B_g = b P^g`, `D_g = d₀ P^g`. -/
noncomputable def eB (g : ℝ) : ℝ := eb + g * eP
noncomputable def eD (g : ℝ) : ℝ := ed0 + g * eP
/-- `h_e = h₀ P^(-a_*)`, `U_m = U_* P^(-ℓ_*)`; `b_m = B_{ℓ_*}`, `d_m = D_{ℓ_*}`. -/
noncomputable def ehe : ℝ := eh0 - aStar * eP
noncomputable def eUm : ℝ := eU - lStar * eP
/-- `ρ_m = N H b² U_*⁴`, `ρ_s = ρ_m P^(-2ℓ_*)`. -/
noncomputable def eRhoM : ℝ := 1 + eH + 2 * eb + 4 * eU
noncomputable def eRhoS : ℝ := eRhoM - 2 * lStar * eP

end S3

open S3 in
/-- The displayed inequalities of L766-783. -/
theorem section3_exponents (β : ℝ) (hβ : BetaRange β) :
    (eh < eH ∧ eH < eWr ∧ eWr < eW ∧ 1 + 3 * eH + 6 * eWr < 0 ∧ ed < -(1 / 3) ∧ eb < -(1 / 3)) ∧
    (eB lStar < eB aStar ∧ eB aStar < eB EStar ∧ eB EStar < ebs ∧ ebs < ehe ∧ ehe < eH + eWr ∧ 1 + eh0 + 2 * eb < 0) ∧
    (ed0 < es β ∧ es β < eds ∧ eds < eWr ∧ eD lStar < eD EStar ∧ eD EStar < eds ∧ eds < eUm ∧ 2 * es β - ed0 < eU ∧ eWr < eU) ∧
    (ebs < eH + eUm ∧ eB aStar < eH + eUm ∧ 2 * eH + eU < eds ∧ eH + ed0 < eb ∧ eH + eds < ebs ∧ eds + EStar * eP < eU) ∧
    (eRhoM < 0 ∧ eRhoS < 0 ∧ 1 + eh0 + 2 * eB lStar + eRhoM < 0 ∧ 1 + eh0 + 2 * ebs + eRhoS < 0) ∧
    (eH + ebs < ed0 ∧ eH + (ep - 1 - eb) / 2 < ed0 ∧ eH + ep - 1 - 2 * eb < ed0 ∧ 2 * es β - eU < ed0 ∧
      2 * es β + eH - eh0 < ed0) ∧
    (2 * es β - eWr < ed0 + aStar * eP ∧ 2 * es β + eH - ehe < ed0 + aStar * eP ∧ ed0 + aStar * eP < eH ∧
      1 + eH + 2 * ebs + 4 * eUm < 0 ∧ 2 * es β < ehs ∧ ehs < eh0 ∧ 1 + 3 * ehs + 2 * eds < 0) ∧
    eH + EStar * eP < 0 ∧ 1 + eH + 2 * ebs + 4 * eU < 2 * lStar * eP := by
  obtain ⟨h1, h2⟩ := hβ
  simp only [eh, eH, eWr, eW, ed, eb, eB, eP, lStar, aStar, EStar, ebs, ehe, eh0, ed0, es, eds, eD, eUm, eU, eRhoM, eRhoS, ep, ehs, eta]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

end ChaosF
