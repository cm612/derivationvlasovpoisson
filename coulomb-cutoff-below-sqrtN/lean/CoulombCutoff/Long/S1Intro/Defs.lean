module

public import CoulombCutoff.Conventions
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Setting.ParticleSystem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Notation of rev3 Sections 1 and 2: exponents, scales, dispersion, occupation

Realises the inline definitions of rev3 §1.3 (L175-178), the dispersion hypothesis `eq:disp`
(L193-199), the exponent `δ_β` of Theorem 3 (L278), the scales of §2.2 (L598-620) and the
occupation condition `eq:occ` (L652-654); node B.1.12.

* `etaScale β N = η = (N ε)^{-1/2}`, `ε = cutoffScale β N = N^{-β}` (L175);
* `alphaBeta β = α_β = max((4β-1)/11, (29β-15)/10)`, `bBeta β = b_β = (1-α_β)/2` (L176-178);
* `deltaBeta β = δ_β = (2 - 3β + (1-β)/2 - α_β)/3` (Theorem 3, L278);
* `DispersionHyp ω f T c`: `eq:disp`, `|X_{t,s}(x,v) - X_{t,s}(x,v')| ≥ c (t-s) |v-v'|` for
  `0 ≤ s < t ≤ T`, `X_{t,s} = pr_x φ_{t,s}`;
* §2.2: `L = N^{1/42}` (`lScale`), `y = 42β - 21` (`yExp`), `M = (Nε²)^{-1}` (`MLong`),
  `a_*, a_0, e_0` (`aStar`, `aZero`, `eZero`), `a, γ, e` (`aExp`, `gammaExp`, `eExp`),
  `p = L^a`, `τ = L^{-γ}`, `m = L^{-e}` (`pLong`, `tauLong`, `mLong`), `M_1`, `A_*`
  (`M1Long`, `AStarLong`);
* `OccupationCondition β C₁ C₂ Z`: `eq:occ` with ball factor `C₁` and constant `C₂` (the
  paper's "occupation constants").

Differs from the paper:
* `eq:disp` is stated for every characteristic family `φ` of `f` (`IsVlasovCharacteristic`;
  unique by A.I4.1), so that it is a property of `f` alone (D17, Q33);
* the rev4 names `pScale`, `tauScale`, `mScale`, `MScale` are taken, so the rev3 scales carry the
  suffix `Long`; `η` is `etaScale` (not `eta`), as `ε` is `cutoffScale`;
* the parameter `κ ∈ (0, min(10^{-5}, ν))` of §2.2 is an explicit argument of the scales;
* `eq:occ` is read with open balls, for every centre `(x, v) ∈ ℝ⁶` and every radius
  `L^{-5} ≤ r ≤ 2`, the implicit constant written out as `C₂`.
The consistency claims printed with the definitions (`y ∈ [0, 2.52]` L602, `M = L^{2y}` L603,
`a_0/42 = α_β` L610) are stated here with `sorry` (to be proved).

Main declarations: `etaScale`, `alphaBeta`, `bBeta`, `deltaBeta`, `DispersionHyp`, `lScale`,
`yExp`, `MLong`, `aStar`, `aZero`, `eZero`, `pLong`, `tauLong`, `mLong`, `M1Long`, `AStarLong`,
`OccupationCondition`.
-/

@[expose] public section

namespace CoulombCutoff

/-! ### Section 1 (L175-178, L193-199, L278) -/

/-- rev3 §1.3 (L175): `η = (N ε)^{-1/2}`, `ε = N^{-β}` (B.1.12). -/
noncomputable def etaScale (β : ℝ) (N : ℕ) : ℝ := ((N : ℝ) * cutoffScale β N) ^ (-(1 / 2 : ℝ))

/-- rev3 §1.3 (L176-177): `α_β = max((4β - 1)/11, (29β - 15)/10)` (B.1.12). -/
noncomputable def alphaBeta (β : ℝ) : ℝ := max ((4 * β - 1) / 11) ((29 * β - 15) / 10)

/-- rev3 §1.3 (L178): `b_β = (1 - α_β)/2` (B.1.12). -/
noncomputable def bBeta (β : ℝ) : ℝ := (1 - alphaBeta β) / 2

/-- rev3 Theorem 3 (`theo:visits`, L278): `δ_β = (2 - 3β + (1 - β)/2 - α_β)/3` (B.1.12). -/
noncomputable def deltaBeta (β : ℝ) : ℝ := (2 - 3 * β + (1 - β) / 2 - alphaBeta β) / 3

/-- rev3 `eq:disp` (Theorem 1, L193-199; B.1.12, D17): for every family `φ` of Vlasov
characteristics of `f` (`φ t s z` is the paper's `φ_{t,s}(z)`, position at time `t` of the
characteristic through `z` at time `s`), `|X_{t,s}(x,v) - X_{t,s}(x,v')| ≥ c (t - s) |v - v'|`
for `0 ≤ s < t ≤ T` and `x, v, v' ∈ ℝ³`, with `X_{t,s} = pr_x φ_{t,s}`. -/
def DispersionHyp (ω : ℝ) (f : ℝ → Phase → ℝ) (T c : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ∀ x v v' : Pos,
      c * (t - s) * ‖v - v'‖ ≤ ‖(φ t s (x, v)).1 - (φ t s (x, v')).1‖

/-! ### Section 2.2 (L598-620) -/

/-- rev3 §2.2 (L598): `L = N^{1/42}` (B.1.12). -/
noncomputable def lScale (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 42 : ℝ)

/-- rev3 §2.2 (L602): `y = 42β - 21` (B.1.12). -/
def yExp (β : ℝ) : ℝ := 42 * β - 21

/-- rev3 §2.2 (L603): `M = (N ε²)^{-1}` (B.1.12). -/
noncomputable def MLong (β : ℝ) (N : ℕ) : ℝ := ((N : ℝ) * cutoffScale β N ^ 2)⁻¹

/-- rev3 §2.2 (L603): `a_* = (42 + 4y)/11` (B.1.12). -/
noncomputable def aStar (β : ℝ) : ℝ := (42 + 4 * yExp β) / 11

/-- rev3 §2.2 (L604): `a_0 = max(a_*, (29y - 21)/10)` (B.1.12). -/
noncomputable def aZero (β : ℝ) : ℝ := max (aStar β) ((29 * yExp β - 21) / 10)

/-- rev3 §2.2 (L605): `e_0 = max(21 - 3a_*/2, (21 + 3y)/2)` (B.1.12). -/
noncomputable def eZero (β : ℝ) : ℝ := max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)

/-- rev3 §2.2 (L606): `a = a_0 + 10κ` (B.1.12). -/
noncomputable def aExp (β κ : ℝ) : ℝ := aZero β + 10 * κ

/-- rev3 §2.2 (L606): `γ = a_0 + 9κ` (B.1.12). -/
noncomputable def gammaExp (β κ : ℝ) : ℝ := aZero β + 9 * κ

/-- rev3 §2.2 (L606): `e = e_0 + 12κ` (B.1.12). -/
noncomputable def eExp (β κ : ℝ) : ℝ := eZero β + 12 * κ

/-- rev3 §2.2 (L607): `p = L^a` (B.1.12). -/
noncomputable def pLong (β κ : ℝ) (N : ℕ) : ℝ := lScale N ^ aExp β κ

/-- rev3 §2.2 (L607): `τ = L^{-γ}` (B.1.12). -/
noncomputable def tauLong (β κ : ℝ) (N : ℕ) : ℝ := lScale N ^ (-gammaExp β κ)

/-- rev3 §2.2 (L607): `m = L^{-e}` (B.1.12). -/
noncomputable def mLong (β κ : ℝ) (N : ℕ) : ℝ := lScale N ^ (-eExp β κ)

/-- rev3 §2.2 (L619): `M_1 = L^{max(a_*, 2y)}` (B.1.12). -/
noncomputable def M1Long (β : ℝ) (N : ℕ) : ℝ := lScale N ^ max (aStar β) (2 * yExp β)

/-- rev3 §2.2 (L620): `A_* = L^{max(0, 9y/10 - 21/10) + 7κ}` (B.1.12). -/
noncomputable def AStarLong (β κ : ℝ) (N : ℕ) : ℝ :=
  lScale N ^ (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ)

/-- rev3 `eq:occ` (L652-654; B.1.12): for every centre `(x, v)` and every radius
`L^{-5} ≤ r ≤ 2`, `#{i : z_i ∈ B_{C₁η}(x) × B_r(v)} ≤ C₂ (log N + N η³ r³)` (open balls;
`C₁, C₂` are the occupation constants). -/
def OccupationCondition (β C₁ C₂ : ℝ) {N : ℕ} (Z : Config N) : Prop :=
  ∀ x v : Pos, ∀ r : ℝ, lScale N ^ (-5 : ℝ) ≤ r → r ≤ 2 →
    (((Finset.univ : Finset (Fin N)).filter
        (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r)).card : ℝ) ≤
      C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3)

/-! ### Consistency claims printed with the definitions -/

/-- rev3 §2.2 (L602): `y = 42β - 21 ∈ [0, 2.52]` for `1/2 ≤ β ≤ 14/25` (B.1.12). -/
theorem yExp_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    yExp β ∈ Set.Icc (0 : ℝ) (252 / 100) := by
  obtain ⟨h1, h2⟩ := hβ
  unfold yExp
  constructor <;> linarith

/-- rev3 §2.2 (L603): `M = (N ε²)^{-1} = L^{2y}` for `N ≥ 1` (B.1.12). -/
theorem MLong_eq_lScale_rpow (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    MLong β N = lScale N ^ (2 * yExp β) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold MLong lScale yExp cutoffScale
  have h1 : ((N : ℝ) ^ (-β)) ^ 2 = (N : ℝ) ^ (-2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have h2 : (N : ℝ) * (N : ℝ) ^ (-2 * β) = (N : ℝ) ^ (1 - 2 * β) := by
    have := Real.rpow_add hN0 1 (-2 * β)
    rw [Real.rpow_one] at this
    rw [← this]; congr 1; ring
  rw [h1, h2, ← Real.rpow_neg hN0.le, ← Real.rpow_mul hN0.le]
  congr 1
  ring

/-- rev3 §2.2 (L610, Q13): `a_0/42 = α_β` (B.1.12). -/
theorem aZero_div_eq_alphaBeta (β : ℝ) : aZero β / 42 = alphaBeta β := by
  unfold aZero aStar alphaBeta yExp
  rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 42)]
  congr 1 <;> ring

end CoulombCutoff
