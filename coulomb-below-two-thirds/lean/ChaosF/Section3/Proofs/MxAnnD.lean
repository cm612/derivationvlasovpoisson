module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxLineA
public import ChaosF.Section3.Proofs.MxCntL

/-! # Part F, Section 3: `mixed_impulse`, the annular term: the family of line tests and the two halves of
`mxd_AnnLevelStmt` (prefix `mxn_`)

* `mxd_AnnAStmt`: the balance for the line test at one dyadic speed;
* `mxd_AnnBStmt`: the internal forces against it.
Speeds are at most `N ^ 4` here; larger levels are empty for particles. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

/-- The line test of one source at the dyadic speed `U`, with `B' = 2 width(U)`. -/
noncomputable def mxn_ka (x : mx_Par N) (U : ℝ) : Phase → ℝ :=
  fun z => mx_ga U x.hh (2 * mx_width N x.κ U) x.s2 z.1 z.2

/-- **The family of line tests** along the reference paths; no source is removed before `t`. -/
noncomputable def mxn_gA (x : mx_Par N) (U : ℝ) : ℝ → Phase → ℝ :=
  mx_fam x.J (mxn_ka x U) (fun _ => x.t) x.Xb x.V

/-- The integrand of `mxd_AnnLevelStmt`. -/
noncomputable def mxn_ql (x : mx_Par N) (U : ℝ) (u : ℝ) (i j : Fin N) : ℝ :=
  x.s2 / (2 * mx_width N x.κ U) *
    (if ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧ U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U then 1 else 0)

/-- The annular term at one speed, the balance. -/
def mxd_AnnAStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x _M C _c p => ∀ l : ℕ, let U := 2 ^ l * sc eWr N
    U ≤ (N : ℝ) ^ 4 → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) → 2000 * mx_width N x.κ U < x.hh →
      IntervalIntegrable (x.pairDiff (mxn_gA x U)) volume 0 x.t ∧
      (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) ≤
        C * logScale N ^ p * x.Zz - C * (∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u)

/-- The annular term at one speed, the internal forces. -/
def mxd_AnnBStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x _M C _c p => ∀ l : ℕ, let U := 2 ^ l * sc eWr N
    U ≤ (N : ℝ) ^ 4 → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) → 2000 * mx_width N x.κ U < x.hh →
      -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u) ≤ C * logScale N ^ p * x.Zz

end ChaosF.Proofs
