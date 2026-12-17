module

public import CoulombCutoff.Long.S5Paths.ThirdParticle

/-!
# rev3 §5.3: the accuracy required of the partners (`eq:partner`, node B.5.8)

Realises `eq:partner` (rev3 L1698-1750): with `θ, ξ, ℳ` as in `PathRange` and the possible
partners of `eq:possible`, `sup_s |e_j(s)| ≲ H ξ` except for `O(ℳ log² N)` possible partners of `i`,
the supremum taken up to the stops.  (The deduction of `eq:pathcount` from it is B.5.7; its proof
is §§5.4-5.5 = B.5.9, B.5.10, combined with Gronwall: `e_j(0) = \dot e_j(0) = 0`, `E` Lipschitz.)

Lean form: `PathProb`; for every scale `(U, H, a, L_J)` (`IsPathScale`: global or local) with
`a ≤ ts`, every `i`, the number of possible partners `j` with some `s ∈ [0, min(L_J, ts - a)]` and
`|e_j(s)| > C_c H ξ` is `≤ C_c ℳ log² N` (`errPos` is `e_j`; "supremum `> C_c Hξ`" as "some `s`
with `|e_j(s)| > C_c Hξ`").
Differs from the paper: the individual stop of `j` (first time `|\dot e_j| = ξ`) is not included in
the supremum (the conclusion for the global stops is the one used later); the extended range
`67/120 < β ≤ 14/25` (§5.7) is the same statement with `rangeOf β = extRange` (D17); `C_c` plays the
role of the printed "sufficiently large fixed constants" and of the implicit constants.

Main declarations: `PartnerStatement`, `partner_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open Classical

/-- **`eq:partner`** (rev3 L1698-1750; B.5.8); see the module docstring. -/
def PartnerStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
      Cc * (rangeOf pd.β).Mcal N H U * Real.log N ^ 2 <
        (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
          ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
            Cc * H * (rangeOf pd.β).xi pd.β N H U < ‖pd.errPos Z₀ a s j‖)).card : ℝ)

/-- rev3 `eq:partner` (L1698-1750; B.5.8). Route: `slow_partners_excluded`, `impulse_below_V`,
`same_third_particle_bound`, far field, Gronwall. -/
theorem partner_bound : PartnerStatement := by
  sorry

end CoulombCutoff
