module

public import CoulombCutoff.Long.S5Paths.SlowPartners

/-!
# rev3 §5.5: encounters with the same third particle (node B.5.10)

Realises L1806-1918.  For each remaining `j` consider the part of `J` up to the first time `|\dot e_j|`
reaches `ξ`; fix a radius `l`, a dyadic speed `W = L^{-w} ≥ V`, subintervals of length `K = L^{-γ_1}`.
(1) *First estimate* (from the start of `J`): conditionally on `z_i, z_k`, if `j` meets `k` within `l`
at speed in `[W, 2W]` then `d(z_j, z_i) ≲ U`, `d(z_j, z_k) ≲ W` and
`|x_s(z_j) - x_s(z_k) - e(s)| ≲ l + Hξ` at some time of the smaller interval; for a fixed representative
`e` of a net of `exp(O(F log N))` paths, `F = 1 + Kη/(Hξ)`, the probability is `≲ K W (l + Hξ)² min(U³,1)`.
(2) *Multiplicity* (`eq:multiplicity`): after omitting `O(ℳ)` possible partners the number of `j`
meeting a given `k` on a smaller interval is at most `D_* = L^{0.005}(F + N K W (l + Hξ)² min(U³,1))`.
(3) *Second estimate*: for a prescribed set `I` of `n = ⌈L^{5.003 - z_*}⌉` labels at the product law at the
start of the smaller interval, the truncated (at `D_*`) number of pairs `(j, k)`, `j ∈ I`,
`k ∉ I`, with `d(z_j,z_k) ≲ W` and reference positions within `C(l + Kη)` is at most
`C(n N K W min(W³,1)(l + Kη)² + 𝒫 D_*)` outside probability `e^{-c𝒫}`, for all `I`.
(4) *Conclusion*: fewer than `n` remaining possible partners have more than
`L^{-0.005} N l W ξ` encounters; hence the impulse above `V` is `o(ξ)` for all but
`O(ℳ log² N)` possible partners (proved in B.5.8 from these claims).
The exponent identities (`eq:pathK`, `γ_1 ≥ h`, `γ_1 + w ≤ 7.81`, the final `L^{-0.025}`) are
in B.5.12.

Lean form: (1), (3) deterministic-at-the-start / product law (`PathDet`, with `C` before `f`; `e^{-c𝒫}`
is written `exp(-𝒫/C)`, equivalent to `∃ c, C` by enlarging `C`); (2), (4) `PathProb` with the actual
encounters (`meetCount`) of the flow.  Scales `W = L^{-w}`, `ε ≤ l ≤ b`, `W ≥ V`; small intervals
start at `a + qK`.
Differs from the paper: the net of representatives is not part of the statement (the probability
in (1) is for each path `e` with `|e(0)| ≤ C_c Hη`, Lipschitz `C_c η`); "up to the individual
stop of `j`" is not stated (the encounters in (2), (4) are counted up to the stop `ts` of the
global flow, which is larger), a stronger claim at this step; the multiplicity (2) is stated for
all `k` and all small intervals simultaneously.

Main declarations: `meetCount`, `FirstEstimateStatement`, `MultiplicityStatement`,
`SecondEstimateStatement`, `ThirdParticleConclusionStatement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Number of `j ∈ PP`, `j ≠ k`, within `l` of `k` at relative speed in `[W, 2W]` at some time of
`[lo, hi]` (the encounters of `eq:multiplicity`, rev3 L1860-1870). -/
noncomputable def meetCount {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N) (k : Fin N)
    (PP : Finset (Fin N)) (lo hi l W : ℝ) : ℕ :=
  ((PP.erase k).filter (fun j => ∃ s ∈ Set.Icc lo hi,
    ‖(Φ s Z₀ j).1 - (Φ s Z₀ k).1‖ ≤ l ∧ ‖(Φ s Z₀ j).2 - (Φ s Z₀ k).2‖ ∈ Set.Icc W (2 * W))).card

/-- **First estimate** (rev3 L1838-1855; B.5.10). -/
def FirstEstimateStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
    l + H * r.xi e.β N H U ≤ Cc * (r.Ksc N H U w * lScale N ^ (-w)) →
    ∀ zi zk : Phase, ∀ ee : ℝ → Pos, ‖ee 0‖ ≤ Cc * H * etaScale e.β N →
      (∀ s s', ‖ee s - ee s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
    ∀ s₀ Lk : ℝ, 0 ≤ s₀ → 0 ≤ Lk → Lk ≤ r.Ksc N H U w → s₀ + Lk ≤ LJ →
      vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧ phaseDist zj zk ≤ Cc * lScale N ^ (-w) ∧
        ∃ s ∈ Set.Icc s₀ (s₀ + Lk),
          ‖refPos e.φ a s zj - refPos e.φ a s zk - ee s‖ ≤ Cc * (l + H * r.xi e.β N H U)} ≤
        ENNReal.ofReal (C * r.Ksc N H U w * lScale N ^ (-w) *
          (l + H * r.xi e.β N H U) ^ 2 * min (U ^ 3) 1)

/-- rev3 L1838-1855 (B.5.10). Route: mesh argument of `eq:pathtube` with relative speed `O(W)`. -/
theorem first_estimate : FirstEstimateStatement := by
  sorry

/-- **Multiplicity** (`eq:multiplicity`, rev3 L1856-1873; B.5.10): after omitting `≤ C_c ℳ` possible
partners, for every `k` and every small interval the number of remaining `j` meeting `k` is `≤ D_*`. -/
def MultiplicityStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ w l : ℝ, (rangeOf pd.β).Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale pd.β N ≤ l ∧
      l ≤ (rangeOf pd.β).bsc N ∧ ∃ q : ℕ,
      (q : ℝ) * (rangeOf pd.β).Ksc N H U w ≤ LJ ∧
      ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf pd.β).Mcal N H U ∧ ∀ k : Fin N,
        (meetCount pd.Φ Z₀ k (pd.partners Z₀ Cc U H a LJ i \ 𝒪)
          (a + q * (rangeOf pd.β).Ksc N H U w)
          (min (a + (q + 1) * (rangeOf pd.β).Ksc N H U w) ts) l (lScale N ^ (-w)) : ℝ) ≤
        (rangeOf pd.β).Dstar pd.β N H U w l

/-- rev3 L1856-1873 (B.5.10). Route: deletion argument of Lemma `delete` (B.2.7) for all centres
and intervals at once. -/
theorem multiplicity_bound : MultiplicityStatement := by
  sorry

/-- **Second estimate** (rev3 L1874-1892; B.5.10), at the product law `μ_{a+qK}^{⊗N}`. -/
def SecondEstimateStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
    ∀ q : ℕ, (q : ℝ) * r.Ksc N H U w ≤ LJ →
      Measure.pi (fun _ : Fin N => vlasovMeasure e.g (a + q * r.Ksc N H U w))
        {Z | ∃ I : Finset (Fin N), I.card = r.nSet N H U ∧
          C * (r.nSet N H U * N * r.Ksc N H U w * lScale N ^ (-w) * min ((lScale N ^ (-w)) ^ 3) 1 *
                (l + r.Ksc N H U w * etaScale e.β N) ^ 2 +
              r.Pcal N * r.Dstar e.β N H U w l) <
            ∑ k ∈ Iᶜ, min (r.Dstar e.β N H U w l)
              ((I.filter (fun j => phaseDist (Z j) (Z k) ≤ Cc * lScale N ^ (-w) ∧
                ∃ s ∈ Set.Icc (0 : ℝ) (r.Ksc N H U w),
                  ‖refPos e.φ (a + q * r.Ksc N H U w) s (Z j) -
                    refPos e.φ (a + q * r.Ksc N H U w) s (Z k)‖ ≤
                  Cc * (l + r.Ksc N H U w * etaScale e.β N))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(r.Pcal N / C)))

/-- rev3 L1874-1892 (B.5.10). Route: truncated conditionally independent counts, Bernstein. -/
theorem second_estimate : SecondEstimateStatement := by
  sorry

/-- **Conclusion** (rev3 L1893-1918; B.5.10): outside `O(ℳ log² N)` labels fewer than `n` remaining
possible partners have more than `L^{-0.005} N l W ξ` encounters, so the impulse above `V` is `o(ξ)`. -/
def ThirdParticleConclusionStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ w l : ℝ, (rangeOf pd.β).Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale pd.β N ≤ l ∧
      l ≤ (rangeOf pd.β).bsc N ∧
      ¬ ∃ 𝒪 : Finset (Fin N),
        (𝒪.card : ℝ) ≤ Cc * (rangeOf pd.β).Mcal N H U * Real.log N ^ 2 ∧
        (((pd.partners Z₀ Cc U H a LJ i \ 𝒪).filter (fun j =>
          lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf pd.β).xi pd.β N H U <
            (encounterCountLong pd.Φ Z₀ j a (min (a + LJ) ts) l (lScale N ^ (-w)) : ℝ))).card : ℝ) <
          (rangeOf pd.β).nSet N H U

/-- rev3 L1893-1918 (B.5.10). Route: `first_estimate`, `multiplicity_bound`, `second_estimate`,
choice of `I` among the remaining partners. -/
theorem same_third_particle_bound : ThirdParticleConclusionStatement := by
  sorry

end CoulombCutoff
