module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S5Paths.SecondEstimateAux
public import CoulombCutoff.Long.S5Paths.MultiplicityAux

/-!
# rev3 §5.5: encounters with the same third particle (node B.5.10)

Realises L1806-1918.  For each remaining `j` consider the part of `J` up to the first time `|\dot e_j|`
reaches `ξ`, inclusive (the *individual stop* of `j`); fix a radius `l`, a dyadic speed `W = L^{-w} ≥ V`,
subintervals of length `K = L^{-γ_1}`.
(1) *First estimate* (from the start of `J`): conditionally on `z_i, z_k`, if `j` meets `k` within `l`
at speed in `[W, 2W]` before its individual stop then `d(z_j, z_i) ≲ U`, `d(z_j, z_k) ≲ W` and
`|x_s(z_j) - x_s(z_k) - e(s)| ≲ l + Hξ` at some time of the smaller interval; for a fixed
representative `e` of a net of `exp(O(F log N))` paths, `F = 1 + Kη/(Hξ)`, the probability is
`≲ K W (l + Hξ)² min(U³,1)`, using `l + Hξ ≲ KW` (`l_add_Hxi_le_KW`, B.5.12).
(2) *Multiplicity* (`eq:multiplicity`): after omitting `O(ℳ)` possible partners the number of `j`
meeting a given `k` on a smaller interval (before the individual stop of `j`) is at most
`D_* = L^{0.005}(F + N K W (l + Hξ)² min(U³,1))`; one omitted set serves all centres `k` and all
smaller intervals ("for all centres and intervals at once", L1860).
(3) *Second estimate*: for a prescribed set `I` of `n = ⌈L^{5.003 - z_*}⌉` labels at the product law at
the start of the smaller interval, the truncated (at `D_*`) number of pairs `(j, k)`, `j ∈ I`,
`k ∉ I`, with `d(z_j,z_k) ≲ W` and reference positions within `C(l + Kη)` is at most
`C(n N K W min(W³,1)(l + Kη)² + 𝒫 D_*)` outside probability `e^{-c𝒫}`, for all `I`.
(4) *Conclusion*: for each test `(l, W)`, after omitting `O(ℳ)` possible partners, fewer than `n`
remaining possible partners have more than `L^{-0.005} N l W ξ` encounters before their individual
stops; excluding these for each of the `O(log² N)` tests leaves an impulse above `V` of `o(ξ)` for
all but `O(ℳ log² N)` possible partners (used in B.5.8).
The exponent identities (`eq:pathK`, `γ_1 ≥ h`, `γ_1 + w ≤ 7.81`, the final `L^{-0.025}`) are
in B.5.12 (`Exponents`).

Lean form: (1), (3) deterministic-at-the-start / product law (`PathDet`, with `C` before `f`;
`e^{-c𝒫}` is written `exp(-𝒫/C)`, equivalent to `∃ c, C` by enlarging `C`); (2), (4) `PathProb` with
the actual encounters of the flow before the individual stop of `j` (`PathData.MeetsBeforeStop`,
threshold `ξ` of the scale), counted by `meetCount` (the `j` meeting a fixed `k`) and
`indivEncounterCount` (the `k` met by a fixed `j`), on the part of `J` before the global stop
`ts` (elapsed times `[0, min(L_J, ts - a)]`).  Scales `W = L^{-w}`, `ε ≤ l ≤ b`, `W ≥ V`; small
intervals are `[qK, min((q+1)K, L_J, ts - a)]` in elapsed time (the last one shortened).  The label
budgets `O(ℳ)` are `C_c ℳ` (see `PathProb`).
Differs from the paper: the net of representatives is not part of the statement (the probability
in (1) is for each path `e` with `|e(0)| ≤ C_c Hη`, Lipschitz `C_c η`); the hypothesis
`l + Hξ ≲ KW` of (1) is not assumed (it is `l_add_Hxi_le_KW`); in (4), in the extended range
`67/120 < β` the encounters with the labels `k` with `d(z_i, z_k) < L^{-6.35}` are not counted
(`countedThird`): the paper discards them (L1976-1980) and bounds their impulse separately
(`near_cost_ext`, `NearLabelsStatement`); the paper discards them only for `h < 3`, `l < Hξ`, so the
extended-range conclusion here is the weaker one for the other cases.

Main declarations: `meetCount`, `countedThird`, `indivEncounterCount`, `FirstEstimateStatement`,
`MultiplicityStatement`, `SecondEstimateStatement`, `ThirdParticleConclusionStatement`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Number of `j ∈ PP`, `j ≠ k`, meeting `k` (within `l`, relative speed in `[W, 2W]`) at some
elapsed time of `[lo, hi]` from the start `a`, before the individual stop of `j` (threshold `ξ`)
(the multiplicity of `eq:multiplicity`, rev3 L1833-1836, L1854-1868). -/
noncomputable def meetCount {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a ξ : ℝ) (k : Fin N)
    (PP : Finset (Fin N)) (lo hi l W : ℝ) : ℕ :=
  ((PP.erase k).filter (fun j => pd.MeetsBeforeStop Z₀ a ξ j k lo hi l W)).card

/-- The third particles counted for `i` at the start `a` (rev3 L1809-1812, L1976-1980): all labels
in the standard range `β ≤ 67/120`; in the extended range the labels `k` with
`d(z_i, z_k) ≥ L^{-6.35}`, `z = Z(a)` the actual marks. -/
noncomputable def PathData.countedThird {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a : ℝ)
    (i : Fin N) : Finset (Fin N) :=
  if pd.β ≤ 67 / 120 then Finset.univ
  else Finset.univ.filter (fun k =>
    lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k))

/-- Number of `k ∈ KK`, `k ≠ j`, met by `j` (within `l`, relative speed in `[W, 2W]`) at some
elapsed time of `[0, hi]` from the start `a`, before the individual stop of `j` (threshold `ξ`)
(the encounters of `j` in the conclusion, rev3 L1886-1912; distinct `k`, D14). -/
noncomputable def indivEncounterCount {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a ξ : ℝ)
    (j : Fin N) (KK : Finset (Fin N)) (hi l W : ℝ) : ℕ :=
  ((KK.erase j).filter (fun k => pd.MeetsBeforeStop Z₀ a ξ j k 0 hi l W)).card

/-- **First estimate** (rev3 L1833-1853; B.5.10).  The printed hypothesis `l + Hξ ≲ KW` holds on
every scale (`l_add_Hxi_le_KW`) and is not assumed. -/
def FirstEstimateStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
    ∀ zi zk : Phase, ∀ ee : ℝ → Pos, ‖ee 0‖ ≤ Cc * H * etaScale e.β N →
      (∀ s s', ‖ee s - ee s'‖ ≤ Cc * etaScale e.β N * |s - s'|) →
    ∀ s₀ Lk : ℝ, 0 ≤ s₀ → 0 ≤ Lk → Lk ≤ r.Ksc N H U w → s₀ + Lk ≤ LJ →
      vlasovMeasure e.g a {zj | phaseDist zj zi ≤ Cc * U ∧ phaseDist zj zk ≤ Cc * lScale N ^ (-w) ∧
        ∃ s ∈ Set.Icc s₀ (s₀ + Lk),
          ‖refPos e.φ a s zj - refPos e.φ a s zk - ee s‖ ≤ Cc * (l + H * r.xi e.β N H U)} ≤
        ENNReal.ofReal (C * r.Ksc N H U w * lScale N ^ (-w) *
          (l + H * r.xi e.β N H U) ^ 2 * min (U ^ 3) 1)

/-- rev3 L1833-1853 (B.5.10). Route: mesh argument of `eq:pathtube` with relative speed `O(W)`,
`l_add_Hxi_le_KW`. -/
theorem first_estimate : FirstEstimateStatement := by
  sorry

/-- **Multiplicity** (`eq:multiplicity`, rev3 L1854-1868; B.5.10): for every test `(l, W)` there is
one set of `≤ C_c ℳ` omitted possible partners such that, for every centre `k` and every smaller
interval `[qK, min((q+1)K, L_J, ts - a)]`, the number of remaining possible partners `j` meeting `k`
there before the individual stop of `j` is `≤ D_*`.  The bad event is that some test admits no
such set. -/
def MultiplicityStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    let r := rangeOf pd.β
    ∃ U H a LJ : ℝ, IsPathScale r N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale pd.β N ≤ l ∧ l ≤ r.bsc N ∧
      ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * r.Mcal N H U ∧
        ∀ q : ℕ, (q : ℝ) * r.Ksc N H U w ≤ LJ → ∀ k : Fin N,
          (meetCount pd Z₀ a (r.xi pd.β N H U) k (pd.partners Z₀ Cc U H a LJ i \ 𝒪)
            (q * r.Ksc N H U w) (min ((q + 1) * r.Ksc N H U w) (min LJ (ts - a)))
            l (lScale N ^ (-w)) : ℝ) ≤
          r.Dstar pd.β N H U w l

/-- **The multiplicity bound from its two parts** (rev3 L1833-1868; B.5.10): `MultDetStatement`
turns every encounter counted by `meetCount` into a pass of the reference test `multTest` for a
path `e` depending only on the centre `k` and the interval `q`; `MultNetStatement` (with the
constant `C_c'` of `MultDetStatement`) bounds these passes by `D_*` after omitting one set `𝒪`.
Small `N < N₀` are absorbed in the constant. -/
theorem multiplicity_of_parts (hd : MultDetStatement) (hn : MultNetStatement) :
    MultiplicityStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨Cc', hCc', N₀, hdet⟩ := hd ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨C, hC⟩ := hn ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Cc' D hB hCs hΔ hCc hCc' hD
  refine ⟨max C 0 + (N₀ : ℝ) ^ D, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (0 : ℝ) < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN0 _
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  by_cases hsmall : N < N₀
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₀ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    have h2 : (0 : ℝ) < (N : ℝ) ^ D := Real.rpow_pos_of_pos hN0 _
    have h3 : (N : ℝ) ^ (-D) * (N : ℝ) ^ D = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have h4 : 0 ≤ max C 0 * (N : ℝ) ^ (-D) := mul_nonneg (le_max_right _ _) hNr.le
    nlinarith
  push Not at hsmall
  refine le_trans (measure_mono ?_) ((hC f φ N Kε hS Φ hΦ).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hsc, hats, i, w, l, hVW, hεl, hlb, hno⟩
    refine ⟨ts, hts, hbs, U, H, a, LJ, hsc, hats, i, w, l, hVW, hεl, hlb, ?_⟩
    rintro ⟨𝒪, h𝒪, hgood⟩
    refine hno ⟨𝒪, h𝒪, fun q hq k => ?_⟩
    obtain ⟨e, he0, hel, hmeet⟩ := hdet f φ N Kε hS hsmall Φ hΦ Z₀ ts hts hbs U H a LJ hsc hats
      i w l hVW hεl hlb q hq k
    refine le_trans ?_ (hgood q hq k e he0 hel)
    unfold meetCount
    refine Nat.cast_le.2 (Finset.card_le_card (fun j hj => ?_))
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj1
    have hjP := Finset.mem_of_mem_erase hj1
    exact Finset.mem_filter.2 ⟨hj1, hmeet j (Finset.mem_sdiff.1 hjP).1 hjk hj2⟩
  · have h0 : 0 ≤ (N₀ : ℝ) ^ D * (N : ℝ) ^ (-D) := by positivity
    have h1 : C * (N : ℝ) ^ (-D) ≤ max C 0 * (N : ℝ) ^ (-D) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hNr.le
    nlinarith

/-- rev3 L1854-1868 (B.5.10). Route: `first_estimate`, deletion argument of Lemma `delete` (B.2.7)
for all centres and intervals at once (`multiplicity_of_parts`: `mult_det`, `mult_net`). -/
theorem multiplicity_bound : MultiplicityStatement :=
  multiplicity_of_parts mult_det mult_net

/-- **Second estimate** (rev3 L1870-1882; B.5.10), at the product law `μ_{a+qK}^{⊗N}`.  The constant
is positive (`0 < C`): with `C = 0` the bound `exp(-(𝒫/0)) = 1` is void (orchestrator restatement,
DEVLOG 2026-12-18). -/
def SecondEstimateStatement : Prop :=
  PathDet fun N _ _ Cc C e U H a LJ =>
    let r := rangeOf e.β
    0 < C ∧ ∀ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) → cutoffScale e.β N ≤ l → l ≤ r.bsc N →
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

/-- rev3 L1870-1882 (B.5.10). Route: truncated conditionally independent counts, Bernstein
(`secAux_second_estimate`: conditioning on the marks of `I`, `bernstein_sum_le`, union over the
`N^n` sets `I`, `n log N ≤ 𝒫/4`), the row bound from the path tube estimate up to `T + 1`
(`pathtube_bound_ext`). -/
theorem second_estimate : SecondEstimateStatement :=
  secAux_second_estimate pathtube_bound_ext

/-- **Conclusion** (rev3 L1884-1918; B.5.10): for every test `(l, W)`, after omitting `≤ C_c ℳ`
possible partners, fewer than `n` remaining possible partners `j` have more than
`L^{-0.005} N l W ξ` encounters (with the counted third particles `countedThird`) before their
individual stops.  The bad event is that some test admits no such omitted set. -/
def ThirdParticleConclusionStatement : Prop :=
  PathProb fun N pd _ _ Δ Cc ts Z₀ =>
    let r := rangeOf pd.β
    ∃ U H a LJ : ℝ, IsPathScale r N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
    ∃ w l : ℝ, r.Vcut N H U ≤ lScale N ^ (-w) ∧ cutoffScale pd.β N ≤ l ∧ l ≤ r.bsc N ∧
      ¬ ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * r.Mcal N H U ∧
        (((pd.partners Z₀ Cc U H a LJ i \ 𝒪).filter (fun j =>
          lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * r.xi pd.β N H U <
            (indivEncounterCount pd Z₀ a (r.xi pd.β N H U) j (pd.countedThird Z₀ a i)
              (min LJ (ts - a)) l (lScale N ^ (-w)) : ℝ))).card : ℝ) <
          r.nSet N H U

-- `same_third_particle_bound : ThirdParticleConclusionStatement` (B.5.10) is stated and proved in
-- `ProofPaths.lean`, where the extended-range multiplicity `MultiplicityExtStatement` is defined
-- (orchestrator move, DEVLOG 2026-12-18).

end CoulombCutoff
