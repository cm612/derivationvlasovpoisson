module

public import CoulombCutoff.Long.S5Paths.LowMid
public import CoulombCutoff.Long.S2Law.Forest

/-!
# rev3 §5.4: very slow partners at the global scales, ingredients (node B.5.9)

Decomposition of `slow_partners_global` (rev3 L1748-1750, L1752-1771): at a global scale
`(U, H, a, L_J) = (U, 1, 0, T)` the marks `Φ_0(Z₀) = Z₀` are i.i.d. `f_in dz`, the possible partners
of `i` are the `j` with `slowPoss (Z i) (Z j)` and a very slow encounter of `j` is
`slowRel (Z j) (Z k)` for some `k ≠ j`.  Three leaves:
* `slow_iid_count` (probabilistic, no flow): conditioning on `z_i` and Lemma `forest` (B.2.5);
  the partner `k = i` of `j` is handled by a binomial bound (`z_i` is fixed);
* `slow_global_data` (deterministic): `eq:pathtube` (`pathtube_bound`) at `t_0 = 0` gives the
  masses `A = C U min(U³,1) η²` of `slowPoss` and `π = C S⁴ η²` of `slowRel` for `μ = f_in dz`
  (`f_in ≤ (1 + C_g) g_0`), and the numerology of B.5.12 (`slow_Npi_std/ext`, `slow_pair_std/ext`)
  gives the hypotheses of Lemma `forest`;
* `slow_global_measurable`: the two relations are measurable (closed sets: continuity of the flow;
  proved).

Main declarations: `slowPoss`, `slowRel`, `slow_iid_count`, `slow_global_data`,
`slow_global_measurable`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The possible-partner relation at the start `a = 0` and scale `(U, H, L_J)` (rev3 L1708-1712,
`eq:possible`, with `Φ_0 Z = Z`): `U/C_c ≤ d(z, z') ≤ C_c U` and `min_J |x_s(z) - x_s(z')| ≤ C_c H η`. -/
def slowPoss (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc U H LJ : ℝ) (z z' : Phase) : Prop :=
  U / Cc ≤ phaseDist z z' ∧ phaseDist z z' ≤ Cc * U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * H * etaScale β N

/-- The very-slow-encounter relation at the start `a = 0` (rev3 L1752-1771): `d(z, z') ≤ C_c S`
and `min_J |x_s(z) - x_s(z')| ≤ C_c H η`.  Symmetric. -/
def slowRel (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H LJ : ℝ) (z z' : Phase) : Prop :=
  phaseDist z z' ≤ Cc * S ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ 0 s z - refPos φ 0 s z'‖ ≤ Cc * H * etaScale β N

/-- `slowRel` is symmetric. -/
theorem slowRel_symm (φ : ℝ → ℝ → Phase → Phase) (β : ℝ) (N : ℕ) (Cc S H LJ : ℝ)
    (z z' : Phase) : slowRel φ β N Cc S H LJ z z' ↔ slowRel φ β N Cc S H LJ z' z := by
  have h1 : ∀ x y : Phase, phaseDist x y = phaseDist y x := fun x y => by
    unfold phaseDist; rw [norm_sub_rev x.1, norm_sub_rev x.2]
  have h2 : ∀ (s : ℝ) (x y : Phase), ‖refPos φ 0 s x - refPos φ 0 s y‖ =
      ‖refPos φ 0 s y - refPos φ 0 s x‖ := fun s x y => norm_sub_rev _ _
  unfold slowRel
  rw [h1 z z']
  simp only [h2 _ z z']

/-- **Leaf A (risk M): conditioning on `z_i` and Lemma `forest`** (rev3 L1752-1771; B.2.5).
For i.i.d. marks `Z_1, …, Z_N ∼ μ` and a fixed label `i`: the number of `j ≠ i` with
`Poss (Z i) (Z j)` (the possible partners of `i`) that have a very slow encounter, i.e.
`Rel (Z j) (Z k)` for some `k ≠ j` (`k = i` allowed), exceeds `u ≥ 2` with probability
`≤ exp(-c u log N)`, provided `μ {Poss z ·} ≤ b`, `μ {Rel z ·} ≤ π`, `N π ≤ N^{-c₁}`,
`N² b π ≤ N^{-c₂} u`.

Informal proof: condition on `Z i = z` (Fubini for `Measure.pi`, reindex the other `N - 1` marks by
`Fin (N - 1)`).  The count is at most `c₁' + c₂'` where `c₂'` counts the `j` with
`Z j ∈ S = {Poss z ·}` and a partner `k ∉ {i, j}`: `forest_lemma_general` with the set `S`
(`μ S ≤ b`), the relation `Rel` (`μ {Rel z' ·} ≤ π`), `N - 1` marks and the threshold `u/2` (the
hypotheses `N π ≤ N^{-c₁}`, `N² b π ≤ N^{-c₂} u` degrade by constants absorbed in `c₁, c₂`) gives
`e^{-c' (u/2) log N}`; and `c₁'` counts the `j` with `Z j ∈ S ∩ {Rel · z}` (a set of mass `≤ π`):
`P(c₁' ≥ m) ≤ C(N, m) π^m ≤ (N π)^m ≤ N^{-c₁ m}`, `m = ⌈u/2⌉`.  Add the two bounds
(`N` large). -/
theorem slow_iid_count {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (Poss Rel : Phase → Phase → Prop), MeasurableSet {q : Phase × Phase | Poss q.1 q.2} →
      MeasurableSet {q : Phase × Phase | Rel q.1 q.2} → (∀ z z', Rel z z' ↔ Rel z' z) →
      ∀ b π u : ℝ, 0 ≤ b → 0 ≤ π → 2 ≤ u → (∀ z, μ {z' | Poss z z'} ≤ ENNReal.ofReal b) →
      (∀ z, μ {z' | Rel z z'} ≤ ENNReal.ofReal π) →
      (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) → (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * u →
      ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
          {Z | u < ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ Poss (Z i) (Z j) ∧
              ∃ k, k ≠ j ∧ Rel (Z j) (Z k))).card : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(c * u * Real.log N))) := by
  sorry

/-- **Leaf B (risk M): the masses `A, π` and the numerology** (rev3 L1752-1774; B.5.9, B.5.12).
For the datum there are exponents `c₁, c₂ > 0` and `N₁` such that for every global scale
`(U, 1, 0, T)` the `f_in dz`-masses of the relations `slowPoss` and `slowRel` (with `S = Sslow`)
are `≤ b`, `≤ π` with `N π ≤ N^{-c₁}` and `N² b π ≤ N^{-c₂} C_c ℳ`.

Informal proof: `f_in ≤ (1 + C_g) g_0` (`referenceDensity_bounds`, `g_0 ≥ f_in/(1 + C_g/N)`), so by
`pathtube_bound` at `t_0 = 0`, `H = 1`, `L_J = T`, `e = 0`, with `C_p = max(C_c, T, 1)`:
`W = U`, `l = C_c η` gives `b = C U min(U³,1) η²` (`η ≤ U` as `U ≥ L^{-eSlow}`, `Q > eSlow`) and
`W = S`, `l = C_c η` gives `π = C S⁴ η²` (`S = η L^{θ+δ} ≤ U < 1`).  With `N = L^{42}`,
`η = L^{-Q}`: `N π ≲ L^{-7}` (`slow_Npi_std/ext` at `h = 0`) and
`N² b π/ℳ ≲ L^{-ε}` (`slow_pair_std/ext`, `Pcount_exponent`), and `N^{-7/42}`, `N^{-ε/42}` give
`c₁, c₂` for `N ≥ N₁` (constants absorbed). -/
theorem slow_global_data {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₁ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → ∀ U : ℝ,
      (∃ k : ℕ, U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) → U ≤ (rangeOf β).Rsc N →
        ∃ b π : ℝ, 0 ≤ b ∧ 0 ≤ π ∧
          (∀ z, initialMeasure fin {z' | slowPoss φ β N Cc U 1 T z z'} ≤ ENNReal.ofReal b) ∧
          (∀ z, initialMeasure fin
            {z' | slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T z z'} ≤ ENNReal.ofReal π) ∧
          (N : ℝ) * π ≤ (N : ℝ) ^ (-c₁) ∧
          (N : ℝ) ^ 2 * b * π ≤ (N : ℝ) ^ (-c₂) * (Cc * (rangeOf β).Mcal N 1 U) := by
  sorry

/-- The set of `(z, z')` with `min_{s ∈ [0, LJ]} |x_s(z) - x_s(z')| ≤ c` is closed (continuity of
the flow, compactness of the time range). -/
theorem isClosed_exists_refPos_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (LJ c : ℝ) :
    IsClosed {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ c} := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
      ‖refPos φ 0 p.1 p.2.1 - refPos φ 0 p.1 p.2.2‖) := by
    unfold refPos
    have h1 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (0 + (p.1 : ℝ)) 0 p.2.1) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (0 + (p.1 : ℝ), (0 : ℝ), p.2.1))
    have h2 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (0 + (p.1 : ℝ)) 0 p.2.2) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (0 + (p.1 : ℝ), (0 : ℝ), p.2.2))
    exact ((continuous_fst.comp h1).sub (continuous_fst.comp h2)).norm
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) |
      ‖refPos φ 0 p.1 p.2.1 - refPos φ 0 p.1 p.2.2‖ ≤ c} :=
    isClosed_le hcont continuous_const
  have := (isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) LJ) (Y := Phase × Phase)) _ hcl
  convert this using 1
  ext q
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨(⟨s, hs⟩, q), h, rfl⟩
  · rintro ⟨⟨⟨s, hs⟩, q'⟩, h, rfl⟩
    exact ⟨s, hs, h⟩

/-- **Leaf C: measurability of the relations** (the sets are closed: the flow is jointly
continuous, `IsVlasovCharacteristic.continuous`, and the time range `[0, L_J]` is compact). -/
theorem slow_global_measurable {ω T β c C₀ : ℝ} {fin : Phase → ℝ}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (hω : ω = 1 ∨ ω = -1) (Cc U S H LJ : ℝ) :
    MeasurableSet {q : Phase × Phase | slowPoss φ β N Cc U H LJ q.1 q.2} ∧
      MeasurableSet {q : Phase × Phase | slowRel φ β N Cc S H LJ q.1 q.2} := by
  have hex := isClosed_exists_refPos_le hω hS.sol hS.char LJ (Cc * H * etaScale β N)
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  constructor
  · have : {q : Phase × Phase | slowPoss φ β N Cc U H LJ q.1 q.2} =
        {q | U / Cc ≤ phaseDist q.1 q.2} ∩ ({q | phaseDist q.1 q.2 ≤ Cc * U} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ Cc * H * etaScale β N}) := by
      ext q; simp only [slowPoss, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le continuous_const hd).measurableSet).inter
      (((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet)
  · have : {q : Phase × Phase | slowRel φ β N Cc S H LJ q.1 q.2} =
        {q | phaseDist q.1 q.2 ≤ Cc * S} ∩
          {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ 0 s q.1 - refPos φ 0 s q.2‖ ≤ Cc * H * etaScale β N} := by
      ext q; simp only [slowRel, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [this]
    exact ((isClosed_le hd continuous_const).measurableSet).inter hex.measurableSet

end CoulombCutoff
