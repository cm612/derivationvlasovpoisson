module

public import CoulombCutoff.Infra.VP.Apriori.Pfaffelmoser
public import CoulombCutoff.Infra.VP.Apriori.Reduction

/-!
# A priori bound on the spatial density and the field

Realises the a priori estimate behind global existence "with bounded spatial density" (rev4
L277--279, citing Grass, Thm 4.2.1; infrastructure I5; node A.I5.1, E1). The paper's text is a
citation. Lean form: bounds on `‖ρ_t‖_∞` (forward times, solutions on an open interval `J ∋ 0`)
and on `‖E_t‖_∞` (`|t| ≤ T + 1`, solutions on `ℝ`) depending only on `ω, T, c, M, B`.

Route (lean-expert DECOMPOSE, notes in `harness/notes/A.I5.1.md`): Pfaffelmoser--Schaeffer in
Rein's form, adapted to data with exponential velocity tails (Horst). The velocity support bound
`P(t)` is replaced by the velocity *displacement* of characteristics, `DispLe φ t P`; the tails
`f_t(x,v) ≤ A e^{-c (|v| - P)_+}` make `ρ_t ≲ P³` and `‖E_t‖ ≲ P²`; the kinetic energy is bounded
by energy conservation (both signs of `ω`); the Pfaffelmoser splitting gives velocity increments
`≲ Δ P^{4/5} log P` on time steps `Δ ≈ P^{-8/5}`, and a partition of `[0, T]` closes the bootstrap
`P ≤ 1 + C P^{9/10}`.

The analysis is done for a Lagrangian frame `IsVPFlowOn ω f fin T₀ G φ` (a global
measure-preserving flow of a frozen bounded field `G` that equals `E_s` for `s ∈ [0, T₀]`, with
`f_t = f_in ∘ φ_{0,t}` there); `exists_vpFlowOn` produces it from a classical solution on `J`.

Differs from the paper: stated for solutions on an interval `J` (not necessarily global), as the
continuation needs it; named `vp_density_apriori_bound` rather than the PLAN's
`vp_velocity_support_bound` since the data are not compactly supported (no support bound); the
route (displacement bootstrap with exponential tails) is chosen here, the paper only cites Grass.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Step 4: the bootstrap -/

/-- Summing increments over a partition (M): if every backward step of length `≤ h` moves the
velocity by at most `Bd`, then `DispLe φ t ((t/h + 1) Bd)`. Hint: `n = ⌈s/h⌉₊` equal steps
`sₖ = k s / n`; telescoping with `ζ = φ s_{k+1} 0 z` and `φ s_k s_{k+1} ζ = φ s_k 0 z`
(`hcomp`); `Finset.sum_range_sub`-style triangle inequality; `n ≤ s/h + 1`. -/
theorem dispLe_of_increments {φ : ℝ → ℝ → Phase → Phase}
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z)
    {t h Bd : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hBd : 0 ≤ Bd)
    (hinc : ∀ s₁ ∈ Icc 0 t, ∀ Δ ∈ Icc 0 (min h s₁), ∀ z : Phase,
      ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤ Bd) :
    DispLe φ t ((t / h + 1) * Bd) := by
  sorry

/-- Closing the bootstrap (L): `P ≤ 1 + C P^{9/10}`, `P ≥ 1` imply `P ≤ (1 + C)^{10}`. Hint: if
`P > (1+C)^{10}` then `P^{1/10} > 1 + C` and
`P = P^{1/10} P^{9/10} > (1 + C) P^{9/10} ≥ 1 + C P^{9/10}` (`Real.rpow_add`, `Real.rpow_natCast`). -/
theorem le_of_le_one_add_mul_rpow {P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (h : P ≤ 1 + C * P ^ (9 / 10 : ℝ)) : P ≤ (1 + C) ^ (10 : ℕ) := by
  sorry

/-- Uniform displacement bound (M, assembly): `DispLe φ T₀ P₀` with `P₀ = P₀(ω, T, c, M, B)`.
Hint: `P := 1 + sSup` of the displacements on `[0, T₀]` (finite by `exists_dispLe`), so
`DispLe φ T₀ P`. With `Eb = C₀ P²` (`density_field_le`), `K` (`kinetic_le`), take `p = P^{2/5}`,
`r = P^{4/5}`, `h = p / (8 (C₀+1) P²)`; `pfaffelmoser_increment` for steps `Δ ≤ h` gives
`Bd = (C₁ + C₂(1 + log 2P)) P^{4/5} h + 12 K P^{-4/5}`; `dispLe_of_increments`, `T₀ ≤ T`, and
`Real.log_le_rpow_div` give `P - 1 ≤ C P^{9/10}`; `le_of_le_one_add_mul_rpow`. -/
theorem IsVPFlowOn.dispLe_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      T₀ ≤ T → DispLe φ T₀ P₀ := by
  sorry

/-- Core a priori bound in the Lagrangian frame: `ρ_t, ‖E_t‖ ≤ C(ω, T, c, M, B)` on `[0, T₀]`,
`T₀ ≤ T`. From `dispLe_bound` and `density_field_le`. -/
theorem vpFlowOn_apriori {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ C : ℝ, ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      T₀ ≤ T → ∀ t ∈ Icc 0 T₀, ∀ x : Pos,
        spatialDensity f t x ≤ C ∧ ‖selfField ω f t x‖ ≤ C := by
  obtain ⟨P₀, hP₀, hdisp⟩ := IsVPFlowOn.dispLe_bound hω T c M B
  obtain ⟨C₀, hC₀, hbd⟩ := IsVPFlowOn.density_field_le hω c M B
  refine ⟨C₀ * P₀ ^ 3 + C₀ * P₀ ^ 2, fun fin f T₀ G φ hfin hfl hT t ht x => ?_⟩
  have h := hbd fin f T₀ G φ hfin hfl T₀ P₀ le_rfl hP₀ (hdisp fin f T₀ G φ hfin hfl hT) t ht x
  have hP : 0 ≤ P₀ := zero_le_one.trans hP₀
  have h2 : 0 ≤ C₀ * P₀ ^ 2 := mul_nonneg hC₀ (pow_nonneg hP _)
  have h3 : 0 ≤ C₀ * P₀ ^ 3 := mul_nonneg hC₀ (pow_nonneg hP _)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### The frozen statements -/

/-- A priori bound on the self field (REVIEW_FINDINGS F32; retargets A.I5.1; dependency of
`velocity_decay`, A.I4.4): for `ω = ±1`, `T`, and data constants `c, M, B` there is `C` such that
every classical solution `f` (on `ℝ`) with short datum `f 0 = f_in` satisfies
`‖E_t(x)‖ ≤ C` for `|t| ≤ T + 1`. Uniform in the solution, unlike the qualitative bound inside
`IsClassicalVPSolution`. Route: Pfaffelmoser--Schaeffer--Horst displacement bootstrap in the
Lagrangian frame (`vpFlowOn_apriori`), energy bound for both signs; time reversal for `t < 0`. -/
theorem vp_field_apriori_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ (T c M B : ℝ), ∃ C : ℝ, ∀ fin : Phase → ℝ,
      IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (-(T + 1)) (T + 1), ∀ x : Pos, ‖selfField ω f t x‖ ≤ C := by
  intro ω hω' T c M B
  have hω : ω = 1 ∨ ω = -1 := by simpa using hω'
  obtain ⟨C, hC⟩ := vpFlowOn_apriori hω (T + 1) c M B
  refine ⟨C, fun fin hfin f hf hf0 t ht x => ?_⟩
  have hfU := (isClassicalVPSolution_iff_on_univ ω f).1 hf
  rcases le_total 0 t with h | h
  · obtain ⟨G, φ, hfl⟩ := exists_vpFlowOn hfU (Set.mem_univ 0) (Set.mem_univ t) h hf0
    exact (hC fin f t G φ hfin hfl ht.2 t ⟨h, le_rfl⟩ x).2
  · have hg := hfU.timeReverse
    rw [Set.preimage_univ] at hg
    have hg0 : CoulombCutoff.timeReverse f 0 = fun z => fin (z.1, -z.2) := by
      funext z
      simp [CoulombCutoff.timeReverse, hf0]
    obtain ⟨G, φ, hfl⟩ :=
      exists_vpFlowOn hg (Set.mem_univ 0) (Set.mem_univ (-t)) (by linarith) hg0
    have := (hC _ _ (-t) G φ hfin.reflect hfl (by linarith [ht.1]) (-t)
      ⟨by linarith, le_rfl⟩ x).2
    rwa [selfField_timeReverse, neg_neg] at this

/-- A priori bound `‖ρ_t‖_∞ ≤ C` for `0 ≤ t ≤ T`, `t ∈ J` (A.I5.1), for every classical solution on
an open interval `J ∋ 0` with `f 0 = f_in` a short datum, `C = C(ω, T, c, M, B)`. -/
theorem vp_density_apriori_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 ≤ T)
    (c M B : ℝ) :
    ∃ C : ℝ, ∀ (J : Set ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ),
      IsShortDatum c M B fin → IsClassicalVPSolutionOn ω J f → (0 : ℝ) ∈ J → f 0 = fin →
      ∀ t ∈ J, 0 ≤ t → t ≤ T → ∀ x : Pos, |spatialDensity f t x| ≤ C := by
  obtain ⟨C, hC⟩ := vpFlowOn_apriori hω T c M B
  refine ⟨C, fun J fin f hfin hf h0 hf0 t ht ht0 htT x => ?_⟩
  obtain ⟨G, φ, hfl⟩ := exists_vpFlowOn hf h0 ht ht0 hf0
  have hρ := (hC fin f t G φ hfin hfl htT t ⟨ht0, le_rfl⟩ x).1
  have hnn : 0 ≤ spatialDensity f t x := integral_nonneg fun v => hf.nonneg t ht _
  rwa [abs_of_nonneg hnn]

end CoulombCutoff
