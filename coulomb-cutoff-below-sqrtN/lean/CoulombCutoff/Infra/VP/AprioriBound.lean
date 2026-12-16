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
  intro s hs z
  obtain ⟨hs0, hst⟩ := hs
  rcases hs0.eq_or_lt with h0 | hpos
  · subst h0
    have : (φ 0 0 z) = z := hself 0 z
    rw [this, sub_self, norm_zero]
    positivity
  set n : ℕ := ⌈s / h⌉₊ with hn
  have hsh : 0 ≤ s / h := by positivity
  have hnge : s / h ≤ n := Nat.le_ceil _
  have hnlt : (n : ℝ) < s / h + 1 := Nat.ceil_lt_add_one hsh
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnge
  have hΔ : s / n ≤ h := by
    rw [div_le_iff₀ hnpos]
    have := (div_le_iff₀ hh).1 hnge
    linarith
  have key : ∀ k : ℕ, k ≤ n → ‖(φ (k * (s / n)) 0 z).2 - z.2‖ ≤ k * Bd := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hself]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      set ζ := φ (((k + 1 : ℕ) : ℝ) * (s / n)) 0 z with hζ
      have hsn : 0 ≤ s / n := by positivity
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      have hs1 : ((k + 1 : ℕ) : ℝ) * (s / n) ≤ s := by
        calc ((k + 1 : ℕ) : ℝ) * (s / n) ≤ n * (s / n) := mul_le_mul_of_nonneg_right hkn hsn
          _ = s := by field_simp
      have hs1' : 0 ≤ ((k + 1 : ℕ) : ℝ) * (s / n) := by positivity
      have hΔs1 : s / n ≤ ((k + 1 : ℕ) : ℝ) * (s / n) := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        nlinarith
      have hstep := hinc (((k + 1 : ℕ) : ℝ) * (s / n)) ⟨hs1', hs1.trans hst⟩ (s / n)
        ⟨hsn, le_min hΔ hΔs1⟩ ζ
      have heq : ((k + 1 : ℕ) : ℝ) * (s / n) - s / n = k * (s / n) := by push_cast; ring
      rw [heq, hζ, hcomp] at hstep
      calc ‖(φ (((k + 1 : ℕ) : ℝ) * (s / n)) 0 z).2 - z.2‖
          ≤ ‖(φ (((k + 1 : ℕ) : ℝ) * (s / n)) 0 z).2 - (φ (k * (s / n)) 0 z).2‖ +
            ‖(φ (k * (s / n)) 0 z).2 - z.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Bd + k * Bd := by
            refine add_le_add ?_ ih'
            exact hstep
        _ = ((k + 1 : ℕ) : ℝ) * Bd := by push_cast; ring
  have hfin := key n le_rfl
  have : (n : ℝ) * (s / n) = s := by field_simp
  rw [this] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hBd)
  have : s / h ≤ t / h := div_le_div_of_nonneg_right hst hh.le
  linarith

/-- Closing the bootstrap (L): `P ≤ 1 + C P^{9/10}`, `P ≥ 1` imply `P ≤ (1 + C)^{10}`. Hint: if
`P > (1+C)^{10}` then `P^{1/10} > 1 + C` and
`P = P^{1/10} P^{9/10} > (1 + C) P^{9/10} ≥ 1 + C P^{9/10}` (`Real.rpow_add`, `Real.rpow_natCast`). -/
theorem le_of_le_one_add_mul_rpow {P C : ℝ} (hP : 1 ≤ P) (hC : 0 ≤ C)
    (h : P ≤ 1 + C * P ^ (9 / 10 : ℝ)) : P ≤ (1 + C) ^ (10 : ℕ) := by
  by_contra hcon
  push Not at hcon
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have h1 : (1 + C) < P ^ (1 / 10 : ℝ) := by
    have : ((1 + C) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) < P ^ (1 / 10 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hcon (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at this
  have h2 : P = P ^ (1 / 10 : ℝ) * P ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hP0]; norm_num
  have h3 : 0 < P ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have h4 : 1 ≤ P ^ (9 / 10 : ℝ) := Real.one_le_rpow hP (by norm_num)
  nlinarith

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
  obtain ⟨K, hK0, hK⟩ := IsVPFlowOn.kinetic_le hω c M B
  obtain ⟨C₀, hC₀, hdens⟩ := IsVPFlowOn.density_field_le hω c M B
  obtain ⟨C₁, C₂, hC₁, hC₂, hinc⟩ := IsVPFlowOn.pfaffelmoser_increment hω c M B
  set D : ℝ := 8 * (C₀ + 1) * max T 0 + 1 with hD
  set E : ℝ := C₁ + 7 * C₂ + 12 * K with hE
  have hD0 : 0 ≤ D := by positivity
  have hE0 : 0 ≤ E := by positivity
  refine ⟨(1 + D * E) ^ 10, one_le_pow₀ (by nlinarith [mul_nonneg hD0 hE0]), ?_⟩
  intro fin f T₀ G φ hfin hfl hT
  obtain ⟨P₁, hP₁, hdisp₁⟩ := hfl.exists_dispLe
  set S : Set ℝ := {x | ∃ s ∈ Icc 0 T₀, ∃ z : Phase, x = ‖(φ s 0 z).2 - z.2‖} with hS
  have hbdd : BddAbove S := ⟨P₁, by rintro x ⟨s, hs, z, rfl⟩; exact hdisp₁ s hs z⟩
  have hmem0 : ‖(φ 0 0 (0 : Phase)).2 - (0 : Phase).2‖ ∈ S := ⟨0, ⟨le_rfl, hfl.nonneg_T⟩, 0, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem0⟩
  set L := sSup S with hL
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (le_csSup hbdd hmem0)
  set P : ℝ := 1 + L with hPdef
  have hP1 : 1 ≤ P := by linarith
  have hdispP : DispLe φ T₀ P := fun s hs z =>
    (le_csSup hbdd ⟨s, hs, z, rfl⟩).trans (by linarith)
  obtain ⟨a, ha1, haP⟩ : ∃ a : ℝ, 1 ≤ a ∧ a ^ 10 = P :=
    ⟨P ^ (1 / 10 : ℝ), Real.one_le_rpow hP1 (by norm_num), by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num⟩
  have hapos : 0 < a := by linarith
  have hC₀' : 0 < C₀ + 1 := by linarith
  set q : ℝ := 1 / (8 * (C₀ + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]; nlinarith
  set Eb : ℝ := (C₀ + 1) * P ^ 2 with hEbdef
  have hEb : ∀ s ∈ Icc 0 T₀, ∀ x, ‖selfField ω f s x‖ ≤ Eb := fun s hs x =>
    ((hdens fin f T₀ G φ hfin hfl T₀ P le_rfl hP1 hdispP s hs x).2).trans
      (by nlinarith [sq_nonneg P])
  set p : ℝ := a ^ 4 with hpdef
  set r : ℝ := a ^ 8 with hrdef
  set h : ℝ := q / a ^ 16 with hhdef
  have hp : 0 < p := by positivity
  have hr : 0 < r := by positivity
  have hh : 0 < h := by positivity
  have hpP : p ≤ 2 * P := by
    rw [← haP]
    have : a ^ 4 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
    nlinarith [pow_pos hapos 10]
  have hhEb : h * Eb = p / 8 := by
    rw [hhdef, hEbdef, hq, ← haP, hpdef]
    field_simp
  have hlog : Real.log (2 * P / p) ≤ 6 * a := by
    have e : 2 * P / p = 2 * a ^ 6 := by
      rw [← haP, hpdef]; field_simp
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3 : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos hapos
    push_cast
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * P / p) := by
    have e : 2 * P / p = 2 * a ^ 6 := by
      rw [← haP, hpdef]; field_simp
    rw [e]
    exact Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 6) ha1])
  set Bd : ℝ := C₁ * p ^ 2 * h + C₂ * r * h * (1 + Real.log (2 * P / p)) + 12 * K / r with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hincr : ∀ s₁ ∈ Icc 0 T₀, ∀ Δ ∈ Icc 0 (min h s₁), ∀ z : Phase,
      ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤ Bd := by
    intro s₁ hs₁ Δ hΔ z
    have hΔh : Δ ≤ h := hΔ.2.trans (min_le_left _ _)
    have hΔs : Δ ≤ s₁ := hΔ.2.trans (min_le_right _ _)
    have hΔE : Δ * Eb ≤ p / 8 := by
      rw [← hhEb]
      exact mul_le_mul_of_nonneg_right hΔh (by positivity)
    have := hinc fin f T₀ G φ hfin hfl T₀ P K Eb p r Δ s₁ le_rfl hP1 hdispP
      (fun s hs => hK fin f T₀ G φ hfin hfl s hs) hEb hp hpP hr hΔ.1 hΔE ⟨hΔs, hs₁.2⟩ z
    refine this.trans ?_
    have h1 : 0 ≤ 1 + Real.log (2 * P / p) := by linarith
    have : C₁ * p ^ 2 * Δ ≤ C₁ * p ^ 2 * h := by gcongr
    have : C₂ * r * Δ * (1 + Real.log (2 * P / p)) ≤ C₂ * r * h * (1 + Real.log (2 * P / p)) := by
      gcongr
    rw [hBd]; linarith
  have hmain := dispLe_of_increments hfl.comp hfl.self hfl.nonneg_T hh hBd0 hincr
  have hLle : L ≤ (T₀ / h + 1) * Bd := by
    refine csSup_le hne ?_
    rintro x ⟨s, hs, z, rfl⟩
    exact hmain s hs z
  have ha16 : 1 ≤ a ^ 16 := one_le_pow₀ ha1
  have hT0 : T₀ ≤ max T 0 := hT.trans (le_max_left _ _)
  have hTh : T₀ / h + 1 ≤ D * a ^ 16 := by
    have e : T₀ / h = 8 * (C₀ + 1) * T₀ * a ^ 16 := by
      rw [hhdef, hq]; field_simp
    rw [e, hD]
    have : 8 * (C₀ + 1) * T₀ * a ^ 16 ≤ 8 * (C₀ + 1) * max T 0 * a ^ 16 := by
      have := hfl.nonneg_T
      gcongr
    nlinarith
  have hBdle : Bd ≤ E * a / a ^ 8 := by
    have e : Bd = (C₁ * q + C₂ * q * (1 + Real.log (2 * P / p)) + 12 * K) / a ^ 8 := by
      rw [hBd, hhdef, hpdef, hrdef]; field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h7 : 1 + Real.log (2 * P / p) ≤ 7 * a := by linarith
    have : C₂ * q * (1 + Real.log (2 * P / p)) ≤ C₂ * 1 * (7 * a) := by gcongr
    have : C₁ * q ≤ C₁ := by nlinarith
    rw [hE]; nlinarith
  have hest : (T₀ / h + 1) * Bd ≤ D * E * a ^ 9 := by
    calc (T₀ / h + 1) * Bd ≤ (D * a ^ 16) * (E * a / a ^ 8) :=
          mul_le_mul hTh hBdle hBd0 (by positivity)
      _ = D * E * a ^ 9 := by field_simp
  have hle : a ≤ 1 + D * E := by
    by_contra hcon
    push Not at hcon
    have h9 : 1 ≤ a ^ 9 := one_le_pow₀ ha1
    have h10 : a ^ 10 = a * a ^ 9 := by ring
    have : a ^ 10 ≤ 1 + D * E * a ^ 9 := by rw [haP, hPdef]; linarith
    nlinarith [mul_pos (sub_pos.2 hcon) (pow_pos hapos 9)]
  have hPle : P ≤ (1 + D * E) ^ 10 := by
    rw [← haP]; exact pow_le_pow_left₀ hapos.le hle 10
  exact fun s hs z => (hdispP s hs z).trans hPle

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
