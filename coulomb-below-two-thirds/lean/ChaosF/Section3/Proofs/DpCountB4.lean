module

public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpNum
public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.DpCountB1
public import ChaosF.Section3.Proofs.DpCountB2
public import ChaosF.Section3.Proofs.DpCountB3
public import ChaosF.Section3.Proofs.DpHyp
public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.DpFarCount

/-! # Part F, Section 3: the recipients of a triple with restarted tests, `dp_countB` (prefix `dpb_`)

`dp_countB` (case B: `P^f P^g min(1,U) ≤ P^ξ`): the partners `Pn j` (`j ∈ R`) of a family `dp_Fam` with
distance bound `b₁ = sc(eb - rr)` number at most `k · mr · sc(-(ζ₀/2) eP)`, where `mr = P^g d₀ min(1,U)/s₂`.
Choose a grid exponent `x ∈ 𝒵₀` with `sc(x eP) ≤ mr · sc(-ζ₀ eP) ≤ sc((x+ζ₀/2) eP)` (`dpb_grid`); the
cells of length `h' = sc(eH - x eP)` restart the recipients at the grid times `l h'`; each partner is hit by the
test of its recipient in the cell containing its time (`dpb_hit`); the one-list bound `OneListOK` counts the labels
hit in each cell (`dpb_cell`); the cells cover `[0, 2 Hs]` (`dpb_cover`). The restart hypothesis is the field
`SampleTests.restart` of `MixedDefs.lean`, written out here so that this file does not import `MixedDefs`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- The grid `𝒵₀ = {j ζ₀/2 : 1 ≤ j ≤ 20000}` with `ζ₀ = 1/1000`, i.e. `{j/2000}`. -/
noncomputable def dpbZ0 : Finset ℝ := (Finset.Icc 1 20000).image fun j : ℕ => (j : ℝ) / 2000

/-- Grid choice: for `mr` with `P^{19/10} ≤ mr ≤ P^6` there is `x ∈ 𝒵₀` with
`sc(x eP) ≤ mr · sc(-ζ₀ eP) ≤ sc((x + ζ₀/2) eP)`. -/
lemma dpb_grid (hN : 2 ≤ N) (mr : ℝ) (h1 : sc (19 / 10 * eP) N ≤ mr) (h2 : mr ≤ sc (6 * eP) N) :
    ∃ x ∈ dpbZ0, sc (x * eP) N ≤ mr * sc (-(1 / 1000) * eP) N ∧
      mr * sc (-(1 / 1000) * eP) N ≤ sc ((x + 1 / 2000) * eP) N := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos hNr
  have hlam : 0 < eP * Real.log (N : ℝ) := mul_pos dps_eP_pos hlN
  have hsc : ∀ a : ℝ, sc a N = Real.exp (a * Real.log (N : ℝ)) := by
    intro a
    unfold sc
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  have hpos19 : 0 < sc (19 / 10 * eP) N := dps_sc_pos hN _
  have hmpos : 0 < mr := lt_of_lt_of_le hpos19 h1
  have hA1 : 19 / 10 * eP * Real.log (N : ℝ) ≤ Real.log mr := by
    have := Real.log_le_log hpos19 h1
    rwa [hsc, Real.log_exp] at this
  have hA2 : Real.log mr ≤ 6 * eP * Real.log (N : ℝ) := by
    have := Real.log_le_log hmpos h2
    rwa [hsc, Real.log_exp] at this
  have hA : Real.log mr * 1 = Real.log mr := mul_one _
  set lam := eP * Real.log (N : ℝ) with hlamdef
  set A := Real.log mr with hAdef
  set y : ℝ := A / lam - 1 / 1000 with hy
  have hyA : y * lam = A - lam / 1000 := by
    rw [hy]; field_simp
  have hy1 : 1 ≤ 2000 * y := by
    have : 19 / 10 ≤ A / lam := by
      rw [le_div_iff₀ hlam]; nlinarith
    rw [hy]; linarith
  have hy2 : 2000 * y ≤ 12000 := by
    have : A / lam ≤ 6 := by
      rw [div_le_iff₀ hlam]; nlinarith
    rw [hy]; linarith
  set j : ℕ := ⌊2000 * y⌋₊ with hj
  have hj0 : 0 ≤ 2000 * y := by linarith
  have hjle : (j : ℝ) ≤ 2000 * y := Nat.floor_le hj0
  have hjlt : 2000 * y < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hy1)
  have hj2 : j ≤ 12000 := by
    have h := Nat.floor_le_floor (R := ℝ) hy2
    simpa using h
  have hyeq : y * lam = A + (-(1 / 1000) * eP) * Real.log (N : ℝ) := by
    rw [hyA, hlamdef]; ring
  have hmul : mr * sc (-(1 / 1000) * eP) N = Real.exp (A + (-(1 / 1000) * eP) * Real.log (N : ℝ)) := by
    rw [hsc, Real.exp_add, hAdef, Real.exp_log hmpos]
  refine ⟨(j : ℝ) / 2000, ?_, ?_, ?_⟩
  · unfold dpbZ0
    exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, by omega⟩, rfl⟩
  · rw [hmul, hsc, ← hyeq]
    apply Real.exp_le_exp.2
    rw [hlamdef] at *
    have hx : (j : ℝ) / 2000 ≤ y := by linarith
    nlinarith [hx, hlam]
  · rw [hmul, hsc]
    apply Real.exp_le_exp.2
    rw [← hyeq]
    have hx : y < (j : ℝ) / 2000 + 1 / 2000 := by linarith
    have hl : 0 < Real.log (N : ℝ) := hlN
    nlinarith [hx, hlam]

/-- The cells cover the window: the cell index `⌊τ / h'⌋₊` of a time `τ ∈ [0, 2 Hs]` is below `Ln`. -/
lemma dpb_cover {Pn : Fin N → Finset (Fin N)} {R : Finset (Fin N)}
    (live : ℕ → Finset (Fin N)) (Ln : ℕ)
    (hlive : ∀ j ∈ R, ∀ i ∈ Pn j, ∃ l : ℕ, l < Ln ∧ i ∈ live l) :
    ((R.biUnion Pn).card : ℝ) ≤ ∑ l ∈ range Ln, ((live l).card : ℝ) := by
  have hsub : R.biUnion Pn ⊆ (range Ln).biUnion live := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨j, hj, hij⟩ := hi
    obtain ⟨l, hl, hil⟩ := hlive j hj i hij
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 hl, hil⟩
  have h1 : (R.biUnion Pn).card ≤ ((range Ln).biUnion live).card := Finset.card_le_card hsub
  have h2 : ((range Ln).biUnion live).card ≤ ∑ l ∈ range Ln, (live l).card := Finset.card_biUnion_le
  exact_mod_cast h1.trans h2

/-- The partner `i` of `j` at a time `τ i` in the cell `[l h', (l+1) h']` is hit by the restarted test of `j`
(`dph_hit`, with the restart bound `rr_restart` for `i` and for `j`). Explicit statement, to be proved. -/
lemma dpb_hit_cell (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ) (z zi γj γi : Phase) (u start len B U e₁ e₂ e₃ e₄ R V : ℝ)
    (hu : u ∈ Icc start (start + len)) (hj1 : ‖γj.1 - (ref φ t₀ u z).1‖ ≤ e₁)
    (hj2 : ‖γj.2 - (ref φ t₀ u z).2‖ ≤ e₂) (hi1 : ‖γi.1 - (ref φ t₀ u zi).1‖ ≤ e₃)
    (hi2 : ‖γi.2 - (ref φ t₀ u zi).2‖ ≤ e₄) (hr : ‖γi.1 - γj.1‖ ≤ R) (hv : ‖γi.2 - γj.2‖ ≤ V)
    (hB : e₁ + R + e₃ ≤ B) (hK : e₂ + V + e₄ ≤ K * U) :
    (dphTest φ t₀ z start len B U).Hit φ t₀ K u zi :=
  dph_hit φ t₀ K z zi γj γi u start len B U e₁ e₂ e₃ e₄ R V hu hj1 hj2 hi1 hi2 hr hv hB hK

/-- The restarted tests of the recipients in one cell are `Ok` (`dph_ok`), for the cell length `h'`, width `B`
and speed `U`; the hypotheses are those of `dph_ok`. Explicit statement, to be proved. -/
lemma dpb_ok_cell (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (z : Phase) (start len B U : ℝ)
    (hz : ‖z‖ ≤ (N : ℝ) ^ m) (hslab : 0 ≤ start ∧ start + len ≤ 3 * sc eH N)
    (hmesh : B / U ≤ len) (hB : (N : ℝ) ^ (-(m : ℝ)) ≤ B ∧ B ≤ (N : ℝ) ^ m)
    (hU : (N : ℝ) ^ (-(m : ℝ)) ≤ U ∧ U ≤ (N : ℝ) ^ m) :
    (dphTest φ t₀ z start len B U).Ok φ t₀ N m :=
  dph_ok φ t₀ N m z start len B U hz hslab hmesh hB hU

/-- The counting of case B: the number of the labels hit in a cell of the restarted tests of `R` is at most
`C L⁴ (k + N · k · mean)`, by `OneListOK` (`k = D.k ≥ #R`); the cells are indexed by `l < Ln`. -/
lemma dpb_cell_count (D : Block N) (m : ℕ) (K C : ℝ) (h' B U : ℝ) (l : ℕ) (Lst : Finset VisitTest)
    (hL : OneListOK D.φ (D.t₀ + l * h') D.k (D.γ (l * h')) m K C)
    (hcard : (Lst.card : ℝ) ≤ D.k) (hok : ∀ τ ∈ Lst, τ.Ok D.φ (D.t₀ + l * h') N m) :
    ((univ.filter fun j => ∃ τ ∈ Lst, ∃ u, τ.Hit D.φ (D.t₀ + l * h') K u (D.γ (l * h') j)).card : ℝ) ≤
      C * logScale N ^ 4 * (D.k + N * ∑ τ ∈ Lst, τ.mean) :=
  hL Lst hcard hok

end ChaosF.Proofs

end
