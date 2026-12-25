module

public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.DpFar2

/-! # Part F, Section 3: small lemmas for `displaced_recipients_of` (prefix `dpfd_`)

`dpfd_fam_t`: a family at the time `t` is a family at any later time `t' ≥ t` (used to pass from the
prefix time to `D.tf`, the time of `dp_list`).
`dpfd_notO`: a label `j ∈ D.O` never satisfies the stopping condition `δ₀ + Amax ≤ Cimp` at a time `u ≤ entry`
(the entry is `0`, so `Cimp = 0`, while `δ₀ > 0` and `Amax ≥ 0`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

/-- A family at the time `t` is a family at every later time `t'`. -/
lemma dpfd_fam_t {D : Block N} {H : Entries N} {t : ℝ} {lg lf lU : ℕ} {b' M : ℝ} {R : Finset (Fin N)}
    {uj : Fin N → ℝ} {Pn : Fin N → Finset (Fin N)} {τ : Fin N → Fin N → ℝ}
    (h : dp_Fam D H t lg lf lU b' M R uj Pn τ) {t' : ℝ} (ht : t ≤ t') :
    dp_Fam D H t' lg lf lU b' M R uj Pn τ where
  hkind := h.hkind
  hout := h.hout
  htime j hj := Icc_subset_Icc_right ht (h.htime j hj)
  hentry := h.hentry
  hpart := h.hpart

/-- A label of `O` never satisfies the stopping condition, if `δ₀ j > 0`. -/
lemma dpfd_notO {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (H : Entries N) (hD : D.Physical T pad f)
    (hH : H.IsHistory D) (j : Fin N) (hjO : j ∈ D.O) (hδ : 0 < D.δ₀ j) {u : ℝ} (hu0 : 0 ≤ u)
    (hue : u ≤ H.entry D j) (hcond : D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j) : False := by
  have hentry0 : H.entry D j = 0 := by
    unfold Entries.entry
    rw [if_pos hjO]
  have hu : u = 0 := le_antisymm (by rw [← hentry0]; exact hue) hu0
  have hCimp : H.Cimp D u j = 0 := by
    unfold Entries.Cimp
    rw [hentry0, hu]
    simp
  have hA : 0 ≤ H.Amax D u j := rh_Amax_nonneg D hD H hH hu0 j
  linarith

/-- The distance `b₁ = dpFar_b1` of the far part is at most `sc eb N` (`2 es β = β - 1`). -/
lemma dpfd_b1_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : BetaRange β) :
    dpFar_b1 n β ≤ sc eb n := by
  have hβ2 : β ≤ 739 / 1000 := (show 7 / 10 ≤ β ∧ β ≤ 739 / 1000 from hβ).2
  have h3 : 0 ≤ ed0 - 2 * es β := by
    unfold ed0 es eta; linarith
  unfold dpFar_b1
  exact dps_sc_mono hn (by linarith)

end ChaosF.Proofs

end
