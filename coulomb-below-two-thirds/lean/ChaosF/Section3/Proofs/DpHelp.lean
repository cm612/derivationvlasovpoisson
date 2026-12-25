module

public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpLocalA
public import ChaosF.Section3.Proofs.DpHyp
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.MkFree

/-! # Part F, Section 3: helper lemmas of `dp_short` (prefix `dps_`)

Velocity chain, floor of a cell, amplitude `𝒜` of a regular label, and the exponent identities used in
`DpCell.lean` and `DpShort.lean`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

lemma dps_norm_sum (z : Phase) : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

lemma dps_vel_chain (a b pi pj gi gj : Pos) :
    ‖a - b‖ ≤ ‖gi - gj‖ + ‖pi - pj - (gi - gj)‖ + ‖a - pi‖ + ‖b - pj‖ := by
  have e : a - b = (gi - gj) + (pi - pj - (gi - gj)) + (a - pi) - (b - pj) := by abel
  rw [e]
  have h1 := norm_sub_le ((gi - gj) + (pi - pj - (gi - gj)) + (a - pi)) (b - pj)
  have h2 := norm_add_le ((gi - gj) + (pi - pj - (gi - gj))) (a - pi)
  have h3 := norm_add_le (gi - gj) (pi - pj - (gi - gj))
  linarith

/-- A point outside the current set is not yet entered: `u ≤ entry i`. -/
lemma dps_le_entry (D : Block N) (H : Entries N) (u : ℝ) (hu : u ≤ D.tf) (i : Fin N) (hi : i ∉ H.cur D u) :
    u ≤ H.entry D i := by
  by_contra hlt
  push_neg at hlt
  unfold Entries.entry at hlt
  split_ifs at hlt with hO
  · exact hi (by unfold Entries.cur; exact Finset.mem_union_left _ hO)
  · have hne : ({D.tf + 1} ∪ {t | ∃ n < H.len, i ∈ D.grp (H.rep n) ∧ t = H.time n} : Set ℝ).Nonempty :=
      ⟨D.tf + 1, Or.inl rfl⟩
    obtain ⟨b, hb, hbu⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hb with hb | ⟨n, hn, hin, rfl⟩
    · rw [Set.mem_singleton_iff] at hb
      linarith
    · apply hi
      unfold Entries.cur
      rw [Finset.mem_union, Finset.mem_biUnion]
      right
      refine ⟨n, ?_, hin⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hn, hbu.le⟩

lemma dps_floor_cell (τ ℓ : ℝ) (hℓ : 0 < ℓ) (hτ : 0 ≤ τ) :
    (⌊τ / ℓ⌋₊ : ℝ) * ℓ ≤ τ ∧ τ < ((⌊τ / ℓ⌋₊ : ℝ) + 1) * ℓ := by
  constructor
  · have := Nat.floor_le (div_nonneg hτ hℓ.le)
    rwa [le_div_iff₀ hℓ] at this
  · have := Nat.lt_floor_add_one (τ / ℓ)
    rwa [div_lt_iff₀ hℓ] at this

lemma dps_delta_nonneg {n : ℕ} (hn : 2 ≤ n) (D : Block n) (k : Fin n) : 0 ≤ D.δ₀ k := by
  unfold Block.δ₀
  split_ifs <;> exact (dps_sc_pos hn _).le

/-- The amplitude `𝒜` of a regular label stays below `sc (eD E_*) N` up to its entry time. -/
lemma dps_Amax_E {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (H : Entries N) (hD : D.Physical T pad f)
    (hn : 2 ≤ N) (hH : H.IsHistory D) (j : Fin N) (uj : ℝ) (huj : uj ∈ Icc 0 D.tf) (hje : uj ≤ H.entry D j)
    (hk : D.kind j ≠ Cls.secondary) (v : ℝ) (hv : v ∈ Icc 0 uj) : H.Amax D v j ≤ sc (eD EStar) N := by
  have hE0 : 0 ≤ sc (eD EStar) N := (dps_sc_pos hn _).le
  have hlt : ∀ w ∈ Ico 0 uj, H.Amax D w j ≤ sc (eD EStar) N := by
    intro w hw
    have hwD : w ∈ Icc 0 D.tf := ⟨hw.1, hw.2.le.trans huj.2⟩
    have h := dps_Amax_lt D H hD hH j hk w hwD (hw.2.trans_le hje)
    exact h.le.trans (dps_sc_mono (by omega) (dps_g0_le D j))
  rcases hv.2.lt_or_eq with h | h
  · exact hlt v ⟨hv.1, h⟩
  · rw [h]; exact dps_Amax_top D H hD hn hH j uj huj _ hE0 hlt

/-- The sum of the exponents: `sc (a + b) N = sc a N * sc b N`. -/
lemma dps_sc_add' (hn : 1 ≤ N) (a b : ℝ) : sc (a + b) N = sc a N * sc b N := dps_sc_add hn a b

lemma dps_exp_E : ed0 + EStar * eP ≤ eH := by
  unfold ed0 EStar eP eH eta; norm_num

/-- `q ≤ H_s/…`: a product of two powers, `c · sc e N ≤ 1` gives `c · sc a N ≤ sc b N` when `e + b = a`. -/
lemma dps_prod_le (hN : 2 ≤ N) (c e a b : ℝ) (h : c * sc e N ≤ 1) (hab : e + b = a) :
    c * sc a N ≤ sc b N := by
  have e1 := dps_sc_add' (N := N) (by omega) e b
  rw [hab] at e1
  rw [e1]
  have hb : 0 ≤ sc b N := (dps_sc_pos hN b).le
  nlinarith

lemma dps_s2 (D : Block N) (hN : 1 ≤ N) : charge N / D.ε = sc (D.β - 1) N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  unfold Block.ε coreRadius sc
  rw [hq, Real.rpow_sub h0, Real.rpow_neg h0.le, Real.rpow_one]
  field_simp


end ChaosF.Proofs

end
