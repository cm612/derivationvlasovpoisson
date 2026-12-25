module

public import ChaosF.Section3.Proofs.DpFam
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.RbFinA
public import ChaosF.Section3.Proofs.RbFinB

/-! # Part F, Section 3: the recipients of one triple have few reached partners (prefix `dpc_`/`dp_`)

`dp_countA`: the partners `Pn j` (`j ∈ R`) of a family `dp_Fam` all lie in the reach set `H.reach D t g` of one
level `g` with `P^g = 2^lf` (`rch_lev`), because `2^lf d₀ ≤ 𝒜_{τ i}(i) ≤ 𝒜_t(i)` (`rch_Amax_mono`).
The first claim of the reach bound (`hreach`, the first conjunct of `rch_ReachBody`) then bounds the count. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- `1 ≤ logScale N` (as `ro_logScale_ge`). -/
lemma dpc_logScale_ge (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log 4 ≤ Real.log (2 * (N : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := Real.log_two_gt_d9
  linarith

/-- The exponent bound `sc(max(2c⋆ - g, 0) eP) ≤ max(1, sc(2c⋆ eP)/P)` for `P = sc(g eP)`. -/
lemma dpc_sc_bound (hN : 2 ≤ N) (g Pf : ℝ) (hg : sc (g * eP) N = Pf) :
    sc (max (2 * cStar - g) 0 * eP) N ≤ max 1 (sc (2 * cStar * eP) N / Pf) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  unfold sc at hg ⊢
  rcases le_total g (2 * cStar) with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 * cStar - g)]
    have e : (2 * cStar - g) * eP = 2 * cStar * eP - g * eP := by ring
    rw [e, Real.rpow_sub hpos, hg]
    exact le_max_right _ _
  · rw [max_eq_right (by linarith : 2 * cStar - g ≤ 0)]
    simp only [zero_mul, Real.rpow_zero]
    exact le_max_left _ _

/-- `dp_countA`: the partners of the recipients of a family in one triple number at most
`C L^m' k max(1, sc(2c⋆ eP)/P^f)`, where `P^f = 2^lf`. The reach claim `hreach` is the first claim of `reach_bound`
(`rch_ReachBody`) for the block `D`, the history `H` and the time `t`; `hlf` is the level bound of `dp_Fam`. -/
theorem dp_countA {T pad : ℝ} {f : ℝ → Phase → ℝ} (hN : 2 ≤ N) (D : Block N) (hD : D.Physical T pad f)
    (H : Entries N) (hH : H.IsHistory D) (t : ℝ) (ht : t ∈ Icc 0 D.tf)
    (C : ℝ) (hC : 0 ≤ C) (m' : ℕ)
    (hreach : ∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N)
    (hk : 0 ≤ D.k) (lg lf lU : ℕ) (b' M : ℝ) (R : Finset (Fin N)) (uj : Fin N → ℝ) (Pn : Fin N → Finset (Fin N))
    (τ : Fin N → Fin N → ℝ) (hF : dp_Fam D H t lg lf lU b' M R uj Pn τ)
    (hlf : 2 ^ lf * sc ed0 N ≤ sc (eD EStar) N) :
    ((R.biUnion Pn).card : ℝ) ≤ C * logScale N ^ m' * D.k * max 1 (sc (2 * cStar * eP) N / 2 ^ lf) := by
  have hn1 : 1 ≤ N := by omega
  have hd0 : 0 < sc ed0 N := by unfold sc; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hEs : sc (eD EStar) N = sc ed0 N * sc (EStar * eP) N := by
    unfold eD; exact dps_sc_add' hn1 _ _
  have hle : (2 : ℝ) ^ lf ≤ sc (EStar * eP) N := by
    refine le_of_mul_le_mul_left (?_ : sc ed0 N * 2 ^ lf ≤ sc ed0 N * sc (EStar * eP) N) hd0
    rw [hEs] at hlf
    linarith [mul_comm ((2 : ℝ) ^ lf) (sc ed0 N), mul_comm (sc ed0 N) (sc (EStar * eP) N)]
  obtain ⟨g, hgL, hgP, -, -⟩ := rch_lev N hN lf hle
  have hsub : R.biUnion Pn ⊆ H.reach D t g := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨j, hj, hij⟩ := hi
    have hp := hF.hpart j hj
    have hdisp := (hp.disp i hij).1
    have hlev := (hp.level i hij).1
    have hτ0 : 0 ≤ τ j i := (hp.time i hij).1
    have hτt : τ j i ≤ t := (hp.time i hij).2.trans (hF.htime j hj).2
    have hA := rch_Amax_mono D hD hN H hH i (τ j i) t hτ0 hτt ht
    have hsc : sc (eD g) N = sc ed0 N * (2 : ℝ) ^ lf := by
      unfold eD; rw [dps_sc_add' hn1 _ _, hgP]
    simp only [Entries.reach, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hdisp.1, ?_⟩
    rw [hsc]
    linarith [hlev, hA]
  have hcard : ((R.biUnion Pn).card : ℝ) ≤ ((H.reach D t g).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hL : 0 ≤ C * logScale N ^ m' * D.k :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith [dpc_logScale_ge hN]) m')) hk
  calc ((R.biUnion Pn).card : ℝ) ≤ ((H.reach D t g).card : ℝ) := hcard
    _ ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N := hreach g hgL
    _ ≤ C * logScale N ^ m' * D.k * max 1 (sc (2 * cStar * eP) N / 2 ^ lf) :=
      mul_le_mul_of_nonneg_left (dpc_sc_bound hN g _ hgP) hL

end ChaosF.Proofs

end
