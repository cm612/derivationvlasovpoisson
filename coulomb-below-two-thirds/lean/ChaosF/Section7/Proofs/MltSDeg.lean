module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MltSFib
public import ChaosF.Section7.Proofs.TclStar
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Job C3 (`mlt_chg_degree`): every label has few changing partners outside a small set `O`.

With `Λ = Ct (log N)^mt`, the fibre bound of `mlt_chg_fibre` is `≤ N^(-13/10)` for large `N`
(`τ R² GG⁴ = N^e`, `e ≤ -1.4`, and `(log N)^k ≤ N^(1/10)`), so `tcl_star` (with `c = 3/10`, `D = 4`) applies.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Filter Topology
open scoped ENNReal
open Classical

theorem mlt_exp_bound (N : ℕ) (hN : 0 < (N : ℝ)) :
    scTau N * scRf N ^ 2 * GG N ^ 4 = (N : ℝ) ^ ((-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta) +
      4 * ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)))) := by
  rw [mlt_scTau_eq, mlt_scRf_eq, mlt_GG_eq N hN, mlt_rpow_nat _ _ hN.le 2, mlt_rpow_nat _ _ hN.le 4,
    ← Real.rpow_add hN, ← Real.rpow_add hN]
  norm_num

theorem mlt_exp_small : (-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta) +
      4 * ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))) ≤ -14 / 10 := by
  unfold eta; norm_num

/-- **Job C3 `mlt_chg_degree`**: with `Λ = Ct (log N)^mt`, outside a set `O` of at most `C p` labels every label has
fewer than `4` changing partners (`mlt_chgE`) outside `O`, on a good set of samples. -/
theorem mlt_chg_degree (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf Ct mt a : ℝ)
    (hCt : 1 ≤ Ct) (hmt : 0 ≤ mt) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∃ G : Set (Fin N → Phase), SampleGood a 1 (RepulsiveChaos.productLaw F.E.f s N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * likelihoodScale N ∧
          ∀ i ∉ O, (Finset.univ.filter fun k => k ∉ O ∧ k ≠ i ∧
            mlt_chgE F N s (Ct * Real.log (N : ℝ) ^ mt) (Z i) (Z k)).card < 4 := by
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := mlt_chg_fibre P hP Bs T pad Cf cf
  obtain ⟨C₄, hC₄, hstar⟩ := tcl_star (3 / 10) 4 (by norm_num) a ha
  have hCt0 : 0 < Ct := by linarith
  have hC₂Ct : 0 < C₂ * Ct ^ 4 := mul_pos hC₂ (pow_pos hCt0 4)
  have hA := (isLittleO_log_rpow_rpow_atTop (s := 1 / 10) (2 + 4 * mt) (by norm_num)).bound
    (one_div_pos.2 hC₂Ct)
  have hB := (isLittleO_log_rpow_rpow_atTop (s := 1) mt one_pos).bound (one_div_pos.2 hCt0)
  have hev : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ (2 + 4 * mt)‖ ≤ 1 / (C₂ * Ct ^ 4) * ‖x ^ (1 / 10 : ℝ)‖ ∧
      ‖Real.log x ^ mt‖ ≤ 1 / Ct * ‖x ^ (1 : ℝ)‖ ∧ 3 ≤ x :=
    hA.and (hB.and (eventually_ge_atTop 3))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨C₄, hC₄, max N₂ ⌈max X 3⌉₊, fun F N s hN hF => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have h1 : ((⌈max X 3⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have h2 : max X 3 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) h1
  obtain ⟨hA', hB', h3N⟩ := hX (N : ℝ) (le_trans (le_max_left _ _) h2)
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hN0).2 (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hLk : Real.log (N : ℝ) ^ (2 + 4 * mt) ≤ 1 / (C₂ * Ct ^ 4) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have := hA'
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at this
  have hLm : Real.log (N : ℝ) ^ mt ≤ 1 / Ct * (N : ℝ) := by
    have := hB'
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _),
      Real.rpow_one] at this
  have hΛ1 : 1 ≤ Ct * Real.log (N : ℝ) ^ mt :=
    one_le_mul_of_one_le_of_one_le hCt (Real.one_le_rpow hL1 hmt)
  have hΛN : Ct * Real.log (N : ℝ) ^ mt ≤ N := by
    calc Ct * Real.log (N : ℝ) ^ mt ≤ Ct * (1 / Ct * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hLm (by linarith)
      _ = N := by field_simp
  obtain ⟨E, hEm, hEsub, hfib⟩ := hN₂ F N s (Ct * Real.log (N : ℝ) ^ mt) hN2 hF hΛ1 hΛN
  -- the fibre bound `≤ N^(-13/10)`
  have hkey : C₂ * Real.log (N : ℝ) ^ 2 * (Ct * Real.log (N : ℝ) ^ mt) ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4
      = (C₂ * Ct ^ 4) * Real.log (N : ℝ) ^ (2 + 4 * mt) * (scTau N * scRf N ^ 2 * GG N ^ 4) := by
    have e1 : Real.log (N : ℝ) ^ (2 + 4 * mt) = Real.log (N : ℝ) ^ 2 * (Real.log (N : ℝ) ^ mt) ^ 4 := by
      have e2 : Real.log (N : ℝ) ^ (4 * mt) = (Real.log (N : ℝ) ^ mt) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
      rw [Real.rpow_add hL0, Real.rpow_two, e2]
    rw [e1]; ring
  have hpos : 0 ≤ scTau N * scRf N ^ 2 * GG N ^ 4 := by
    rw [mlt_exp_bound N hN0]; positivity
  have hXb : C₂ * Real.log (N : ℝ) ^ 2 * (Ct * Real.log (N : ℝ) ^ mt) ^ 4 * scTau N * scRf N ^ 2 * GG N ^ 4
      ≤ (N : ℝ) ^ ((-1 : ℝ) - 3 / 10) := by
    rw [hkey]
    calc (C₂ * Ct ^ 4) * Real.log (N : ℝ) ^ (2 + 4 * mt) * (scTau N * scRf N ^ 2 * GG N ^ 4)
        ≤ (C₂ * Ct ^ 4) * (1 / (C₂ * Ct ^ 4) * (N : ℝ) ^ (1 / 10 : ℝ)) * (scTau N * scRf N ^ 2 * GG N ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk hC₂Ct.le) hpos
      _ = (N : ℝ) ^ (1 / 10 : ℝ) * (scTau N * scRf N ^ 2 * GG N ^ 4) := by field_simp
      _ = (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ ((-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta) +
            4 * ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)))) := by
          rw [mlt_exp_bound N hN0]
      _ = (N : ℝ) ^ (1 / 10 + ((-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta) +
            4 * ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))))) :=
          (Real.rpow_add hN0 _ _).symm
      _ ≤ (N : ℝ) ^ ((-1 : ℝ) - 3 / 10) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [mlt_exp_small])
  have hfibN : ∀ w : Phase, RepulsiveChaos.markLaw F.E.f s {w' | (w, w') ∈ E} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-1 - 3 / 10 : ℝ)) := fun w =>
    (hfib w).trans (ENNReal.ofReal_le_ofReal hXb)
  have hsW : s ∈ paddedWindow F.E.T pad := by
    have hp := hF.env.data.pad_pos
    exact ⟨by linarith [hF.ok.start, hF.mem.1], by linarith [hF.ok.stop, hF.mem.2]⟩
  have := (dns_markLaw_facts hF.env.data.toDensData s hsW).1
  obtain ⟨G, hG, hGgood⟩ := hstar N (by exact_mod_cast hN1) F.E.f s E hEm hfibN inferInstance
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨O, hOc, hO⟩ := hGgood Z hZ
  refine ⟨O, hOc, fun i hi => lt_of_le_of_lt (Finset.card_le_card ?_) (hO i hi)⟩
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨hk.1, hk.2.1, hEsub _ _ hk.2.2⟩

end ChaosF.Proofs
