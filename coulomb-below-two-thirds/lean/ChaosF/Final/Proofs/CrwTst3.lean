module

public import ChaosF.Final.Proofs.CrwTst2
public import ChaosF.Final.Proofs.CrwDefs
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # Part F, `crw_tested` helpers 3 (prefix `crw`): identifications of the summands, the lintegral, the numerics
and the regrouping of the inner steps into the blocks. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset

theorem crw_work_eq (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : ℝ → Config N) (u : ℝ) :
    crwWork ζ β Z u = crwSumP ζ (coreRadius β N) Z (crwPW (coreRadius β N) Z) u := by
  unfold crwWork crwCoreSum crwSumP crwPW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold crwPairForce crwPairWeight crwTerm
  split_ifs <;> rfl

theorem crw_A_eq (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (S : Finset (Fin N)) (u : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖) =
      crwSumP ζ ε Z (crwPA S ε Z) u := by
  rw [crw_sum_conv S (fun i j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε)]
  unfold crwSumP
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold crwPA crwPW crwTerm
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem crw_G_eq (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (J : Finset (Fin N)) (u : ℝ) :
    ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖) =
      crwSumP ζ ε Z (crwPG J) u := by
  rw [crw_sum_conv J (fun i j => i < j)]
  unfold crwSumP
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold crwPG crwTerm
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem crw_K_eq (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (S J : Finset (Fin N)) (d : ℝ) (u : ℝ) :
    ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < d ∧ ¬(i ∈ J ∧ j ∈ J)),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖) =
      crwSumP ζ ε Z (crwPK S J d Z) u := by
  rw [crw_sum_conv Sᶜ (fun i j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ < d ∧ ¬(i ∈ J ∧ j ∈ J))]
  unfold crwSumP
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold crwPK crwTerm
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The lintegral of a nonnegative interval integrable function over `[0, te]`. -/
theorem crw_lint_eq (f : ℝ → ℝ) (te : ℝ) (hte : 0 ≤ te) (hf0 : ∀ t, 0 ≤ f t)
    (hfi : IntervalIntegrable f volume 0 te) :
    ∫⁻ t in Icc 0 te, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in (0 : ℝ)..te, f t) := by
  have hI : Integrable f (volume.restrict (Ioc 0 te)) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hte).1 hfi
    exact this
  rw [intervalIntegral.integral_of_le hte, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hf0)]
  exact (setLIntegral_congr Ioc_ae_eq_Icc).symm

/-! ## Numerics -/

theorem crw_eps_lt_scd (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ1 : 7 / 10 ≤ β) :
    coreRadius β N < scd N := by
  have hx : (1 : ℝ) < N := by exact_mod_cast hN
  unfold coreRadius scd powScale
  apply Real.rpow_lt_rpow_of_exponent_lt hx
  norm_num [eta]
  linarith

theorem crw_charge_le_eps (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ1 : 7 / 10 ≤ β) (hβ2 : β ≤ 1) :
    charge N ≤ coreRadius β N := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  change (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-β)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem crw_h_sq_le (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ1 : 7 / 10 ≤ β) (hβ2 : β ≤ 739 / 1000)
    (h : ℝ) (hh0 : 0 ≤ h) (hh : h ≤ scH N) : h ^ 2 ≤ charge N / coreRadius β N := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have e1 : scH N ^ 2 = (N : ℝ) ^ ((2 : ℝ) * (-260880 * eta)) := by
    unfold scH powScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have e2 : charge N / coreRadius β N = (N : ℝ) ^ (β - 1) := by
    change (N : ℝ)⁻¹ / (N : ℝ) ^ (-β) = (N : ℝ) ^ (β - 1)
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hx0]
    congr 1
    ring
  rw [e2]
  calc h ^ 2 ≤ scH N ^ 2 := pow_le_pow_left₀ hh0 hh 2
    _ = (N : ℝ) ^ ((2 : ℝ) * (-260880 * eta)) := e1
    _ ≤ (N : ℝ) ^ (β - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      norm_num [eta]
      linarith

theorem crw_sqrt_mul (x h : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h) (h2 : h ^ 2 ≤ x) :
    Real.sqrt x * h ≤ x := by
  have hle : h ≤ Real.sqrt x :=
    calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h2
  calc Real.sqrt x * h ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt hx

theorem crw_K_small (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ2 : β ≤ 739 / 1000) (c : ℝ) (hc : 0 < c) :
    (N : ℝ) ^ (-c) * likelihoodScale N ≤ (N : ℝ) * coreRadius β N := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e1 : (N : ℝ) ^ (-c) * likelihoodScale N = (N : ℝ) ^ (-c + 100315 * eta) := by
    unfold likelihoodScale
    rw [Real.rpow_add hx0]
  have e2 : (N : ℝ) * coreRadius β N = (N : ℝ) ^ (1 - β) := by
    unfold coreRadius
    rw [show (1 - β) = 1 + (-β) by ring, Real.rpow_add hx0, Real.rpow_one]
  rw [e1, e2]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  norm_num [eta]
  linarith

theorem crw_scBigH_le_one (N : ℕ) (hN : 1 ≤ N) : scBigH N ≤ 1 := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold scBigH powScale
  apply Real.rpow_le_one_of_one_le_of_nonpos hx1
  norm_num [eta]

theorem crw_scBigH_pos (N : ℕ) (hN : 1 ≤ N) : 0 < scBigH N := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scBigH powScale
  exact Real.rpow_pos_of_pos hx0 _

/-- The number of blocks times `scBigH` is bounded (`blockLen ∈ [scBigH/2, scBigH]`). -/
theorem crw_L_scBigH (s bl te : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hbl0 : 0 < bl) (hsbl : s / 2 ≤ bl)
    (hte : 0 ≤ te) (L : ℕ) (hL : L = nSteps bl te) : (L : ℝ) * s ≤ 2 * te + 1 := by
  have h1 : (L : ℝ) < te / bl + 1 := by
    rw [hL]
    unfold nSteps
    exact Nat.ceil_lt_add_one (div_nonneg hte hbl0.le)
  have h2 : (te / bl) * s ≤ 2 * te := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbl0]
    nlinarith
  have h3 : (L : ℝ) * s ≤ (te / bl + 1) * s := mul_le_mul_of_nonneg_right h1.le hs0.le
  nlinarith

/-! ## The regrouping over the blocks -/

theorem crw_block_lt (bl te : ℝ) (hbl0 : 0 < bl) (hte : 0 ≤ te) (l : ℕ) (hl : l < nSteps bl te) :
    (l : ℝ) * bl < te := by
  have h1 : (l : ℝ) < te / bl := Nat.lt_ceil.1 hl
  exact (lt_div_iff₀ hbl0).1 h1

theorem crw_L_mul (h : ℝ) (hh : 0 < h) (te bl : ℝ) (hbl0 : 0 < bl) (M : ℕ) (hbl : bl = (M : ℝ) * h)
    (hte : 0 ≤ te) : nSteps h te ≤ nSteps bl te * M := by
  unfold nSteps
  apply Nat.ceil_le.2
  have h1 : te ≤ ((⌈te / bl⌉₊ : ℕ) : ℝ) * bl := (div_le_iff₀ hbl0).1 (Nat.le_ceil _)
  rw [div_le_iff₀ hh]
  calc te ≤ ((⌈te / bl⌉₊ : ℕ) : ℝ) * bl := h1
    _ = ((⌈te / bl⌉₊ * M : ℕ) : ℝ) * h := by rw [hbl]; push_cast; ring

/-- The sum over the inner steps of the block-wise integrals, bounded by the number of blocks times the bound of one block. -/
theorem crw_group_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Z : ℝ → Config N}
    (hZ : Continuous Z) (hd : ∀ t, DistinctPositions (Z t)) (U : ℕ → Finset (Fin N))
    (h : ℝ) (hh : 0 < h) (te : ℝ) (hte : 0 ≤ te) (M : ℕ) (hM : 0 < M) (bl : ℝ) (hbl : bl = (M : ℝ) * h)
    (hbl0 : 0 < bl) (c : ℝ)
    (hc : ∀ l < nSteps bl te, ∫ u in startOf bl l..endOf bl te l, crwSumP ζ ε Z (crwPG (U l)) u ≤ c) :
    ∑ j ∈ range (nSteps h te), ∫ u in startOf h j..endOf h te j, crwSumP ζ ε Z (crwPG (U (j / M))) u ≤
      (nSteps bl te : ℝ) * c := by
  have hLM := crw_L_mul h hh te bl hbl0 M hbl hte
  rw [crw_sum_blocks (fun j => ∫ u in startOf h j..endOf h te j, crwSumP ζ ε Z (crwPG (U (j / M))) u)
    (nSteps h te) M (nSteps bl te) hLM]
  have hblock : ∀ l ∈ range (nSteps bl te),
      ∑ k ∈ range M, (if l * M + k < nSteps h te then
          (fun j => ∫ u in startOf h j..endOf h te j, crwSumP ζ ε Z (crwPG (U (j / M))) u) (l * M + k)
        else 0) = ∫ u in startOf bl l..endOf bl te l, crwSumP ζ ε Z (crwPG (U l)) u := by
    intro l hl
    have hl' : l < nSteps bl te := Finset.mem_range.1 hl
    rw [← crw_block_reg (fun u => crwSumP ζ ε Z (crwPG (U l)) u)
      (fun a b => crwSumP_ii hζ hε hZ hd _ (crw_ms_PG (U l) Z) a b) h hh te hte M l bl hbl
      (crw_block_lt bl te hbl0 hte l hl') (nSteps h te) rfl]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k < M := Finset.mem_range.1 hk
    have hdiv : (l * M + k) / M = l := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hkM, zero_add]
    simp only [hdiv]
  rw [Finset.sum_congr rfl hblock]
  calc ∑ l ∈ range (nSteps bl te), ∫ u in startOf bl l..endOf bl te l, crwSumP ζ ε Z (crwPG (U l)) u
      ≤ ∑ _l ∈ range (nSteps bl te), c := Finset.sum_le_sum fun l hl => hc l (Finset.mem_range.1 hl)
    _ = (nSteps bl te : ℝ) * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ChaosF.Proofs
