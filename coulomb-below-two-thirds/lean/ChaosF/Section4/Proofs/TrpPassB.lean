module
public import ChaosF.Section4.Proofs.TrpPassA
public import ChaosF.Section4.Proofs.TrpPassN
public import ChaosF.Section4.Proofs.TrpRowsS
public import ChaosF.Section4.Proofs.TrpAsm

/-! # `trp_pass_stmt`: the pointwise impulse bound and the single-pair bound (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

theorem trp_eps_facts {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 1 ≤ N) :
    0 < E.ε N ∧ E.ε N ≤ 1 ∧ 0 < trpRs E N ∧ trpRs E N ≤ E.ε N := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have hε : E.ε N = (N : ℝ) ^ (-E.β) := rfl
  have hεpos : 0 < E.ε N := by rw [hε]; exact Real.rpow_pos_of_pos hx0 _
  have hε1 : E.ε N ≤ 1 := by
    rw [hε]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hβ.1])
  have hps : powScale (-10350) N ≤ 1 := by
    unfold powScale
    apply Real.rpow_le_one_of_one_le_of_nonpos hx1
    have := trp_eta_pos
    push_cast
    nlinarith
  have hps0 : 0 < powScale (-10350) N := by unfold powScale; exact Real.rpow_pos_of_pos hx0 _
  have hrs : trpRs E N = E.ε N * powScale (-10350) N := rfl
  refine ⟨hεpos, hε1, ?_, ?_⟩
  · rw [hrs]; exact mul_pos hεpos hps0
  · rw [hrs]; nlinarith

/-- `d♭ = N^{-378559 η}` is at least `N^{-1}` and positive. -/
theorem trp_dflat_facts {N : ℕ} (hN : 2 ≤ N) : 0 < Step.dFlat N ∧ (N : ℝ)⁻¹ ≤ Step.dFlat N := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  rw [trp_dflat_eq (by omega)]
  refine ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [eta])

/-- The impulse at a single pair of sources is controlled by the exterior envelope (K5a, K4, K5b). -/
theorem trp_P_bound {N : ℕ} {E : Env} {pad Cf cf : ℝ} {χ : ℝ → ℝ} (hE : E.Good pad Cf cf) {I : Step N}
    (ht : I.InTime E.T) (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hh : 0 < I.h) (hχ : RadialCutoff χ)
    (back : Bool) (Z : Config N) (i j : Fin N) (hj : j ≠ i) (t : ℝ) (htm : t ∈ Ioc I.a I.b) (V1 Q : ℝ)
    (hext1 : priceExtS I E χ (Step.dFlat N) back univ Z i ≤ priceExtS I E χ (iv_r N) back univ Z i + V1)
    (hext2 : priceExtS I E χ (iv_r N) back univ Z i ≤ V1)
    (hone : ‖trpP I E χ back {j} Z t i‖ ≤ Q) :
    ‖trpP I E χ back ((univ.erase i).erase j) Z t i‖ ≤ 2 * V1 + Q := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hd := trp_dflat_facts hN
  have hε : 0 < E.ε N := by
    have hx0 : (0 : ℝ) < N := by linarith
    show 0 < (N : ℝ) ^ (-E.β)
    exact Real.rpow_pos_of_pos hx0 _
  have hR := hd.1
  have hRN := hd.2
  have hsplit : trpP I E χ back univ Z t i =
      trpP I E χ back ((univ.erase i).erase j) Z t i + trpP I E χ back {j} Z t i := by
    have hjm : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
    have hi' : i ∉ (univ.erase i).erase j := fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
    rw [trp_add hE I ht χ hχ back hN hbig hR hRN hε hh univ Z t i,
      trp_add hE I ht χ hχ back hN hbig hR hRN hε hh ((univ.erase i).erase j) Z t i,
      Finset.erase_eq_of_notMem hi', ← Finset.add_sum_erase _ _ hjm]
    abel
  have hsub : trpP I E χ back ((univ.erase i).erase j) Z t i =
      trpP I E χ back univ Z t i - trpP I E χ back {j} Z t i := by
    rw [hsplit]; abel
  have huniv : ‖trpP I E χ back univ Z t i‖ ≤ 2 * V1 := by
    rw [trpP_eq ht back univ Z i htm]
    have h1 : ‖(I.extImp E χ (Step.dFlat N) back Z univ t i).1‖ ≤ priceExtS I E χ (Step.dFlat N) back univ Z i :=
      (norm_fst_le _).trans ((price_ext_uniform I E hE ht hN hh hbig χ hχ (Step.dFlat N) hR hRN hε back univ Z).1
        i t (Ioc_subset_Icc_self htm))
    linarith
  rw [hsub]
  calc ‖trpP I E χ back univ Z t i - trpP I E χ back {j} Z t i‖
      ≤ ‖trpP I E χ back univ Z t i‖ + ‖trpP I E χ back {j} Z t i‖ := norm_sub_le _ _
    _ ≤ 2 * V1 + Q := add_le_add huniv hone

end ChaosF.Proofs
