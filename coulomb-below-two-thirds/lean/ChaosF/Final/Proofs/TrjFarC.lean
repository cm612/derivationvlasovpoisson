module

public import ChaosF.Final.Proofs.TrjFarB
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3` (fixed-time centred estimate): the main theorem `trf_centred` (prefix `trf_`)

Assembly from `TrjFarA` (kernel and colour identities, proved) and `TrjFarB` (row split and mass bound
proved; `trf_mean_field` and `trf_key`, the two inputs of `TrjFarB`, are proved there).

* `trf_absorb`: the confidence `a + 1` with constant `C₀` is absorbed into `a` with constant `1` for large `N`
  (`C₀ ≤ exp(p)`, `p = N^(100315 η) → ∞`).
* `trf_centred`: `∑_i ‖∑_{j≠i} q K_D(x_i - x_j) - E(x_i)‖ ≤ (C_key + C_mf + 1) N D`, since the row remainder
  `(m - E) - q m` is bounded by `(C_mf + 1) D` (`q D⁻² = D`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset Filter

lemma trf_absorb (C₀ : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C₀ ≤ Real.exp (ChaosF.likelihoodScale N) := by
  have hs : (0 : ℝ) < 100315 * ChaosF.eta := by unfold ChaosF.eta; norm_num
  have h1 : ∀ᶠ x : ℝ in atTop, C₀ ≤ x ^ (100315 * ChaosF.eta) :=
    (tendsto_rpow_atTop hs).eventually_ge_atTop C₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h1)
  refine ⟨N₀, fun N hN => ?_⟩
  have h2 := hN₀ N hN
  unfold ChaosF.likelihoodScale
  have h3 := Real.add_one_le_exp ((N : ℝ) ^ (100315 * ChaosF.eta))
  linarith

lemma trf_sampleGood_absorb {N : ℕ} (a C₀ : ℝ) (μ : Measure (ChaosF.Config N)) (G : Set (ChaosF.Config N))
    (hG : ChaosF.SampleGood (a + 1) C₀ μ G) (hC : C₀ ≤ Real.exp (ChaosF.likelihoodScale N)) :
    ChaosF.SampleGood a 1 μ G := by
  refine ⟨hG.1, hG.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  set p := ChaosF.likelihoodScale N with hp
  have e : -(a + 1) * p = -a * p + -p := by ring
  rw [e, Real.exp_add]
  have h1 : C₀ * Real.exp (-p) ≤ 1 := by
    calc C₀ * Real.exp (-p) ≤ Real.exp p * Real.exp (-p) :=
          mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc C₀ * (Real.exp (-a * p) * Real.exp (-p)) = (C₀ * Real.exp (-p)) * Real.exp (-a * p) := by ring
    _ ≤ 1 * Real.exp (-a * p) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **The centred fixed-time estimate** (`TrjFarStmt`-type, the centred part `F3`): with confidence `a`
(constant `1`), for all large `N` and `t ∈ [0,T]`, on a good set of configurations
`∑_i ‖∑_{j≠i} q K_D(x_i - x_j) - E_t(x_i)‖ ≤ C N D`, `D = N^(-1/3)`, `q = 1/N`. -/
theorem trf_centred (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → ChaosF.Phase → ℝ, BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (ChaosF.Config N), ChaosF.SampleGood a 1 (ChaosF.productLaw f t N) G ∧
        ∀ Z ∈ G, ∑ i : Fin N,
          ‖∑ j ∈ univ.erase i, ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E f t (Z i).1‖
            ≤ C * N * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨Cm, hCm, hmf⟩ := trf_mean_field T pad Cf cf
  obtain ⟨C₀, Ck, hCk, N₁, hkey⟩ := trf_key T pad Cf cf a ha
  obtain ⟨N₂, habs⟩ := trf_absorb C₀
  refine ⟨Ck + Cm + 1, by positivity, max (max N₁ N₂) 2, fun f hf N hN hN2 t ht => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hN)
  have hN3 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hN)
  have hN1' : 1 ≤ N := by omega
  obtain ⟨G, hG, hsum⟩ := hkey f hf N hN1 hN2 t ht
  refine ⟨G, trf_sampleGood_absorb a C₀ _ G hG (habs N hN3), ?_⟩
  intro Z hZ
  have hbd : ∀ i : Fin N,
      ‖∑ j ∈ univ.erase i, ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E f t (Z i).1‖
        ≤ ‖∑ j ∈ univ.erase i, trfPhi f t N (Z i) (Z j)‖ + (Cm + 1) * trfD N := by
    intro i
    rw [trf_row_split hN1' f t Z i]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sub_le _ _).trans ?_
    have h1 := hmf f hf N hN1' t ht (Z i).1
    have hq0 : 0 ≤ ChaosF.charge N := by unfold ChaosF.charge; positivity
    have h2 : ‖ChaosF.charge N • trfM f t N (Z i).1‖ ≤ trfD N := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0]
      calc ChaosF.charge N * ‖trfM f t N (Z i).1‖
          ≤ ChaosF.charge N * (trfD N ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (trf_mass_le T pad Cf cf f hf ht hN1' _) hq0
        _ = trfD N := trf_charge_mul hN1'
    rw [add_mul, one_mul]
    linarith
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ∑ i : Fin N,
        ‖∑ j ∈ univ.erase i, ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E f t (Z i).1‖
      ≤ ∑ i : Fin N, (‖∑ j ∈ univ.erase i, trfPhi f t N (Z i) (Z j)‖ + (Cm + 1) * trfD N) :=
        sum_le_sum fun i _ => hbd i
    _ = (∑ i : Fin N, ‖∑ j ∈ univ.erase i, trfPhi f t N (Z i) (Z j)‖) + N * ((Cm + 1) * trfD N) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Ck * N * trfD N + N * ((Cm + 1) * trfD N) := by linarith [hsum Z hZ]
    _ = (Ck + Cm + 1) * N * trfD N := by ring

end ChaosF.Proofs
