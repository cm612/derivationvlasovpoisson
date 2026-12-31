module

public import RieszChaos.ProofsB.CutTransport.GfinS4

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-- Item 6 of PART S, the target `m5_m6_good_bound` for a symbol trial with fixed `n`.

Extra hypotheses (each is an output of another job, stated in the form it takes there):
* `hgate` : nonnegativity of the gate `goodIndRow * (1 - cutEta * cutSwitch)`
  (`cutEta`, `cutSwitch` take values in `[0,1]` for `u ≥ 0`; not yet formalised);
* `hM3` : the generalised `gfm_good_bound` (Part M, item 3 with GStar as in M1-M3)
  for a symbol family with the bound `C N^ε` on value and Lipschitz constant;
* `hOff` : the off-ball bound (items 2-5 of Part S: crude bound of `cut_LT`,
  path goodness giving the event `‖predicted path‖ ≥ N^δ`, and the Hölder/probability
  step of `cut_badPart_starBound_of_crude_trial`, with the event replaced);
* `hInt` : the integrability fields of the split (m3-type for `D.a` and for the cut
  symbol, and for the off-ball integrand). -/
theorem gfs_good_bound_symbol (D : CutTrial) (n : ℕ) (K : ℕ → ℝ) (hK : SubpolyBound K)
    (Aph : ℝ → Phase → Pos) (hA : UniformPolynomialSymbolBounds D.T Aph)
    (hDa : ∀ N : ℕ, D.a N = Aph)
    (hgate : ∀ (s : ℝ) (N : ℕ), ∀ u ∈ Icc (0 : ℝ) (signH D.row N), ∀ (i j : Fin N)
      (Z : Config N), 0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z))
    (hM3 : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
        ContDiff ℝ (1 : ℕ∞) (gfsSlice Aph δ N t) ∧
        (∀ z, ‖gfsSlice Aph δ N t z‖ ≤ C * (N : ℝ) ^ (η / 2)) ∧
        (∀ z w, ‖gfsSlice Aph δ N t z - gfsSlice Aph δ N t w‖ ≤
          C * (N : ℝ) ^ (η / 2) * phaseDist z w)) →
      ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          gfsGoodWith D (gfsSlice Aph δ) n s N ≤
            c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N + cutTinyPart D n s N)
    (hOff : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ,
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        gfsOffPart D ((N : ℝ) ^ δ) D.a n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N)
    (hInt : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, 1 ≤ N →
      ∀ i j : Fin N, i < j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsGoodIntegrand D (gfsSlice Aph δ N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      (∀ u ∈ Icc (0 : ℝ) (signH D.row N), Integrable (fun Z : Config N =>
          gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z) (productLaw (D.F N) s N)) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsGoodIntegrand D (gfsSlice Aph δ N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          gfsOffIntegrand D ((N : ℝ) ^ δ) (D.a N) n s i j u Z ∂(productLaw (D.F N) s N)) volume 0
          (signH D.row N)) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N + cutTinyPart D n s N := by
  intro η hη
  -- the bound exponent is `η / 2 < η`, so the good part of the cut symbol is `≤ N^η`
  obtain ⟨δ, hδ, C, hC, hbd⟩ := gfs_cut_bdd_lip hA (half_pos hη)
  have hbdS : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (1 : ℕ∞) (gfsSlice Aph δ N t) ∧
      (∀ z, ‖gfsSlice Aph δ N t z‖ ≤ C' * (N : ℝ) ^ (η / 2)) ∧
      (∀ z w, ‖gfsSlice Aph δ N t z - gfsSlice Aph δ N t w‖ ≤
        C' * (N : ℝ) ^ (η / 2) * phaseDist z w) := by
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro t ht
    exact hbd N hN t ht
  obtain ⟨c1, hc1, k1, hG⟩ := hM3 δ hδ η hη hbdS
  obtain ⟨c2, hc2, k2, hO⟩ := hOff δ hδ η hη
  have hI := hInt δ hδ
  refine ⟨c1 + c2, add_nonneg hc1 hc2, k1 + k2, ?_⟩
  filter_upwards [hG, hO, hI, eventually_ge_atTop 1] with N hGN hON hIN hN1
  intro s hs
  have hN1' : (1 : ℕ) ≤ N := hN1
  have hR : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos (by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1')) δ
  have hsplit := gfs_good_le_sum D hR n s hN1' (gfsSlice Aph δ)
    (fun t w hw => by
      rw [hDa N, gfsSlice]
      exact (gfs_slice_eq_on_ball hR t w hw).symm)
    (fun u hu i j Z => hgate s N u hu i j Z)
    (fun i j hij => hIN s hs hN1 i j hij)
  have hG' := hGN s hs
  have hO' := hON s hs
  have hX1 : (1 : ℝ) ≤ K N + 1 := by linarith [hK.nonneg N]
  have hTB : 0 ≤ transcostBound D.row N := transcostBound_nonneg D.row D.hrow hN1'
  have hNη : (0 : ℝ) ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) η
  have hpow1 : (K N + 1) ^ k1 ≤ (K N + 1) ^ (k1 + k2) :=
    pow_le_pow_right₀ hX1 (Nat.le_add_right _ _)
  have hpow2 : (K N + 1) ^ k2 ≤ (K N + 1) ^ (k1 + k2) :=
    pow_le_pow_right₀ hX1 (Nat.le_add_left _ _)
  have hnn1 : 0 ≤ c1 * (N : ℝ) ^ η * transcostBound D.row N :=
    mul_nonneg (mul_nonneg hc1 hNη) hTB
  have hnn2 : 0 ≤ c2 * (N : ℝ) ^ η * transcostBound D.row N :=
    mul_nonneg (mul_nonneg hc2 hNη) hTB
  have e1 : c1 * (K N + 1) ^ k1 * (N : ℝ) ^ η * transcostBound D.row N ≤
      c1 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N := by
    calc c1 * (K N + 1) ^ k1 * (N : ℝ) ^ η * transcostBound D.row N
        = (c1 * (N : ℝ) ^ η * transcostBound D.row N) * (K N + 1) ^ k1 := by ring
      _ ≤ (c1 * (N : ℝ) ^ η * transcostBound D.row N) * (K N + 1) ^ (k1 + k2) :=
          mul_le_mul_of_nonneg_left hpow1 hnn1
      _ = c1 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N := by ring
  have e2 : c2 * (K N + 1) ^ k2 * (N : ℝ) ^ η * transcostBound D.row N ≤
      c2 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N := by
    calc c2 * (K N + 1) ^ k2 * (N : ℝ) ^ η * transcostBound D.row N
        = (c2 * (N : ℝ) ^ η * transcostBound D.row N) * (K N + 1) ^ k2 := by ring
      _ ≤ (c2 * (N : ℝ) ^ η * transcostBound D.row N) * (K N + 1) ^ (k1 + k2) :=
          mul_le_mul_of_nonneg_left hpow2 hnn2
      _ = c2 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N := by ring
  have hsum : (c1 + c2) * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N =
      c1 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N +
        c2 * (K N + 1) ^ (k1 + k2) * (N : ℝ) ^ η * transcostBound D.row N := by ring
  rw [hsum]
  linarith [hsplit, hG', hO', e1, e2]

end RieszChaos.ProofsB.GfsSplit
