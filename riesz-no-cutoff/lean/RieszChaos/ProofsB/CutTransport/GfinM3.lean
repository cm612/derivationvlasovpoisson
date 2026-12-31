module

public import RieszChaos.ProofsB.CutTransport.GfinM2
public import RieszChaos.ProofsB.CutAssembly.CutTransportDefs
public import RieszChaos.ProofsB.S11Main02

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.CutAssembly

/-- The tiny part is nonnegative: its integrand is a product of nonnegative factors. -/
theorem gfm_cutTinyPart_nonneg (D : CutTrial) (n : ℕ) (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ cutTinyPart D n s N := by
  unfold cutTinyPart
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine Finset.sum_nonneg fun j _ => ?_
  have hH : 0 ≤ signH D.row N := by
    unfold signH
    exact (lengthScale_pos _ hN).le
  refine intervalIntegral.integral_nonneg hH fun u hu => ?_
  refine MeasureTheory.integral_nonneg fun Z => ?_
  have hgood : 0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z := by
    unfold goodIndRow
    split_ifs <;> norm_num
  exact mul_nonneg hgood
    (mul_nonneg (derivFactor_nonneg hN hu.1 _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))))

/-- Item M3: the good-part bound from the starred bound for the rescaled symbol
`N^{-η/2} • D.a N`, for every trial `D` whose symbol is eventually `N^ε`-bounded and
`N^ε`-Lipschitz in `C¹`. -/
theorem gfm_good_bound (D : CutTrial) (n : ℕ) (K : ℕ → ℝ)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T,
        ContDiff ℝ 1 (D.a N t) ∧ (∀ z : Phase, ‖D.a N t z‖ ≤ C * (N : ℝ) ^ ε) ∧
        (∀ z w : Phase, ‖D.a N t z - D.a N t w‖ ≤ C * (N : ℝ) ^ ε * phaseDist z w))
    (hstar : ∀ symA : ℕ → ℝ → Phase → Pos,
      GLT symA D.α D.T D.g D.χ D.row D.flow n →
        GStar D.F symA D.α D.T D.g D.χ D.row D.flow n) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  intro η hη
  have hε : 0 < η / 2 := by positivity
  obtain ⟨C, hC0, hCev⟩ := hb (η / 2) hε
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun N : ℕ => (N : ℝ) ^ (-(η / 2)) := ⟨_, rfl⟩
  have hc : ∀ N, 0 ≤ c N := fun N => by
    rw [hcdef]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hcN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (η / 2) * c N = 1 := by
    intro N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    simp only [hcdef]
    rw [Real.rpow_neg hNpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hNpos _).ne']
  let symA : ℕ → ℝ → Phase → Pos := fun N t z => c N • D.a N t z
  have hsym : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 1 (symA N t) ∧ (∀ z : Phase, ‖symA N t z‖ ≤ C') ∧
      (∀ z w : Phase, ‖symA N t z - symA N t w‖ ≤ C' * phaseDist z w) := by
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hCev, eventually_ge_atTop 1] with N hN hN1
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hN t ht
    have hcN1 := hcN N hN1
    refine ⟨h1.const_smul (c N), fun z => ?_, fun z w => ?_⟩
    · show ‖c N • D.a N t z‖ ≤ C
      rw [norm_smul, Real.norm_of_nonneg (hc N)]
      calc c N * ‖D.a N t z‖ ≤ c N * (C * (N : ℝ) ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left (h2 z) (hc N)
        _ = C * ((N : ℝ) ^ (η / 2) * c N) := by ring
        _ = C := by rw [hcN1, mul_one]
    · show ‖c N • D.a N t z - c N • D.a N t w‖ ≤ C * phaseDist z w
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc N)]
      calc c N * ‖D.a N t z - D.a N t w‖ ≤ c N * (C * (N : ℝ) ^ (η / 2) * phaseDist z w) :=
            mul_le_mul_of_nonneg_left (h3 z w) (hc N)
        _ = C * ((N : ℝ) ^ (η / 2) * c N) * phaseDist z w := by ring
        _ = C * phaseDist z w := by rw [hcN1, mul_one]
  have hGLT : GLT symA D.α D.T D.g D.χ D.row D.flow n :=
    gfm_GLT_of_boundedLipschitz symA D.α D.T D.g D.χ D.row D.flow n
      D.hχ D.hrow D.hα D.hd hsym
  obtain ⟨Ctot, hCtot0, hS⟩ := hstar symA hGLT (η / 2) hε
  refine ⟨Ctot, hCtot0, 0, ?_⟩
  filter_upwards [hS, eventually_ge_atTop 1] with N hSN hN1
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hTB : 0 ≤ transcostBound D.row N := transcostBound_nonneg D.row D.hrow hN1
  have hid : m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N =
      c N * cutGoodPart D n s N :=
    gfm_m7sc_smul D.F D.a c hc D.α D.T D.g D.χ D.row D.flow n s N
  have hX : cutGoodPart D n s N =
      (N : ℝ) ^ (η / 2) * m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N := by
    have hcN1 := hcN N hN1
    rw [hid]
    linear_combination (-(cutGoodPart D n s N)) * hcN1
  have hY := hSN s hs
  rw [Real.norm_of_nonneg hTB] at hY
  have hpowsq : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hmain : cutGoodPart D n s N ≤ Ctot * (N : ℝ) ^ η * transcostBound D.row N := by
    calc cutGoodPart D n s N
        = (N : ℝ) ^ (η / 2) * m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N := hX
      _ ≤ (N : ℝ) ^ (η / 2) * ‖m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N‖ :=
          mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)
      _ ≤ (N : ℝ) ^ (η / 2) * (Ctot * (N : ℝ) ^ (η / 2) * transcostBound D.row N) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = Ctot * (N : ℝ) ^ η * transcostBound D.row N := by rw [← hpowsq]; ring
  have htiny := gfm_cutTinyPart_nonneg D n s hN1
  simp only [pow_zero, mul_one]
  linarith

end RieszChaos.ProofsB.S11
