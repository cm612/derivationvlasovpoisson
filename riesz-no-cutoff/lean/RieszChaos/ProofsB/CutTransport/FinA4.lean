module

public import RieszChaos.ProofsB.CutTransport.FinA3
public import RieszChaos.ProofsB.CutBIII.SymbolGrowth
public import RieszChaos.ProofsB.Cut.MixGrowth

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinA

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.GfsSplit

/-- The symbol of a trial satisfies `SD`: the growth structure from the regime, and the
joint continuity of the clamped symbol from `m1_cut_triple_symbol_continuous`. -/
theorem fia_sd_trial (D : CutTrial) : FiaSD D D.a :=
  ⟨CutBIII.cutSymbolGrowth_nonempty D, fun N hN => CutM1.m1_cut_triple_symbol_continuous D N hN⟩

/-- Item A3 (general family): the good-part bound for `gfsGoodWith D a` from the starred
bound for the rescaled symbols `N^{-η/2} • a N`. -/
theorem fia_good_bound (D : CutTrial) (n : ℕ) (K : ℕ → ℝ) (a : ℕ → ℝ → Phase → Pos)
    (hSD : FiaSD D a)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T,
        ContDiff ℝ 1 (a N t) ∧ (∀ z : Phase, ‖a N t z‖ ≤ C * (N : ℝ) ^ ε) ∧
        (∀ z w : Phase, ‖a N t z - a N t w‖ ≤ C * (N : ℝ) ^ ε * phaseDist z w))
    (hstar : ∀ symA : ℕ → ℝ → Phase → Pos, FiaSD D symA →
      GLT symA D.α D.T D.g D.χ D.row D.flow n →
        GStar D.F symA D.α D.T D.g D.χ D.row D.flow n) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        gfsGoodWith D a n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  intro η hη
  have hε : 0 < η / 2 := by positivity
  obtain ⟨C, hC0, hCev⟩ := hb (η / 2) hε
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ, c = fun N : ℕ => (N : ℝ) ^ (-(η / 2)) := ⟨_, rfl⟩
  have hc : ∀ N, 0 ≤ c N := fun N => by
    rw [hcdef]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hc1 : ∀ N : ℕ, 1 ≤ N → c N ≤ 1 := by
    intro N hN
    rw [hcdef]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hcN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (η / 2) * c N = 1 := by
    intro N hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    simp only [hcdef]
    rw [Real.rpow_neg hNpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hNpos _).ne']
  let symA : ℕ → ℝ → Phase → Pos := fun N t z => c N • a N t z
  have hsym : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 1 (symA N t) ∧ (∀ z : Phase, ‖symA N t z‖ ≤ C') ∧
      (∀ z w : Phase, ‖symA N t z - symA N t w‖ ≤ C' * phaseDist z w) := by
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hCev, eventually_ge_atTop 1] with N hN hN1
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hN t ht
    have hcN1 := hcN N hN1
    refine ⟨h1.const_smul (c N), fun z => ?_, fun z w => ?_⟩
    · show ‖c N • a N t z‖ ≤ C
      rw [norm_smul, Real.norm_of_nonneg (hc N)]
      calc c N * ‖a N t z‖ ≤ c N * (C * (N : ℝ) ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left (h2 z) (hc N)
        _ = C * ((N : ℝ) ^ (η / 2) * c N) := by ring
        _ = C := by rw [hcN1, mul_one]
    · show ‖c N • a N t z - c N • a N t w‖ ≤ C * phaseDist z w
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc N)]
      calc c N * ‖a N t z - a N t w‖ ≤ c N * (C * (N : ℝ) ^ (η / 2) * phaseDist z w) :=
            mul_le_mul_of_nonneg_left (h3 z w) (hc N)
        _ = C * ((N : ℝ) ^ (η / 2) * c N) * phaseDist z w := by ring
        _ = C * phaseDist z w := by rw [hcN1, mul_one]
  have hGLT : GLT symA D.α D.T D.g D.χ D.row D.flow n :=
    gfm_GLT_of_boundedLipschitz symA D.α D.T D.g D.χ D.row D.flow n
      D.hχ D.hrow D.hα D.hd hsym
  have hSDsym : FiaSD D symA := by
    obtain ⟨hG⟩ := hSD.growth
    refine ⟨⟨?_⟩, fun N hN => (hSD.cont N hN).const_smul (c N)⟩
    refine { exp := hG.exp, differentiable := ?_, bound := ?_ }
    · intro N hN t ht
      exact (hG.differentiable N hN t ht).const_smul (c N)
    · obtain ⟨Ca, Ka, hCa0, hEv⟩ := hG.bound
      refine ⟨Ca, Ka, hCa0, ?_⟩
      filter_upwards [hEv, eventually_ge_atTop 1] with N hEN hN1
      intro t ht z
      obtain ⟨h1, h2⟩ := hEN t ht z
      have hcN0 := hc N
      have hcN1 := hc1 N hN1
      have hdiff : DifferentiableAt ℝ (a N t) z :=
        (hG.differentiable N hN1 t ht).differentiableAt
      constructor
      · show ‖c N • a N t z‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg hcN0]
        calc c N * ‖a N t z‖ ≤ 1 * ‖a N t z‖ :=
              mul_le_mul_of_nonneg_right hcN1 (norm_nonneg _)
          _ = ‖a N t z‖ := one_mul _
          _ ≤ _ := h1
      · show ‖fderiv ℝ (fun y => c N • a N t y) z‖ ≤ _
        have hfd : fderiv ℝ (fun y => c N • a N t y) z = c N • fderiv ℝ (a N t) z :=
          fderiv_const_smul hdiff (c N)
        rw [hfd, norm_smul, Real.norm_of_nonneg hcN0]
        calc c N * ‖fderiv ℝ (a N t) z‖ ≤ 1 * ‖fderiv ℝ (a N t) z‖ :=
              mul_le_mul_of_nonneg_right hcN1 (norm_nonneg _)
          _ = ‖fderiv ℝ (a N t) z‖ := one_mul _
          _ ≤ _ := h2
  obtain ⟨Ctot, hCtot0, hS⟩ := hstar symA hSDsym hGLT (η / 2) hε
  refine ⟨Ctot, hCtot0, 0, ?_⟩
  filter_upwards [hS, eventually_ge_atTop 1] with N hSN hN1
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hTB : 0 ≤ transcostBound D.row N := transcostBound_nonneg D.row D.hrow hN1
  have hid : m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N =
      c N * gfsGoodWith D a n s N :=
    gfm_m7sc_smul D.F a c hc D.α D.T D.g D.χ D.row D.flow n s N
  have hX : gfsGoodWith D a n s N =
      (N : ℝ) ^ (η / 2) * m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row D.flow n s N := by
    have hcN1 := hcN N hN1
    rw [hid]
    linear_combination (-(gfsGoodWith D a n s N)) * hcN1
  have hY := hSN s hs
  rw [Real.norm_of_nonneg hTB] at hY
  have hpowsq : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hmain : gfsGoodWith D a n s N ≤ Ctot * (N : ℝ) ^ η * transcostBound D.row N := by
    calc gfsGoodWith D a n s N
        = (N : ℝ) ^ (η / 2) * m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row
            D.flow n s N := hX
      _ ≤ (N : ℝ) ^ (η / 2) * ‖m7sc_scoreGoodPartRow_gen D.F symA D.α D.T D.g D.χ D.row
            D.flow n s N‖ :=
          mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity)
      _ ≤ (N : ℝ) ^ (η / 2) * (Ctot * (N : ℝ) ^ (η / 2) * transcostBound D.row N) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ = Ctot * (N : ℝ) ^ η * transcostBound D.row N := by rw [← hpowsq]; ring
  have htiny := gfm_cutTinyPart_nonneg D n s hN1
  simp only [pow_zero, mul_one]
  linarith

/-- Item A3 (mixture case): the good-part bound for the mixture trial, with the starred
bound assumed for every symbol with `SD` and `GLT`. -/
theorem fia_good_bound_mixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (K : ℕ → ℝ) (n : ℕ)
    (hstar : ∀ symA : ℕ → ℝ → Phase → Pos, FiaSD D symA →
      GLT symA D.α D.T D.g D.χ D.row D.flow n →
        GStar D.F symA D.α D.T D.g D.χ D.row D.flow n) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        gfsGoodWith D D.a n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  refine fia_good_bound D n K D.a (fia_sd_trial D) ?_ hstar
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := cut_mix_score_phase_growth D hm ha hε
  obtain ⟨A, hA0, hD⟩ := cut_mix_density_ratios D hm (by norm_num : (0 : ℝ) < 1)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, hD, eventually_ge_atTop (1 : ℕ)] with N hN hDN hN1
  intro t ht
  refine ⟨?_, (hN t ht).1, (hN t ht).2⟩
  rcases ha with ha | ⟨_, ha⟩
  · obtain ⟨hC2, hpos, -, -⟩ := hDN t ht
    rw [ha N]
    exact gfm_velocityScore_contDiff (D.F N) t hC2 hpos
  · obtain ⟨_, _, h⟩ := ha.jets 1 one_pos
    exact (h N hN1 t ht).1

end RieszChaos.ProofsB.FinA
