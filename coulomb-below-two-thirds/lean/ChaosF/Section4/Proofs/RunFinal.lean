module

public import ChaosF.Section4.Proofs.RunA
public import ChaosF.Section4.Proofs.RunBlock
public import ChaosF.Section4.Proofs.RunForce
public import ChaosF.Section4.Proofs.RunPhys
public import ChaosF.Section4.Proofs.TestedAnd

/-! # Part F, Section 3 on all blocks: assembly of `run_exists_of` from the pieces -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

/-- Monotonicity of `Tested` in the statement, along solutions and observation times. -/
theorem run_tested_mono {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ} {Q Q' : (ℝ → Config N) → ℝ → Prop}
    (h : Tested (N := N) E a mt Q) (himp : ∀ Z te, te ∈ obsMesh E.T N → E.Solution Z → Q Z te → Q' Z te) :
    Tested (N := N) E a mt Q' := by
  obtain ⟨𝒯, G, h1, h2, h3⟩ := h
  exact ⟨𝒯, G, h1, h2, fun te hte Z hZ hG => himp Z te hte hZ (h3 te hte Z hZ hG)⟩

theorem run_one_le_likelihood {N : ℕ} (hN : 2 ≤ N) : 1 ≤ likelihoodScale N :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])

/-- The assembly: the statement of `run_exists`, from `hBC` (the hypothesis of `run_exists_of`) and the pieces. -/
theorem run_exists_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf a : ℝ) (ha : 0 < a)
    (hBC : ∀ m₀ m₁ : ℕ, BlockConclusion ζ T pad Cf cf m₀ m₁) :
    ∃ r : RunConst, r.Pos ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∃ R : Run N, R.Valid E Z te pad Cf cf r := by
  classical
  -- 1. force constants, reference-group constant, and the block constant `m` of `block_conclusion`
  obtain ⟨m₁, CR₁, mtF, N₀F, hF⟩ := run_force_piece_pf T pad Cf cf (a + 1) (by linarith)
  obtain ⟨m₀, hG⟩ := groups_tests_proof T pad Cf cf (a + 2) (by linarith)
  obtain ⟨m, hm⟩ := hBC m₀ m₁
  -- 2. the forest constant for `(m, m₀)`, the width constant `K`, and the counting constants
  obtain ⟨γ₀, hγ₀, hFr⟩ := forest_counts_proof T pad Cf cf m m₀
  obtain ⟨K, hK0, hKreg⟩ := exists_regK T pad Cf cf
  obtain ⟨γ, hγ, hγ4, hγγ₀⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 4 ∧ γ ≤ γ₀ :=
    ⟨min γ₀ 4, lt_min hγ₀ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨Kk₀, C₀, hP2⟩ := run_block_piece T pad Cf cf a ha m₀ m K γ γ₀ hK0 hγ hγ4 hγγ₀ hG hFr
  obtain ⟨Kk, hKk1, hKkK⟩ : ∃ Kk : ℝ, 1 ≤ Kk ∧ Kk₀ ≤ Kk := ⟨max 1 Kk₀, le_max_left _ _, le_max_right _ _⟩
  have hKk0 : 0 < Kk := by linarith
  obtain ⟨CR, hCR1, hCRK, hCRC, hCRF⟩ : ∃ CR : ℝ, 1 ≤ CR ∧ Kk ≤ CR ∧ C₀ Kk ≤ CR ∧ CR₁ ≤ CR :=
    ⟨max (max 1 CR₁) (max Kk (C₀ Kk)), le_trans (le_max_left 1 CR₁) (le_max_left _ _),
      le_trans (le_max_left Kk (C₀ Kk)) (le_max_right _ _), le_trans (le_max_right Kk (C₀ Kk)) (le_max_right _ _),
      le_trans (le_max_right 1 CR₁) (le_max_left _ _)⟩
  have hCRpos : 0 < CR := by linarith
  -- 3. the sample constants of `block_conclusion` and the regular constants
  obtain ⟨Ks, c₁, Λ₀, hKs, hc₁, hΛ, 𝒦, h𝒦, 𝒵, h𝒵, hcons⟩ := hm K CR hKreg hCR1
  obtain ⟨Cs₀, hCs⟩ := hP2 Kk CR hKkK hKk0 hCRK hCRC hCR1 Ks c₁ Λ₀ hKs hc₁ hΛ 𝒦 𝒵 h𝒦 h𝒵
  obtain ⟨Cs, hCs1, hCs0⟩ : ∃ Cs : ℝ, Cs₀ ≤ Cs ∧ 0 < Cs := ⟨max Cs₀ 1, le_max_left _ _, lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  obtain ⟨mtB, N₀B, hB⟩ := hCs Cs hCs1 hCs0
  obtain ⟨c, hc, N₀c, hconc⟩ := hcons Cs γ hCs0 hγ hγ4
  obtain ⟨Npad, hpad⟩ := run_tf_pad_pf T pad Cf cf
  obtain ⟨Nph, hph⟩ := run_physical_piece_pf T pad Cf cf
  obtain ⟨Creg, creg, hCreg, hcreg, mreg, Nreg, hreg⟩ := hKreg m₀ m₁ CR hCRpos
  refine ⟨⟨m₀, m₁, max mreg m, K, CR, Creg, min creg c⟩, ?_, max mtF mtB + 1,
    max (max (max N₀F N₀B) (max N₀c Nreg)) (max (max Npad Nph) 2), ?_⟩
  · show 1 ≤ CR ∧ 0 < K ∧ 0 < Creg ∧ 0 < min creg c
    exact ⟨hCR1, hK0, hCreg, lt_min hcreg hc⟩
  intro E hE hζE hTE N hN hN2
  have hdata : ChaosData T pad Cf cf E.f := by rw [← hTE]; exact hE.data
  have hT1 := hF E hE hTE N (by omega) hN2
  have hT2 := hB E hE hTE N (by omega) hN2
  have hT := tested_and_proof hN2 (a := a) (by linarith) hT1 hT2 (run_one_le_likelihood hN2)
  refine run_tested_mono hT ?_
  rintro Z te hte hZ ⟨hQF, hQB⟩
  have hteT : te ≤ E.T := by
    obtain ⟨j, hj⟩ := hte
    rw [hj]
    exact min_le_left _ _
  have hteT' : te ≤ T := hteT.trans_eq hTE
  have hp : 0 < likelihoodScale N := by
    unfold likelihoodScale; positivity
  -- 4. the omitted sets, the histories, and the block conclusions
  choose! O hO using hQB
  have hHex : ∀ l : ℕ, ∃ H : Entries N, l < nSteps (blockLen E.T N) te →
      H.IsHistory (blk E Z te (Kk * likelihoodScale N) m₀ (O l) l) := by
    intro l
    by_cases hl : l < nSteps (blockLen E.T N) te
    · have hgc := (hO l hl).1
      obtain ⟨H, hH⟩ := exists_history_proof hN2 (blk E Z te (Kk * likelihoodScale N) m₀ (O l) l)
        (hph E hE hTE N (by omega) hN2 Z hZ te hteT' l hl _ m₀ (O l) hgc) (hpad E hE hTE N (by omega) hN2 Z te _ m₀ (O l) l)
        (mul_pos hKk0 hp)
      exact ⟨H, fun _ => hH⟩
    · exact ⟨⟨0, fun _ => ⟨0, by omega⟩, fun _ => 0⟩, fun h => absurd h hl⟩
  choose H hH using hHex
  refine ⟨⟨Kk * likelihoodScale N, m₀, O, H⟩, ?_⟩
  unfold Run.Valid
  intro l hl
  obtain ⟨hgc, hcard, href, hsamp⟩ := hO l hl
  have hbox := (hQF l hl (Kk * likelihoodScale N) m₀ (O l)).1
  have hforce := (hQF l hl (Kk * likelihoodScale N) m₀ (O l)).2 CR hCRF
  have hphys := hph E hE hTE N (by omega) hN2 Z hZ te hteT' l hl _ m₀ (O l) hgc
  have hready : Block.Ready T pad Cf cf m₀ m₁ K CR E.f (blk E Z te (Kk * likelihoodScale N) m₀ (O l) l) :=
    { data := hdata
      physical := hphys
      m₀_eq := rfl
      k_low := le_mul_of_one_le_left hp.le hKk1
      k_up := mul_le_mul_of_nonneg_right hCRK hp.le
      ref := href
      box := hbox
      force := hforce
      reg := hKreg }
  have hreadyE : Block.Ready E.T pad Cf cf m₀ m₁ K CR E.f (blk E Z te (Kk * likelihoodScale N) m₀ (O l) l) := by
    rw [hTE]; exact hready
  have hcardD := hconc E.f N (by omega) hN2 _ hζE hready hsamp hcard
  have hHl := hH l hl
  obtain ⟨hcardU, hY⟩ := hcardD _ hHl
  have hRB := hreg E.f hdata N (by omega) hN2 _ hphys rfl hready.k_low hready.k_up hready.ref hready.force _ hHl
  refine ⟨hreadyE, hHl, hcardU, ?_, ?_⟩
  · have e1 := scBigH_eq N
    rw [e1.1, e1.2]
    have hmono : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-(min creg c)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith [min_le_right creg c])
    have hk0 : 0 ≤ Kk * likelihoodScale N := (mul_pos hKk0 hp).le
    have hmin0 : 0 ≤ min (sc eH N) (sc eds N) :=
      le_min (by unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) (by unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact le_trans hY (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hk0) hmin0)
  · exact run_regular_mono_pf _ _ E.f Creg creg (min creg c) mreg (max mreg m) hN2 hCreg.le hHl
      (min_le_left _ _) (le_max_left _ _) hRB

end ChaosF.Proofs

end
