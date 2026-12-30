module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutGapPair
public import ChaosF.Section7.Proofs.OutGapCover
public import ChaosF.Section7.Proofs.OutGapCaps
public import ChaosF.Section4.Proofs.TestedAnd

/-! The product tests at the outer gap radius. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S7 Finset
open scoped ENNReal

theorem out_gap_tests : out_Input_gap_tests := by
  classical
  intro T pad Cf cf a ha
  obtain ⟨C₁, hC₁, N₁, hpair⟩ := out_gap_pair T pad Cf cf
  obtain ⟨C₂, hC₂, N₂, hcover⟩ := out_gap_cover (a + 1) C₁ (by linarith) hC₁ 1 2 (by decide)
  obtain ⟨C₃, hC₃, m, N₃, hcaps⟩ := out_gap_caps T pad Cf cf (a + 1) (by linarith)
  refine ⟨C₂ + C₃, by positivity, m + 2, max N₁ (max N₂ N₃), ?_⟩
  intro E hE hET N hN hN2 I hh hd ht b
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hN₂, hN₃⟩ := max_le_iff.mp ((le_max_right _ _).trans hN)
  obtain ⟨U, hU, hUprob, hweak⟩ := hpair E hE hET N hN₁ hN2 I hh hd ht b
  have htE : I.InTime E.T := hET.symm ▸ ht
  have hs := miss_padded hE htE (miss_from_mem htE b)
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  obtain ⟨hμ, hprod⟩ := dns_markLaw_facts hE.data.toDensData _ hs
  have : IsProbabilityMeasure μ := hμ
  have hL : 1 ≤ logScale N := st_logScale_one hN2
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hmean : (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => μ) U ≤
      ENNReal.ofReal (C₁ * logScale N ^ 1 * 1 * likelihoodScale N) := by
    refine (mul_le_mul_of_nonneg_left hUprob (show (0 : ℝ≥0∞) ≤ (N : ℝ≥0∞)^2 from bot_le)).trans_eq ?_
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)^2)]
    congr 1
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [pow_one, mul_one]
    field_simp
  obtain ⟨G₁, hG₁, hZ₁⟩ := hcover N hN₂ hN2 1 le_rfl μ U hU hmean
  have hG₁' : SampleGood (a+1) 1 (productLaw E.f (I.from' b) N) G₁ := hprod N ▸ hG₁
  obtain ⟨G₂, hG₂, hZ₂⟩ := hcaps E hE hET N hN₃ hN2 I hh hd ht b
  refine ⟨G₁ ∩ G₂, ⟨hG₁'.1.inter hG₂.1, ?_⟩, ?_⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hG₁'.2 hG₂.2).trans
      (by simpa only [one_mul] using confidence_two (a := a) le_rfl hp))
  intro Z hZ
  obtain ⟨D₁, hD₁, hcoverZ⟩ := hZ₁ Z hZ.1
  obtain ⟨D₂, hD₂, hrows⟩ := hZ₂ Z hZ.2
  let D := D₁ ∪ D₂
  have hmono (k : ℕ) (hk : k ≤ m + 2) : logScale N ^ k ≤ logScale N ^ (m + 2) :=
    pow_le_pow_right₀ hL hk
  have hcoef : C₃ * logScale N ^ m ≤ (C₂ + C₃) * logScale N ^ (m + 2) :=
    mul_le_mul (by linarith) (hmono m (by omega)) (by positivity) (by positivity)
  refine ⟨D, ?_, ?_, ?_⟩
  · calc
      _ ≤ (D₁.card : ℝ) + D₂.card := by exact_mod_cast card_union_le D₁ D₂
      _ ≤ (C₂ * logScale N ^ 2 * likelihoodScale N) + C₃ * logScale N ^ m * likelihoodScale N :=
        add_le_add (by simpa only [mul_one] using hD₁) hD₂
      _ ≤ _ := by
        refine (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono 2 (by omega)) hC₂.le) (by linarith))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono m (by omega)) hC₃.le) (by linarith))
          ).trans_eq (by ring)
  · intro i hi j hj hij y hy hpr
    apply le_of_not_gt
    intro hbad
    let M : Fin 2 → Fin N := ![i, j]
    have hM : Function.Injective M := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hij hab).elim
      · exact (hij hab.symm).elim
      · rfl
    obtain ⟨k, hk⟩ := hcoverZ M hM (hweak (Z ∘ M) y hy hpr hbad)
    fin_cases k
    · exact (mem_compl.mp hi) (mem_union_left _ hk)
    · exact (mem_compl.mp hj) (mem_union_left _ hk)
  · intro i hi
    have hsub : Dᶜ ⊆ D₂ᶜ := compl_subset_compl.mpr subset_union_right
    obtain ⟨hrow, hcol⟩ := hrows i (hsub hi)
    refine ⟨hrow.trans hcoef, ?_⟩
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hsub) (fun j _ _ => ?_)).trans (hcol.trans hcoef)
    refine le_min zero_le_one ?_
    have hh₀ := (miss_step_scales I hN2 (Or.inr (Or.inl ⟨hh, hd⟩))).1
    unfold Step.Bker
    exact mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg ht.order fun _ _ =>
      inv_nonneg.mpr (pow_nonneg (le_max_of_le_right (norm_nonneg _)) _))

end ChaosF.Proofs
