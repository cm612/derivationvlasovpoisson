module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.ExtInst
public import ChaosF.Section7.Proofs.OutFarScales

/-! # The instantaneous centred far force in an outer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set Filter Classical

/-- One population threshold suffices for the logarithm in the row test and for the
uniform separation between the core and exterior cutoffs. -/
private lemma out_far_threshold :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Real.log (6 * (N : ℝ)) ≤ likelihoodScale N ∧
      ∀ β : ℝ, BetaRange β → coreRadius β N ≤ scD N / 16 := by
  let s : ℝ := (100315 * eta) / 2
  have hs : 0 < s := by norm_num [s, eta]
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hpow.eventually_ge_atTop (max 16 (6 ^ s / s)))
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have h16 : 16 ≤ (N : ℝ) ^ s := (le_max_left _ _).trans (hN₀ N hN)
  have hlogFactor : 6 ^ s / s ≤ (N : ℝ) ^ s :=
    (le_max_right _ _).trans (hN₀ N hN)
  constructor
  · calc
      Real.log (6 * (N : ℝ)) ≤ (6 * (N : ℝ)) ^ s / s :=
        Real.log_le_rpow_div (by positivity) hs
      _ = (6 ^ s / s) * (N : ℝ) ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hNpos.le]
        ring
      _ ≤ (N : ℝ) ^ s * (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hlogFactor (Real.rpow_nonneg hNpos.le _)
      _ = likelihoodScale N := by
        rw [← Real.rpow_add hNpos, likelihoodScale]
        congr 1
        dsimp [s]
        ring
  · intro β hβ
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16), coreRadius, scD]
    calc
      (N : ℝ) ^ (-β) * 16 ≤ (N : ℝ) ^ (-β) * (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-β + s) := (Real.rpow_add hNpos _ _).symm
      _ ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hβlower := hβ.1
        norm_num [s, eta]
        linarith

/-- With all sources present, the (N-1) subtractions add up to one mean field. -/
private lemma out_univ_row {N : ℕ} (hN : 2 ≤ N) (K : Pos → Pos)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    outRow K f t Z Finset.univ i =
      (∑ k ∈ Finset.univ.erase i, charge N • K ((Z i).1 - (Z k).1)) -
        ChaosF.E f t (Z i).1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hne : (N : ℝ) - 1 ≠ 0 := by linarith
  rw [outRow, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The centred force above (r₀ = D p^{1/3}) at a fixed time, for all labels. -/
theorem out_far_centred_row (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G, ∀ i,
          let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
          ‖∑ k ∈ Finset.univ.erase i, charge N •
              outForce χ E.ζ (E.ε N) r₀ ((Z i).1 - (Z k).1) -
                ChaosF.E E.f t (Z i).1‖ ≤ C * r₀ := by
  let C := max (xt_rowC Cf cf a 1) 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := out_far_threshold
  refine ⟨C, hC, N₀, ?_⟩
  intro E hE hT N hN hN2 t ht
  let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow hN1 (by norm_num [eta])
  have hD : scD N ≤ r₀ := by
    apply le_mul_of_one_le_right
    · exact Real.rpow_nonneg (by positivity) _
    · exact Real.one_le_rpow hp1 (by norm_num)
  obtain ⟨hε, hεr, hr1, _⟩ := out_radius hE.beta hN2
  have hr : 0 < r₀ := hε.trans_le hεr
  obtain ⟨hlog, hεD⟩ := hN₀ N hN hN2
  have hε16 : E.ε N ≤ r₀ / 16 :=
    (hεD _ hE.beta).trans (div_le_div_of_nonneg_right hD (by norm_num))
  have ht' : t ∈ paddedWindow E.T pad := by
    rw [hT]
    exact ⟨by linarith [ht.1, hE.data.pad_pos], by linarith [ht.2, hE.data.pad_pos]⟩
  have hdpq : r₀ ^ 3 ≤ likelihoodScale N * charge N := by
    change (scD N * likelihoodScale N ^ (1 / 3 : ℝ)) ^ 3 ≤ _
    rw [out_cube hN2, mul_comm]
  obtain ⟨G, hG, hGrows⟩ := xt_row_final hE.data ht' hχ hE.cut hε hε16 hr hr1 hN2
    (a := a) (L := 1) ha.le zero_le_one hp1 hdpq (by simpa only [one_mul] using hlog)
    Finset.univ
  refine ⟨G, hG, ?_⟩
  intro Z hZ i
  have hrow := hGrows Z hZ i
  have hscale : likelihoodScale N * charge N / r₀ ^ 2 = r₀ := (out_bernstein hN2).1
  rw [out_univ_row hN2, hscale] at hrow
  exact hrow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)

end ChaosF.Proofs
