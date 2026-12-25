module

public import ChaosF.Section7.Proofs.OutSmallRow
public import ChaosF.Section7.Proofs.OutSmallDwell
public import ChaosF.Section4.Proofs.PointwiseExteriorSecant

/-! # Near exterior impulses and the two-cutoff force comparison -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S7

/-- Summing the capped-separation dwell estimates gives the near
exterior impulse bound at a member of a small pair. -/
theorem out_small_near (pad Cf cf Cl : ℝ) (hCl : 0 < Cl) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales →
      I.d = scd1 N → ∀ E : Env, E.Good pad Cf cf → I.InTime E.T →
      ∀ (b : Bool) (Z : Config N) (S : Finset (Fin N)),
        (∀ i ∈ S, ‖(Z i).2‖ ≤ 2 * logScale N ^ 2) →
        SmallTests E I b (Cl * logScale N ^ ml) S Z →
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → S7.Small E I b (Z i) (Z j) →
          (∑ k ∈ (S.erase i).filter (fun k => I.pr E b (Z i) (Z k) ≤ scDprime N),
            ∫ t in I.a..I.b,
              charge N / max I.d ‖(I.path E b t (Z i)).1 - (I.path E b t (Z k)).1‖ ^ 2) ≤
            C * logScale N ^ m *
              (charge N / (I.d * Uof E I b (Z i) (Z j)) + I.h * scD N) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun N _ _ I _ _ E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨C, hC, m, Nr, hrow⟩ := out_small_row pad Cf cf Cl hCl ml
  obtain ⟨Nd, hdwell⟩ := out_small_dwell pad Cf cf hCf
  refine ⟨32 * C, by positivity, m, max Nr Nd, ?_⟩
  intro N hN hN2 I hI hd E hE ht b Z S hspeed htest i hi j hj hij hsmall
  let A := (S.erase i).filter (fun k => I.pr E b (Z i) (Z k) ≤ scDprime N)
  let W := fun k =>
    charge N / (max I.d (I.pr E b (Z i) (Z k)) *
      max (max I.d (I.pr E b (Z i) (Z k)) / I.h) ‖(Z i).2 - (Z k).2‖)
  calc
    _ ≤ ∑ k ∈ A, 32 * W k := by
      apply sum_le_sum
      intro k hk
      exact hdwell N (by omega) hN2 I hI hd E hE ht b (Z i) (Z k)
        (hspeed i hi) (hspeed k (mem_of_mem_erase (mem_filter.mp hk).1))
    _ = 32 * ∑ k ∈ A, W k := (mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (hrow N (by omega) hN2 I hI hd E hE ht b Z S hspeed htest i hi j hj hij hsmall) (by norm_num)).trans_eq
        (by ring)

private lemma out_small_cutoff_compare (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hdr : d ≤ r)
    (y : Pos) :
    ‖outForce χ ζ ε d y - outForce χ ζ ε r y‖ ≤
      32 * (if ‖y‖ ≤ 2 * r then 1 / (max d ‖y‖) ^ 2 else 0) := by
  have hr := hd.trans_le hdr
  by_cases hnear : ‖y‖ ≤ 2 * r
  · rw [ite_eq_left hnear]
    by_cases hy : ‖y‖ ≤ d
    · rw [max_eq_left hy]
      have h1 := (xt_out_le hχ hζ hε hd y).2
      have h2 := (xt_out_le hχ hζ hε hr y).2.trans
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hdr _))
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · rw [max_eq_right (le_of_not_ge hy)]
      have h1 := (xt_out_le hχ hζ hε hd y).1
      have h2 := (xt_out_le hχ hζ hε hr y).1
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans
        (by rw [← one_div, ← two_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  · rw [ite_eq_right hnear]
    have hy : 2 * r < ‖y‖ := lt_of_not_ge hnear
    have hχd := hχ.outer (‖y‖ / (d / 4)) ((le_div_iff₀ (by positivity)).mpr (by linarith only [hdr, hy, hr]))
    have hχr := hχ.outer (‖y‖ / (r / 4)) ((le_div_iff₀ (by positivity)).mpr (by linarith only [hy, hr]))
    rw [xt_out_factor, xt_out_factor, hχd, hχr, sub_self, norm_zero, mul_zero]

/-- Compare a force on the physical pair at the smaller cutoff with
the force on the reference pair at a larger cutoff. -/
theorem out_small_secant (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ ε d r, 0 < ε → ε ≤ d / 4 → d ≤ r →
      ∀ x y : Pos, ‖x - y‖ ≤ d / 4 →
        ‖outForce χ ζ ε d x - outForce χ ζ ε r y‖ ≤
          C * ((if ‖y‖ ≤ 2 * r then 1 / (max d ‖y‖) ^ 2 else 0) + d / (max d ‖y‖) ^ 3) := by
  obtain ⟨C, hC, hsec⟩ := pointwise_exterior_secant hχ
  refine ⟨32 + C, by positivity, ?_⟩
  intro ζ hζ ε d r hε hed hdr x y hxy
  have hd : 0 < d := by linarith only [hε, hed]
  let w := max d ‖y‖
  let p := if ‖y‖ ≤ 2 * r then 1 / w ^ 2 else 0
  have hw : 0 < w := hd.trans_le (le_max_left _ _)
  have hp : 0 ≤ p := by dsimp [p]; split_ifs <;> positivity
  have hdist := hsec ζ hζ ε d hε hd hed x y hxy
  have hcut := out_small_cutoff_compare χ hχ ζ hζ hε hd hdr y
  have hs : ‖outForce χ ζ ε d x - outForce χ ζ ε d y‖ ≤ C * (d / w ^ 3) := by
    refine hdist.trans ?_
    change C * (w ^ 3)⁻¹ * ‖x - y‖ ≤ _
    calc
      _ ≤ C * (w ^ 3)⁻¹ * d := mul_le_mul_of_nonneg_left (by linarith only [hxy, hd]) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  change _ ≤ (32 + C) * (p + d / w ^ 3)
  calc
    _ ≤ ‖outForce χ ζ ε d x - outForce χ ζ ε d y‖ +
        ‖outForce χ ζ ε d y - outForce χ ζ ε r y‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (outForce χ ζ ε d x - outForce χ ζ ε d y) (outForce χ ζ ε d y - outForce χ ζ ε r y)
    _ ≤ C * (d / w ^ 3) + 32 * p := add_le_add hs hcut
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le hp, show 0 ≤ d / w ^ 3 by positivity]

end ChaosF.Proofs
