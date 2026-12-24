module

public import ChaosF.Section9.Proofs.OmiAbsEvent
public import ChaosF.Section9.Proofs.OmiAbsMean
public import ChaosF.Section7.Proofs.OutFarRef

/-! # Part F, Section 9: instantaneous annular and absolute row bounds (L11192–11208) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open RepulsiveChaos (rhoBound markLaw)

theorem omi_abs_rows (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ}, ChaosData T pad Cf cf f →
      ∀ {t : ℝ}, t ∈ paddedWindow T pad → ∀ {ζ : ℝ → ℝ}, Cutoff ζ →
      ∀ {ε d D : ℝ}, 0 < ε → 0 < d → 2 * d ≤ D → D ≤ 1 → ∀ {N : ℕ}, 2 ≤ N →
      1 ≤ likelihoodScale N → d ^ 3 ≤ likelihoodScale N * charge N →
      likelihoodScale N * charge N / d ^ 2 ≤ 1 → Real.log (6 * (N : ℝ)) ≤ likelihoodScale N →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
        let F := fun r k => charge N * ‖outForce χ ζ ε r ((Z i).1 - (Z k).1)‖
        (∑ k ∈ Finset.univ.erase i, (F d k - F D k)) ≤ C * (D + likelihoodScale N * charge N / d ^ 2) ∧
        (∑ k ∈ Finset.univ.erase i, F d k) ≤ C := by
  let H := Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + 1 + 1)) +
    2 / 3 * (32 + xt_C1 Cf cf) * (a + 1 + 1))
  let A := |H|
  let B := |xt_C1 Cf cf|
  let M := 3 * Real.pi * |rhoBound Cf cf|
  let C := 2 * A + M + B + 1
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro T pad f hf t ht ζ hζ ε d D hε hd hdD hD1 N hN hp hdpq hX hlog
  have hdD' : d ≤ D := by linarith
  have hD : 0 < D := hd.trans_le hdD'
  have ha' : 0 ≤ a + 1 := by linarith
  have hlog' : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N := by simpa using hlog
  obtain ⟨Gd, hGd, hdrow⟩ := omi_abs_event hf ht hχ hζ hε hd le_rfl (hdD'.trans hD1)
    hN ha' (by norm_num) hp hdpq hlog' Finset.univ
  obtain ⟨GD, hGD, hDrow⟩ := omi_abs_event hf ht hχ hζ hε hd hdD' hD1
    hN ha' (by norm_num) hp hdpq hlog' Finset.univ
  refine ⟨Gd ∩ GD, out_grid_inter hN a _ Gd GD hGd hGD, ?_⟩
  intro Z hZ i
  let S := Finset.univ.erase i
  let F := fun r k => charge N * ‖outForce χ ζ ε r ((Z i).1 - (Z k).1)‖
  let m := fun r => ∫ w : Phase, charge N * ‖outForce χ ζ ε r ((Z i).1 - w.1)‖ ∂markLaw f t
  let X := likelihoodScale N * charge N / d ^ 2
  change (∑ k ∈ S, (F d k - F D k)) ≤ C * (D + X) ∧ (∑ k ∈ S, F d k) ≤ C
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hX₀ : 0 ≤ X := div_nonneg (mul_nonneg (by linarith) hq) (sq_nonneg _)
  have hcardN : S.card ≤ N := by simpa using (Finset.card_le_univ S)
  have hcard : (S.card : ℝ) ≤ N := by exact_mod_cast hcardN
  have hcardq : (S.card : ℝ) * charge N ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hcard hq).trans_eq ?_
    unfold charge
    exact mul_inv_cancel₀ hNr.ne'
  have hdevd : |(∑ k ∈ S, F d k) - (S.card : ℝ) * m d| ≤ A * X := by
    rw [← omi_abs_sum χ ζ ε d (charge N) (markLaw f t) Z Finset.univ i]
    exact (hdrow Z hZ.1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self H) hX₀)
  have hdevD : |(∑ k ∈ S, F D k) - (S.card : ℝ) * m D| ≤ A * X := by
    rw [← omi_abs_sum χ ζ ε D (charge N) (markLaw f t) Z Finset.univ i]
    exact (hDrow Z hZ.2 i).trans (mul_le_mul_of_nonneg_right (le_abs_self H) hX₀)
  have hmd : (S.card : ℝ) * m d ≤ B := by
    have hm : m d ≤ charge N * B := by
      dsimp [m]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((xt_abs_mass hf ht hχ hζ hε hd (Z i).1).trans
        (le_abs_self (xt_C1 Cf cf))) hq
    calc
      _ ≤ (S.card : ℝ) * (charge N * B) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ((S.card : ℝ) * charge N) * B := by ring
      _ ≤ B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcardq hB
  have hmdD : (S.card : ℝ) * (m d - m D) ≤ M * D := by
    have hm := omi_abs_mean_diff hχ hζ hf ht hε hd hdD hq (Z i).1
    have hρ : 0 ≤ rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
    have hrew : rhoBound Cf cf * (12 * Real.pi * (D / 4)) = M * D := by
      dsimp [M]
      rw [abs_of_nonneg hρ]
      ring
    rw [hrew] at hm
    calc
      _ ≤ (S.card : ℝ) * (charge N * (M * D)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ((S.card : ℝ) * charge N) * (M * D) := by ring
      _ ≤ M * D := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcardq (mul_nonneg hM hD.le)
  have hed := (abs_le.mp hdevd).2
  have heD := (abs_le.mp hdevD).1
  constructor
  · rw [Finset.sum_sub_distrib]
    calc
      _ = ((∑ k ∈ S, F d k) - (S.card : ℝ) * m d) -
          ((∑ k ∈ S, F D k) - (S.card : ℝ) * m D) + (S.card : ℝ) * (m d - m D) := by ring
      _ ≤ 2 * A * X + M * D := by linarith
      _ ≤ C * X + C * D := by
        exact add_le_add (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hX₀)
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hD.le)
      _ = C * (D + X) := by ring
  · have hAX : A * X ≤ A := mul_le_of_le_one_right hA hX
    dsimp [C]
    linarith

#print axioms omi_abs_rows

end ChaosF.Proofs
