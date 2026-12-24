module

public import ChaosF.Section2.Proofs.LikRateBias

/-! # Part F, Section 2: `rate_eq_scoreSum`

The Lebesgue-type identity `Λ_t − scoreSum = Σ_i ⟨s_i, forceMean K − E⟩ − (1/N) Σ_i ⟨s_i, forceMean K⟩` for a
kernel `K` odd and bounded, combined with the `O(ε²)` cutoff bias (`lk_rb_bias`) and the score bounds gives the
uniform bound.  The identity is the generic form of `likelihood_identity` (Part D, `Likelihood/Identity.lean`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal
open CoulombCutoff RepulsiveChaos

/-- The cutoff radius is positive. -/
lemma lk_sc_pos (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < ChaosF.coreRadius β N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  unfold ChaosF.coreRadius
  exact Real.rpow_pos_of_pos hN0 _

/-- The cutoff radius is at most one for `β ≥ 0`. -/
lemma lk_sc_le_one {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) : ChaosF.coreRadius β N ≤ 1 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold ChaosF.coreRadius
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

/-- `N ε² ≤ 1` for the cutoff radius `ε = N^{-β}` with `β ≥ 7/10`. -/
lemma lk_sc_mul_sq {β : ℝ} (hβ : 7 / 10 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ) * (ChaosF.coreRadius β N) ^ 2 ≤ 1 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  unfold ChaosF.coreRadius
  have h2 : ((N:ℝ) ^ (-β)) ^ 2 = (N:ℝ) ^ (-β * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  rw [h2, show (N:ℝ) * (N:ℝ) ^ (-β * 2) = (N:ℝ) ^ (1 + -β * 2) by
    rw [Real.rpow_add hN0, Real.rpow_one]]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

/-- The identity estimate for a general odd, bounded, measurable kernel `K`, from the cutoff bias. -/
lemma lk_rate_bound_gen {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {K : Pos → Pos} (hKm : Measurable K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (Z : Config N) {ε B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hNε : (N:ℝ) * ε ^ 2 ≤ 1)
    (hbias : ∀ x, ‖forceMean K f t x - E f t x‖ ≤ B₀ * ε ^ 2) :
    |General.likelihoodRate K f t Z - scoreSum f K t Z| ≤
      C * B₀ + C * (C + B₀) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (score_E_bounds hf ht (0, 0)).1
  have hq : 0 < charge N := by
    unfold charge; exact inv_pos.2 (Nat.cast_pos.2 (by omega))
  have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hF : ∑ i, inner ℝ (score f t (Z i))
      (charge N • ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1))
      = charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j) :=
    pair_force_sum K hKodd (fun i => score f t (Z i)) (fun i => (Z i).1) (charge N)
  have hsf := scoreSum_formula hf ht K hKm hKodd M hM Z hN
  have hrate : General.likelihoodRate K f t Z =
      ∑ i, inner ℝ (score f t (Z i))
        (charge N • ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1))
      - ∑ i, inner ℝ (score f t (Z i)) (E f t (Z i).1) := by
    unfold General.likelihoodRate CoulombCutoff.particleForce charge
    simp only [inner_sub_right, Finset.sum_sub_distrib]
  have hdiff : General.likelihoodRate K f t Z - scoreSum f K t Z =
      ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1 - E f t (Z i).1)
      - charge N * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) := by
    rw [hrate, hsf, hF]
    simp only [inner_sub_right, Finset.sum_sub_distrib]
    ring
  have hGE : ∀ i, ‖forceMean K f t (Z i).1 - E f t (Z i).1‖ ≤ B₀ * ε ^ 2 :=
    fun i => hbias (Z i).1
  have hs : ∀ i, ‖score f t (Z i)‖ ≤ C := fun i => (score_E_bounds hf ht (Z i)).1
  have hG : ∀ i, ‖forceMean K f t (Z i).1‖ ≤ C + B₀ := by
    intro i
    have h3 : ‖forceMean K f t (Z i).1‖
        ≤ ‖forceMean K f t (Z i).1 - E f t (Z i).1‖ + ‖E f t (Z i).1‖ := by
      have := norm_add_le (forceMean K f t (Z i).1 - E f t (Z i).1) (E f t (Z i).1)
      simpa using this
    have h4 : B₀ * ε ^ 2 ≤ B₀ := mul_le_of_le_one_right hB₀ hε2
    linarith [hGE i, (score_E_bounds hf ht (Z i)).2]
  have hA : |∑ i, inner ℝ (score f t (Z i))
      (forceMean K f t (Z i).1 - E f t (Z i).1)| ≤ C * B₀ := by
    have h1 : |∑ i, inner ℝ (score f t (Z i))
        (forceMean K f t (Z i).1 - E f t (Z i).1)|
        ≤ ∑ _i : Fin N, C * (B₀ * ε ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hs i) (hGE i) (norm_nonneg _) hC0))
    have h2 : ∑ _i : Fin N, C * (B₀ * ε ^ 2) = (N:ℝ) * (C * (B₀ * ε ^ 2)) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (N:ℝ) * (C * (B₀ * ε ^ 2)) ≤ C * B₀ := by
      have := mul_le_mul_of_nonneg_left hNε (mul_nonneg hC0 hB₀)
      nlinarith [this]
    linarith
  have hb : |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
      ≤ (N:ℝ) * (C * (C + B₀)) := by
    have h1 : |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
        ≤ ∑ _i : Fin N, C * (C + B₀) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hs i) (hG i) (norm_nonneg _) hC0))
    have h2 : ∑ _i : Fin N, C * (C + B₀) = (N:ℝ) * (C * (C + B₀)) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hbc : |charge N * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
      ≤ C * (C + B₀) := by
    rw [abs_mul, abs_of_pos hq]
    calc charge N * |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
        ≤ charge N * ((N:ℝ) * (C * (C + B₀))) := mul_le_mul_of_nonneg_left hb hq.le
      _ = C * (C + B₀) := by unfold charge; field_simp
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  linarith [hA, hbc]

/-- **F-S3**: the likelihood rate equals the score sum up to a bounded error, uniformly in `N` and `β`. -/
theorem rate_eq_scoreSum_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad C c f → ∀ N : ℕ, 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |General.likelihoodRate (coreForce ζ (coreRadius β N)) f t Z - scoreSum f (coreForce ζ (coreRadius β N)) t Z| ≤ B := by
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  have hV : 0 ≤ (volume (Metric.ball (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  set B₀ : ℝ := (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) *
    (8 * (volume (Metric.ball (0 : Pos) 1)).toReal + 4 * Real.pi) with hB₀def
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg (abs_nonneg C) hI) (by linarith [Real.pi_pos, hV])
  refine ⟨|C| * B₀ + |C| * (|C| + B₀) + 1,
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (abs_nonneg C) hB₀)
      (mul_nonneg (abs_nonneg C) (add_nonneg (abs_nonneg C) hB₀))) one_pos, ?_⟩
  intro β hβ f hf N hN t ht Z
  have hCp : 0 < C := hf.C_pos
  have hCa : |C| = C := abs_of_pos hCp
  have hN1 : 1 ≤ N := by omega
  have hεpos := lk_sc_pos β hN1
  have hε1 := lk_sc_le_one (β := β) (by linarith [hβ.1]) hN1
  have hNε := lk_sc_mul_sq hβ.1 hN1
  have ht' : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hbias : ∀ x, ‖forceMean (coreForce ζ (ChaosF.coreRadius β N)) f t x - E f t x‖ ≤
      B₀ * (ChaosF.coreRadius β N) ^ 2 := by
    intro x
    have h := lk_rb_bias hζ hf.toRepulsive ht' hεpos hε1 x
    rw [hB₀def, hCa]
    exact h
  have hK := lk_rate_bound_gen hf.toRepulsive ht' (xt_coreForce_meas hζ hεpos)
    (fun x => coreForce_neg ζ _ x) (fun x => lk_rb_core_bound hζ hεpos x) hN1 Z hB₀ hεpos hε1
    hNε hbias
  rw [hCa]
  linarith [hK]

end ChaosF.Proofs
