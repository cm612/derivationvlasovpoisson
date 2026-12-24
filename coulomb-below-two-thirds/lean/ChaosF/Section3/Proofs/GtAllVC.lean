module

public import ChaosF.Section3.Proofs.GtAllCount
public import ChaosF.Section3.Proofs.GtSpeed
public import ChaosF.Section3.Proofs.VisitCountsOmit

/-! # The one application of `vc_abstract_counts` for `gg_all` (`GtAllVC`)

The index set is the grid `Γ` of general tests together with one speed index. The masses are the
bounds of `gg_mass` and of the speed tail, the batch sizes are `gt_b`, and the sum condition is
supplied by the caller. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gt_mq_nonneg {N : ℕ} {g : GTest} (h : GtOk N g) : 0 ≤ gt_mq g := by
  obtain ⟨_, hl, _, hB, hBU⟩ := h
  have hU : 0 < g.U := lt_of_lt_of_le hB hBU
  have h1 : 0 ≤ g.l * g.U / g.B + 1 := by
    have := div_nonneg (mul_nonneg hl hU.le) hB.le
    linarith
  exact mul_nonneg (mul_nonneg h1 (pow_nonneg hB.le 3)) (pow_nonneg (le_min zero_le_one hU.le) 3)

lemma gt_b_ge_log (N : ℕ) (Cb q : ℝ) (hCb : 0 ≤ Cb) (hq : 0 ≤ q) :
    Cb * Real.log N ≤ (gt_b N Cb q : ℝ) := by
  unfold gt_b
  have h1 := Nat.le_ceil (Cb * Real.log N)
  have h0 : (0 : ℝ) ≤ ⌈Real.exp 2 * ((N : ℝ) * q)⌉₊ := Nat.cast_nonneg _
  push_cast
  linarith

lemma gt_vc_main (N : ℕ) (hN : 2 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Γ : Finset GTest) (C₁ Cb qs T₀ : ℝ)
    (hC₁ : 0 ≤ C₁) (hCb : 0 < Cb) (hqs : 0 ≤ qs)
    (hΓ : ((Γ.card : ℝ) + 1) * Real.exp (-(Cb * Real.log N) / 2) ≤ 1)
    (hΓm : ∀ g ∈ Γ, μ (gS φ t₀ g 17) ≤ ENNReal.ofReal (if GtOk N g then C₁ * gt_mq g else 1))
    (hsp : μ (gt_speedBad N) ≤ ENNReal.ofReal qs) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (1 - T₀ / 2)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) < T₀ ∧
        (∀ g ∈ Γ, GtOk N g →
          ((Finset.univ.filter fun j => j ∉ O ∧ Z j ∈ gS φ t₀ g 17).card : ℝ) <
            Real.exp 2 * ((N : ℝ) * (C₁ * gt_mq g)) + Cb * Real.log N + 2) ∧
        ((Finset.univ.filter fun j => j ∉ O ∧ Z j ∈ gt_speedBad N).card : ℝ) <
          Real.exp 2 * ((N : ℝ) * qs) + Cb * Real.log N + 2 := by
  let S : Γ ⊕ Unit → Set Phase := Sum.elim (fun g => gS φ t₀ g.1 17) (fun _ => gt_speedBad N)
  let q : Γ ⊕ Unit → ℝ :=
    Sum.elim (fun g => if GtOk N g.1 then C₁ * gt_mq g.1 else 1) (fun _ => qs)
  let b : Γ ⊕ Unit → ℕ := fun σ => gt_b N Cb (q σ)
  have hq : ∀ σ, 0 ≤ q σ := by
    rintro (g | u)
    · simp only [q, Sum.elim_inl]
      split_ifs with h
      · exact mul_nonneg hC₁ (gt_mq_nonneg h)
      · norm_num
    · simpa [q] using hqs
  have hmass : ∀ σ, μ (S σ) ≤ ENNReal.ofReal (q σ) := by
    rintro (g | u)
    · simp only [S, q, Sum.elim_inl]
      exact hΓm g.1 g.2
    · simpa [S, q] using hsp
  have hb1 : ∀ σ, 1 ≤ b σ := fun σ => gt_b_pos N hN _ _ hCb
  have hbq : ∀ σ, Real.exp 2 * ((N : ℝ) * q σ) ≤ (b σ : ℝ) := fun σ => gt_b_ge N _ _ (hq σ)
  have hsum : ∑ σ, Real.exp (-(b σ : ℝ) / 2) ≤ 1 := by
    rw [Fintype.sum_sum_type]
    have hterm : ∀ σ, Real.exp (-(b σ : ℝ) / 2) ≤ Real.exp (-(Cb * Real.log N) / 2) := by
      intro σ
      apply Real.exp_le_exp.2
      have := gt_b_ge_log N Cb (q σ) hCb.le (hq σ)
      linarith
    calc ∑ g : Γ, Real.exp (-(b (Sum.inl g) : ℝ) / 2) + ∑ u : Unit, Real.exp (-(b (Sum.inr u) : ℝ) / 2)
        ≤ ∑ g : Γ, Real.exp (-(Cb * Real.log N) / 2) + ∑ u : Unit, Real.exp (-(Cb * Real.log N) / 2) :=
          add_le_add (Finset.sum_le_sum fun g _ => hterm _) (Finset.sum_le_sum fun u _ => hterm _)
      _ = ((Γ.card : ℝ) + 1) * Real.exp (-(Cb * Real.log N) / 2) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 1 := hΓ
  obtain ⟨G, hGm, hGbd, hGvis⟩ := vc_abstract_counts N μ S q b T₀ hq hmass hb1 hbq hsum
  refine ⟨G, hGm, hGbd, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcnt⟩ := hGvis Z hZ
  refine ⟨O, hO, fun g hg hok => ?_, ?_⟩
  · have h1 := hcnt (Sum.inl ⟨g, hg⟩)
    have hb := gt_b_lt N hN Cb (C₁ * gt_mq g) hCb.le (mul_nonneg hC₁ (gt_mq_nonneg hok))
    simp only [S, b, q, Sum.elim_inl, if_pos hok] at h1
    have h1' : ((Finset.univ.filter fun j => j ∉ O ∧ Z j ∈ gS φ t₀ g 17).card : ℝ) <
        ((gt_b N Cb (C₁ * gt_mq g) : ℕ) : ℝ) := by
      exact h1
    linarith
  · have h1 := hcnt (Sum.inr ())
    have hb := gt_b_lt N hN Cb qs hCb.le hqs
    simp only [S, b, q, Sum.elim_inr] at h1
    have h1' : ((Finset.univ.filter fun j => j ∉ O ∧ Z j ∈ gt_speedBad N).card : ℝ) <
        ((gt_b N Cb qs : ℕ) : ℝ) := by
      exact h1
    linarith

end ChaosF.Proofs
