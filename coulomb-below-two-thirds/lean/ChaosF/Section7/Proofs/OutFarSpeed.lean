module

public import ChaosF.Section4.FrameDefs
public import RepulsiveChaos.Infra.Flow.Reference

/-! # Reference speeds and position increments on the far-row mesh -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Filter
open scoped ENNReal Topology

private lemma out_padded {T pad t : ℝ} (hpad : 0 < pad) (ht : t ∈ Icc 0 T) :
    t ∈ paddedWindow T pad :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Uniform polynomial cap on all launch velocities on a product good event. -/
theorem out_speed_good (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f t N) G ∧
          ∀ Z ∈ G, ∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ (2 : ℕ) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨0, fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨0, fun E hE => (hcf hE.data.c_pos).elim⟩
  let κ := cf / 2
  have hκ : 0 < κ := half_pos hcf
  let w := fun z : Phase => Real.exp (-(κ * (‖z.1‖ + ‖z.2‖)))
  have hw (z : Phase) : 0 ≤ w z := (Real.exp_pos _).le
  have hwI : Integrable w (volume : Measure Phase) := by
    have hI := CoulombCutoff.integrable_exp_neg_const_mul_norm hκ
    rw [Measure.volume_eq_prod]
    convert hI.mul_prod hI using 1
    funext z
    dsimp [w]
    rw [← Real.exp_add]
    congr 1
    ring
  let B := Cf * ∫ z : Phase, w z
  let D := max 1 B
  obtain ⟨M, hM⟩ := exists_nat_ge (max D ((a + 3) / κ))
  refine ⟨M, ?_⟩
  intro E hE hT N hN hN2 t ht
  have hx : (max D ((a + 3) / κ)) ≤ (N : ℝ) :=
    hM.trans (by exact_mod_cast hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : likelihoodScale N ≤ (N : ℝ) := by
    unfold likelihoodScale
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
      _ = _ := Real.rpow_one _
  have htexp : κ * (N : ℝ) ^ 2 ≥ (a + 1) * likelihoodScale N + 2 * (N : ℝ) := by
    have hκN : a + 3 ≤ κ * (N : ℝ) :=
      (div_le_iff₀ hκ).mp ((le_max_right _ _).trans hx) |>.trans_eq (mul_comm _ _)
    have hκsq := mul_le_mul_of_nonneg_right hκN (show (0 : ℝ) ≤ N by positivity)
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ a + 1 by linarith)
    nlinarith
  let R := (N : ℝ) ^ (2 : ℕ)
  let V : Set Phase := {z | R < ‖z.2‖}
  have hV : MeasurableSet V := measurableSet_lt measurable_const (continuous_snd.norm.measurable)
  let μ := RepulsiveChaos.markLaw E.f t
  have ht' : t ∈ paddedWindow E.T pad :=
    out_padded hE.data.pad_pos (by simpa only [hT] using ht)
  letI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hE.data.toRepulsive t ht').1
  have hμ : μ V ≤ ENNReal.ofReal (B * Real.exp (-κ * R)) := by
    change (volume.withDensity fun z => ENNReal.ofReal (E.f t z)) V ≤ _
    rw [withDensity_apply _ hV]
    have hpw (z : Phase) (hz : z ∈ V) :
        E.f t z ≤ (Cf * Real.exp (-κ * R)) * w z := by
      have hd := hE.data.density_derivatives t ht' z 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hE.data.positive t ht' z).le] at hd
      refine hd.trans ?_
      dsimp only [w]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCf.le
      have hz' : R < ‖z.2‖ := hz
      dsimp [κ]
      nlinarith [mul_nonneg hcf.le (norm_nonneg z.1), mul_nonneg hcf.le (sub_nonneg.mpr hz'.le)]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal ((Cf * Real.exp (-κ * R)) * w z) := by
        exact (setLIntegral_mono' hV (fun z hz => ENNReal.ofReal_le_ofReal (hpw z hz))).trans
          (setLIntegral_le_lintegral _ _)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hwI.const_mul _)
          (ae_of_all _ fun z => mul_nonneg (by positivity) (hw z)), integral_const_mul]
        unfold B
        congr 1
        ring
  let A := fun i : Fin N => (fun Z : Config N => Z i) ⁻¹' V
  let G := (⋃ i : Fin N, A i)ᶜ
  refine ⟨G, ⟨(MeasurableSet.iUnion fun i => hV.preimage (measurable_pi_apply i)).compl, ?_⟩, ?_⟩
  · have hA (i : Fin N) : productLaw E.f t N (A i) ≤ ENNReal.ofReal (B * Real.exp (-κ * R)) := by
      change (Measure.pi fun _ : Fin N => μ) (A i) ≤ _
      rw [(measurePreserving_eval (fun _ : Fin N => μ) i).measure_preimage hV.nullMeasurableSet]
      exact hμ
    have hBD : B ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hpoly : (N : ℝ) * B ≤ Real.exp (2 * (N : ℝ)) :=
      (mul_le_mul_of_nonneg_left hBD (Nat.cast_nonneg _)).trans
        (by
        have hn_exp : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        rw [two_mul, Real.exp_add]
        exact mul_le_mul hn_exp hn_exp (by positivity) (by positivity))
    change productLaw E.f t N (⋃ i : Fin N, A i)ᶜᶜ ≤ _
    rw [compl_compl, one_mul]
    calc
      _ ≤ ∑ i : Fin N, productLaw E.f t N (A i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (B * Real.exp (-κ * R)) := Finset.sum_le_sum fun i _ => hA i
      _ = ENNReal.ofReal (((N : ℝ) * B) * Real.exp (-κ * R)) := by
        rw [Finset.sum_const, show (Finset.univ : Finset (Fin N)).card = N by simp, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        dsimp only [R]
        linarith
  · intro Z hZ i
    exact le_of_not_gt fun hi => hZ (Set.mem_iUnion.mpr ⟨i, hi⟩)

/-- Bounded reference acceleration controls the position modulus by the launch speed. -/
theorem out_ref_position_modulus {E : Env} {pad Cf cf s : ℝ}
    (hE : E.Good pad Cf cf) (hs : s ∈ Icc 0 E.T) (z : Phase) {u v : ℝ}
    (hu : u ∈ Icc 0 E.T) (hv : v ∈ Icc 0 E.T) :
    ‖(E.φ u s z).1 - (E.φ v s z).1‖ ≤ (‖z.2‖ + Cf * E.T) * |u - v| := by
  have hp := out_padded hE.data.pad_pos hs
  have hn (w : ℝ) (hw : w ∈ Icc 0 E.T) :
      ‖(E.φ w s z).2 - (E.φ s s z).2‖ ≤ Cf * |w - s| := by
    have hd (t : ℝ) (ht : t ∈ Icc 0 E.T) :
        HasDerivWithinAt (fun a => (E.φ a s z).2) (ChaosF.E E.f t (E.φ t s z).1)
          (Icc 0 E.T) t := by
      have h := hE.flow.deriv s hp t (out_padded hE.data.pad_pos ht) z
      exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt
    have hb (t : ℝ) (ht : t ∈ Icc 0 E.T) :
        ‖ChaosF.E E.f t (E.φ t s z).1‖ ≤ Cf := by
      have h := hE.data.field_score_derivatives t (out_padded hE.data.pad_pos ht) (E.φ t s z) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _) hs hw)
  have hbound (w : ℝ) (hw : w ∈ Icc 0 E.T) : ‖(E.φ w s z).2‖ ≤ ‖z.2‖ + Cf * E.T := by
    have hdist : |w - s| ≤ E.T := abs_le.mpr ⟨by linarith [hw.1, hs.2], by linarith [hw.2, hs.1]⟩
    have hvel := (hn w hw).trans (mul_le_mul_of_nonneg_left hdist hE.data.C_pos.le)
    rw [hE.flow.self s hp z] at hvel
    calc
      ‖(E.φ w s z).2‖ = ‖((E.φ w s z).2 - z.2) + z.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖(E.φ w s z).2 - z.2‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc 0 E.T) :
      HasDerivWithinAt (fun a => (E.φ a s z).1) (E.φ t s z).2 (Icc 0 E.T) t := by
    have h := hE.flow.deriv s hp t (out_padded hE.data.pad_pos ht) z
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc _ _) hv hu)

/-- A mesh interval allows displacement at most (N^{-5}) under the launch cap. -/
theorem out_path_modulus {E : Env} {pad Cf cf s : ℝ} (hE : E.Good pad Cf cf)
    (hs : s ∈ Icc 0 E.T) {N : ℕ} (hN : 1 + Cf * E.T ≤ (N : ℝ))
    (z : Phase) (hz : ‖z.2‖ ≤ (N : ℝ) ^ (2 : ℕ)) {u v : ℝ}
    (hu : u ∈ Icc 0 E.T) (hv : v ∈ Icc 0 E.T)
    (huv : |u - v| ≤ (N : ℝ) ^ (-10 : ℝ)) :
    ‖(E.φ u s z).1 - (E.φ v s z).1‖ ≤ (N : ℝ) ^ (-5 : ℝ) := by
  have hCT := mul_nonneg hE.data.C_pos.le hE.data.T_pos.le
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hpow : ‖z.2‖ + Cf * E.T ≤ (N : ℝ) ^ (3 : ℕ) := by
    have hsq : 1 ≤ (N : ℝ) ^ (2 : ℕ) := one_le_pow₀ hN1
    have hb := mul_le_mul_of_nonneg_right hN (sq_nonneg (N : ℝ))
    have hc := mul_le_mul_of_nonneg_left hsq hCT
    nlinarith
  calc
    _ ≤ (‖z.2‖ + Cf * E.T) * |u - v| := out_ref_position_modulus hE hs z hu hv
    _ ≤ (N : ℝ) ^ (3 : ℕ) * (N : ℝ) ^ (-10 : ℝ) :=
      mul_le_mul hpow huv (abs_nonneg _) (by positivity)
    _ = (N : ℝ) ^ (-7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hNpos]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

end ChaosF.Proofs
