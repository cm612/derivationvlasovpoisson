module

public import VPFPChaos.Tracking.H3ProjectionHolder

/-!
# Block H3: projection estimate under an exterior kinetic moment bound

The weighted Hölder core of `H3ProjectionHolder` produces the exterior kinetic
moment `exp (λ (q - 1) ∑ |v_y|²)` in the first factor.  If this moment is
controlled by the unweighted `L^q(Wcal_{k+j})` moment with constant `K`, the
result is the projection inequality with the stated `L^{q'}(w^{⊗ j})` dual
norm and constant `K`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `(x^q)^{1/q} = x` for ENNReal. -/
lemma trkH3_ennreal_rpow_inv_natCast_pow (x : ℝ≥0∞) {q : ℕ} (hq : q ≠ 0) :
    (x ^ q) ^ (1 / (q : ℝ) : ℝ) = x := by
  rw [← ENNReal.rpow_natCast x q, ← ENNReal.rpow_mul]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [mul_one_div_cancel hq', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
/-- **Projection estimate under a weighted exterior moment bound.** -/
theorem trkH3_projection_weighted_bound
    {k j q : ℕ} (hq2 : 2 ≤ q) (m lamStar : ℝ)
    {F : (Fin (k + j) → Phase) → ℝ≥0∞}
    {P : (Fin k → Phase) → (Fin j → Phase) → ℝ≥0∞}
    (hF : Measurable F) (hP : Measurable (Function.uncurry P))
    {K : ℝ} (hK : 0 ≤ K)
    (hMoment : (∫⁻ w : Fin (k + j) → Phase,
          F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w *
            trkH3_extraKin lamStar q j (fun i : Fin j => w (Fin.natAdd k i)))
          ∂(volume : Measure (Fin (k + j) → Phase))) ≤
        ENNReal.ofReal (K ^ q) *
          (∫⁻ w : Fin (k + j) → Phase,
            F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
            ∂(volume : Measure (Fin (k + j) → Phase)))) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
            F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
            ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ) *
        ENNReal.ofReal K *
        (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                P z y ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  ENNReal.ofReal (Interface.trkH3_wtensor m lamStar j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hq1 : 1 ≤ q := by omega
  have hq_ne : q ≠ 0 := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let S : ℝ≥0∞ := ⨆ z : Fin k → Phase,
    (∫⁻ y : Fin j → Phase,
        P z y ^ ((q : ℝ) / ((q : ℝ) - 1)) *
          ENNReal.ofReal (Interface.trkH3_wtensor m lamStar j y)
        ∂(volume : Measure (Fin j → Phase)))
      ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)
  let I : ℝ≥0∞ := ∫⁻ w : Fin (k + j) → Phase,
    F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w *
      trkH3_extraKin lamStar q j (fun i : Fin j => w (Fin.natAdd k i)))
    ∂(volume : Measure (Fin (k + j) → Phase))
  let M : ℝ≥0∞ := ∫⁻ w : Fin (k + j) → Phase,
    F w ^ q * ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
    ∂(volume : Measure (Fin (k + j) → Phase))
  have hcore := trkH3_projection_holder_weighted hq2 m lamStar hF hP
  have hcore' : (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase, F (Fin.append z y) * P z y
          ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) ≤
      I ^ (1 / (q : ℝ) : ℝ) * S := by
    simpa [I, S] using hcore
  have hKq : ENNReal.ofReal (K ^ q) = (ENNReal.ofReal K) ^ q := by
    rw [ENNReal.ofReal_pow hK]
  have hMoment' : I ≤ ENNReal.ofReal (K ^ q) * M := by
    simpa [I, M] using hMoment
  have hI_le : I ^ (1 / (q : ℝ) : ℝ) ≤ ENNReal.ofReal K * M ^ (1 / (q : ℝ) : ℝ) := by
    have hpow := ENNReal.rpow_le_rpow hMoment' (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    have hmul : (ENNReal.ofReal (K ^ q) * M) ^ (1 / (q : ℝ) : ℝ) =
        (ENNReal.ofReal (K ^ q)) ^ (1 / (q : ℝ) : ℝ) *
          M ^ (1 / (q : ℝ) : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))]
    have hKroot : (ENNReal.ofReal (K ^ q)) ^ (1 / (q : ℝ) : ℝ) = ENNReal.ofReal K := by
      rw [hKq]
      exact trkH3_ennreal_rpow_inv_natCast_pow (ENNReal.ofReal K) hq_ne
    calc I ^ (1 / (q : ℝ) : ℝ)
        ≤ (ENNReal.ofReal (K ^ q) * M) ^ (1 / (q : ℝ) : ℝ) := hpow
      _ = ENNReal.ofReal (K ^ q) ^ (1 / (q : ℝ) : ℝ) * M ^ (1 / (q : ℝ) : ℝ) := hmul
      _ = ENNReal.ofReal K * M ^ (1 / (q : ℝ) : ℝ) := by rw [hKroot]
  have hstep : I ^ (1 / (q : ℝ) : ℝ) * S ≤
      (ENNReal.ofReal K * M ^ (1 / (q : ℝ) : ℝ)) * S :=
    mul_le_mul_of_nonneg_right hI_le bot_le
  refine hcore'.trans ?_
  refine hstep.trans_eq ?_
  simp only [M, S]
  ac_rfl

end VPFPChaos.Tracking.H3
