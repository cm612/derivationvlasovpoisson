module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Proofs.SchurOperator

/-! # zsp_4, step 1: score and density moments in the velocity variable

For fixed position `x`, `∫ v ‖ψ(x,v)‖² F(x,v) dv` and `∫ v F(x,v) dv` are bounded by
`C (1+‖x‖)^{-8}`, uniformly in `N ≥ 1` and `s ∈ profileTimeInterval T`.
The family facts (decay with exponent 16, score bound with exponent `1/16`, nonnegativity)
are taken as hypotheses; they are the fields `decay`, `score` of `ZsbFamily`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace RieszChaos.ProofsB

/-- Splitting the decay weight of the phase space into a position and a velocity factor. -/
theorem zsp4_weight_split {p a b : ℝ} (hp : p = a + b) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Phase) :
    (1 + ‖z‖) ^ (-p) ≤ (1 + ‖z.1‖) ^ (-a) * (1 + ‖z.2‖) ^ (-b) := by
  subst hp
  have h1 : (0 : ℝ) < 1 + ‖z.1‖ := by positivity
  have h2 : (0 : ℝ) < 1 + ‖z.2‖ := by positivity
  have hM : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have hu : 1 + ‖z.1‖ ≤ 1 + ‖z‖ := by linarith [norm_fst_le z]
  have hw : 1 + ‖z.2‖ ≤ 1 + ‖z‖ := by linarith [norm_snd_le z]
  have hA : (1 + ‖z‖) ^ (-a) ≤ (1 + ‖z.1‖) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos h1 hu (by linarith)
  have hB : (1 + ‖z‖) ^ (-b) ≤ (1 + ‖z.2‖) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos h2 hw (by linarith)
  rw [show -(a + b) = -a + -b by ring, Real.rpow_add hM]
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-- The velocity integral of the weight `(1+‖v‖)^{-4}` on `Pos`. -/
noncomputable abbrev zsp4I0 : ℝ := ∫ v : Pos, (1 + ‖v‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos)

theorem zsp4_I0_nonneg : 0 ≤ zsp4I0 :=
  integral_nonneg fun v => Real.rpow_nonneg (by positivity) _

theorem zsp4_I0_integrable :
    Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
  RieszChaos.Proofs.pr_ipow4_integrable

/-- Velocity integral of a majorant `c (1+‖v‖)^{-4}`. -/
theorem zsp4_int_bound {c : ℝ} {g : Pos → ℝ} (hg0 : ∀ v, 0 ≤ g v)
    (hg : ∀ v, g v ≤ c * (1 + ‖v‖) ^ (-(4 : ℝ))) :
    ∫ v, g v ∂(volume : Measure Pos) ≤ c * zsp4I0 :=
  calc ∫ v, g v ∂(volume : Measure Pos)
      ≤ ∫ v, c * (1 + ‖v‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos) :=
        integral_mono_of_nonneg (Eventually.of_forall hg0) (zsp4_I0_integrable.const_mul c)
          (Eventually.of_forall hg)
    _ = c * zsp4I0 := integral_const_mul _ _

/-- Moments of the family in the velocity variable, with the decay of the position. -/
theorem zsp4_moments (T : ℝ) (F : ℕ → ℝ → Phase → ℝ)
    (hdec : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (1 + ‖z‖) ^ (16 : ℕ) * F N t z ≤ A)
    (hnn : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ F N t z)
    (hsc : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore (F N) t z‖ ≤ K * F N t z ^ (-(1 / 16 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫ v : Pos, ‖velocityScore (F N) s (x, v)‖ ^ 2 * F N s (x, v) ∂(volume : Measure Pos)
        ≤ C * (1 + ‖x‖) ^ (-(8 : ℝ)) ∧
      ∫ v : Pos, F N s (x, v) ∂(volume : Measure Pos) ≤ C * (1 + ‖x‖) ^ (-(8 : ℝ)) := by
  obtain ⟨A, hA0, hA⟩ := hdec
  obtain ⟨K, hK0, hK⟩ := hsc
  have hI0n : 0 ≤ zsp4I0 := zsp4_I0_nonneg
  -- density: `F ≤ A (1+‖z‖)^{-16}`
  have hFz : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      F N t z ≤ A * (1 + ‖z‖) ^ (-(16 : ℝ)) := by
    intro N hN t ht z
    have hp : (0 : ℝ) < (1 + ‖z‖) ^ (16 : ℕ) := by positivity
    have e : (1 + ‖z‖) ^ (-(16 : ℝ)) = ((1 + ‖z‖) ^ (16 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, Real.rpow_neg (by positivity)]
      norm_num
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact hA N hN t ht z
  -- score: `‖ψ‖² F ≤ K² (A (1+‖z‖)^{-16})^{7/8} = K² A^{7/8} (1+‖z‖)^{-14}`
  have hpt : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore (F N) t z‖ ^ 2 * F N t z ≤
        K ^ 2 * (A ^ (7 / 8 : ℝ) * (1 + ‖z‖) ^ (-(14 : ℝ))) := by
    intro N hN t ht z
    have hF0 := hnn N hN t ht z
    have hψ := hK N hN t ht z
    have hw : 0 ≤ A ^ (7 / 8 : ℝ) * (1 + ‖z‖) ^ (-(14 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg (by positivity) _)
    rcases hF0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact mul_nonneg (sq_nonneg K) hw
    · have hF78 : F N t z ^ (7 / 8 : ℝ) ≤ A ^ (7 / 8 : ℝ) * (1 + ‖z‖) ^ (-(14 : ℝ)) := by
        calc F N t z ^ (7 / 8 : ℝ) ≤ (A * (1 + ‖z‖) ^ (-(16 : ℝ))) ^ (7 / 8 : ℝ) :=
              Real.rpow_le_rpow hpos.le (hFz N hN t ht z) (by norm_num)
          _ = A ^ (7 / 8 : ℝ) * (1 + ‖z‖) ^ (-(14 : ℝ)) := by
              rw [Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul (by positivity)]
              norm_num
      have hpow : (F N t z ^ (-(1 / 16 : ℝ))) ^ 2 * F N t z = F N t z ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add_one hpos.ne']
        norm_num
      calc ‖velocityScore (F N) t z‖ ^ 2 * F N t z
          ≤ (K * F N t z ^ (-(1 / 16 : ℝ))) ^ 2 * F N t z :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hψ 2) hpos.le
        _ = K ^ 2 * (F N t z ^ (-(1 / 16 : ℝ))) ^ 2 * F N t z := by ring
        _ = K ^ 2 * F N t z ^ (7 / 8 : ℝ) := by rw [← hpow]; ring
        _ ≤ K ^ 2 * (A ^ (7 / 8 : ℝ) * (1 + ‖z‖) ^ (-(14 : ℝ))) :=
            mul_le_mul_of_nonneg_left hF78 (sq_nonneg K)
  refine ⟨(K ^ 2 * A ^ (7 / 8 : ℝ) + A) * zsp4I0,
    mul_nonneg (by positivity) hI0n, fun N hN s hs x => ?_⟩
  have hx0 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  have hx8 : (1 + ‖x‖) ^ (-(10 : ℝ)) ≤ (1 + ‖x‖) ^ (-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by norm_num)
  have hx12 : (1 + ‖x‖) ^ (-(12 : ℝ)) ≤ (1 + ‖x‖) ^ (-(8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by norm_num)
  have hx8n : 0 ≤ (1 + ‖x‖) ^ (-(8 : ℝ)) := Real.rpow_nonneg hx0 _
  -- score moment
  have hscore : ∫ v : Pos, ‖velocityScore (F N) s (x, v)‖ ^ 2 * F N s (x, v) ∂(volume : Measure Pos)
      ≤ (K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(10 : ℝ))) * zsp4I0 := by
    refine zsp4_int_bound ?_ ?_
    · intro v
      exact mul_nonneg (sq_nonneg _) (hnn N hN s hs _)
    · intro v
      have hsplit : (1 + ‖((x, v) : Phase)‖) ^ (-(14 : ℝ)) ≤
          (1 + ‖x‖) ^ (-(10 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)) :=
        zsp4_weight_split (p := 14) (a := 10) (b := 4) (by norm_num) (by norm_num) (by norm_num)
          (x, v)
      have h1 := hpt N hN s hs (x, v)
      have h2 : K ^ 2 * (A ^ (7 / 8 : ℝ) * (1 + ‖((x, v) : Phase)‖) ^ (-(14 : ℝ))) ≤
          K ^ 2 * (A ^ (7 / 8 : ℝ) * ((1 + ‖x‖) ^ (-(10 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit (Real.rpow_nonneg hA0 _))
          (sq_nonneg K)
      calc ‖velocityScore (F N) s (x, v)‖ ^ 2 * F N s (x, v)
          ≤ _ := h1
        _ ≤ _ := h2
        _ = (K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(10 : ℝ))) * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
          ring
  -- density moment
  have hdens : ∫ v : Pos, F N s (x, v) ∂(volume : Measure Pos)
      ≤ (A * (1 + ‖x‖) ^ (-(12 : ℝ))) * zsp4I0 := by
    refine zsp4_int_bound ?_ ?_
    · intro v
      exact hnn N hN s hs _
    · intro v
      have hsplit : (1 + ‖((x, v) : Phase)‖) ^ (-(16 : ℝ)) ≤
          (1 + ‖x‖) ^ (-(12 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)) :=
        zsp4_weight_split (p := 16) (a := 12) (b := 4) (by norm_num) (by norm_num) (by norm_num)
          (x, v)
      have h2 : A * (1 + ‖((x, v) : Phase)‖) ^ (-(16 : ℝ)) ≤
          A * ((1 + ‖x‖) ^ (-(12 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsplit hA0
      calc F N s (x, v) ≤ _ := hFz N hN s hs (x, v)
        _ ≤ _ := h2
        _ = (A * (1 + ‖x‖) ^ (-(12 : ℝ))) * (1 + ‖v‖) ^ (-(4 : ℝ)) := by ring
  -- combine
  have hA12 : 0 ≤ A * zsp4I0 * (1 + ‖x‖) ^ (-(8 : ℝ)) :=
    mul_nonneg (mul_nonneg hA0 hI0n) hx8n
  have hK10 : K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(10 : ℝ)) * zsp4I0 ≤
      K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(8 : ℝ)) * zsp4I0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx8 (by positivity)) hI0n
  have hA8 : A * (1 + ‖x‖) ^ (-(12 : ℝ)) * zsp4I0 ≤ A * zsp4I0 * (1 + ‖x‖) ^ (-(8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hx12 (mul_nonneg hA0 hI0n)
    linarith [this]
  have hC : (K ^ 2 * A ^ (7 / 8 : ℝ) + A) * zsp4I0 * (1 + ‖x‖) ^ (-(8 : ℝ)) =
      K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(8 : ℝ)) * zsp4I0
        + A * zsp4I0 * (1 + ‖x‖) ^ (-(8 : ℝ)) := by
    ring
  have hKn : 0 ≤ K ^ 2 * A ^ (7 / 8 : ℝ) * (1 + ‖x‖) ^ (-(8 : ℝ)) * zsp4I0 :=
    mul_nonneg (mul_nonneg (by positivity) hx8n) hI0n
  constructor
  · linarith [hscore, hK10, hA12, hC]
  · linarith [hdens, hA8, hA12, hC, hKn]

end RieszChaos.ProofsB
