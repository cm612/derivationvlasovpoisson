module

public import VPFPChaos.Tracking.X2.MartingaleSup
public import VPFPChaos.Tracking.X2.MartingaleGrad
public import VPFPChaos.Tracking.Interface.X2

/-!
# X2: application to the pathwise martingale terms

We specialise `trkX2_supOn_moment` to the two pathwise martingales of
`Interface/X2.lean`:
* the martingale part of `sqrt(H_J)` for a fixed initial component `J`;
* the martingale part of `sqrt(1 + E)`, the normalised total energy.

The only remaining hypothesis is `trkX2_MartMeshHyp` for the corresponding path
functional, which packages adaptedness, exponential integrability and the dyadic
conditional-MGF bound.  The algebraic gradient bounds in `MartingaleGrad.lean`
show that the bracket rate is at most `2` for `sqrt(H_J)` and at most `1` for
`sqrt(1+E)` when `2 ≤ N` and `ν ≤ 1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- The pathwise martingale functional associated with `f`, `Z` and `ν`. -/
noncomputable def trkX2_martFunc (ν : ℝ) {N : ℕ} (f : Config N → ℝ)
    (Z : Config N × Noise N → ℝ → Config N) : ℝ → (Config N × Noise N) → ℝ :=
  fun t ω => trkX2_mart ν f (Z ω) t

/-- The pathwise martingale functional vanishes at time zero. -/
lemma trkX2_martFunc_zero (ν : ℝ) {N : ℕ} (f : Config N → ℝ)
    (Z : Config N × Noise N → ℝ → Config N) :
    trkX2_martFunc ν f Z 0 = fun _ => 0 := by
  funext ω
  simp [trkX2_martFunc, trkX2_mart]

/-- Moment bound for the continuous supremum of the pathwise `sqrt(H_J)` martingale. -/
theorem trkX2_martHJ_supOn_moment
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {J : Finset (Fin N)} {Z : Config N × Noise N → ℝ → Config N}
    {T : ℝ} (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z) 2)
    {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω) (Icc 0 T)) :
    ∫⁻ ω, (trkX2_supOn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z) T ω) ^ r ∂P
      ≤ ENNReal.ofReal (trkX2_gaussMaxMomentBound r (2 * T)) :=
  trkX2_supOn_moment h (by norm_num) hTnn hTpos (by norm_num) hr hcont

/-- Moment bound for the continuous supremum of the pathwise `sqrt(1+E)` martingale. -/
theorem trkX2_martE_supOn_moment
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    {T : ℝ} (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) 1)
    {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc 0 T)) :
    ∫⁻ ω, (trkX2_supOn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) T ω) ^ r ∂P
      ≤ ENNReal.ofReal (trkX2_gaussMaxMomentBound r (1 * T)) :=
  trkX2_supOn_moment h (by norm_num) hTnn hTpos (by norm_num) hr hcont

/-- The bracket rate of `sqrt(H_J)` is at most `2`. -/
lemma trkX2_bracket_H_le (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    2 * ν * (∑ i : Fin N,
        ‖gradient (fun v : Pos =>
          Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2) ≤ 2 := by
  have h := trkX2_carreDuChamp_H_le N J z
  have hnn : 0 ≤ ∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hν' : 0 ≤ 2 * ν := by positivity
  have h1 : 2 * ν * (∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (trkX2_H N J (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2) ≤ 2 * ν := by
    simpa using mul_le_mul_of_nonneg_left h hν'
  have h2 : 2 * ν ≤ 2 := by linarith
  exact h1.trans h2

/-- The bracket rate of `sqrt(1 + E)` is at most `1` for `2 ≤ N` and `ν ≤ 1`. -/
lemma trkX2_bracket_energy_le (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) (z : Config N) :
    2 * ν * (∑ i : Fin N,
        ‖gradient (fun v : Pos =>
          Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      ≤ 1 := by
  have h := trkX2_carreDuChamp_energy_le (by omega : 0 < N) z
  have hnn : 0 ≤ ∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hν' : 0 ≤ 2 * ν := by positivity
  have h1 : 2 * ν * (∑ i : Fin N,
      ‖gradient (fun v : Pos =>
        Real.sqrt (1 + trkX2_energyR N (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      ≤ 2 * ν * (1 / (N : ℝ)) := by
    exact mul_le_mul_of_nonneg_left h hν'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : 2 * ν * (1 / (N : ℝ)) ≤ 1 := by
    have hNinv : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    calc 2 * ν * (1 / (N : ℝ)) ≤ 2 * 1 * (1 / (N : ℝ)) := by
          gcongr
      _ = 2 / (N : ℝ) := by field_simp
      _ ≤ 1 := by
          rw [div_le_one hNpos]
          exact hNge2
  exact h1.trans h2


/-- The `L^r` budget corresponding to `trkX2_gaussMaxMomentBound r V`. -/
noncomputable def trkX2_gaussMomentBudget (r V : ℝ) : ℝ :=
  (trkX2_gaussMaxMomentBound r V) ^ (1 / r)

/-- The Gaussian `L^r` budget is nonnegative. -/
lemma trkX2_gaussMomentBudget_nonneg {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    0 ≤ trkX2_gaussMomentBudget r V :=
  Real.rpow_nonneg (trkX2_gaussMaxMomentBound_nonneg hr hV) _

/-- The `r`-th power of the Gaussian budget is the moment constant. -/
lemma trkX2_gaussMomentBudget_rpow {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    (trkX2_gaussMomentBudget r V) ^ r = trkX2_gaussMaxMomentBound r V := by
  unfold trkX2_gaussMomentBudget
  have hB := trkX2_gaussMaxMomentBound_nonneg hr hV
  rw [← Real.rpow_mul hB]
  have hmul : (1 / r) * r = 1 := by
    field_simp [ne_of_gt (by linarith : 0 < r)]
  rw [hmul, Real.rpow_one]

/-- `lpNorm` bound from an `r`-th moment bound with budget `B`. -/
lemma trkX2_lpNorm_le_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {r : ℝ} (hr : 1 ≤ r) {f : Ω → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ ω, f ω ^ r ∂P ≤ ENNReal.ofReal (B ^ r)) :
    lpNorm P r f ≤ ENNReal.ofReal B := by
  unfold lpNorm
  have hpow := ENNReal.rpow_le_rpow h (show 0 ≤ (1 : ℝ) / r by positivity)
  refine hpow.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB r) (by positivity)]
  congr 1
  rw [← Real.rpow_mul hB]
  have hmul : r * (1 / r) = 1 := by
    field_simp [ne_of_gt (by linarith : 0 < r)]
  rw [hmul, Real.rpow_one]

/-- `lpNorm` bound for the continuous supremum of a path functional. -/
theorem trkX2_supOn_lpNorm {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (hC : 0 ≤ C) {T : ℝ} (hTnn : (Tnn : ℝ) = T)
    (hTpos : 0 < T) (hCpos : 0 < C) {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    lpNorm P r (trkX2_supOn M T) ≤ ENNReal.ofReal (trkX2_gaussMomentBudget r (C * T)) := by
  have hCTpos : 0 < C * T := mul_pos hCpos hTpos
  have hmom := trkX2_supOn_moment h hC hTnn hTpos hCpos hr hcont
  have hbud : (trkX2_gaussMomentBudget r (C * T)) ^ r =
      trkX2_gaussMaxMomentBound r (C * T) :=
    trkX2_gaussMomentBudget_rpow hr hCTpos
  exact trkX2_lpNorm_le_of_lintegral_le P hr (trkX2_gaussMomentBudget_nonneg hr hCTpos)
    (by simpa [hbud] using hmom)

/-- `lpNorm` bound for the `sqrt(H_J)` martingale term. -/
theorem trkX2_martHJ_supOn_lpNorm
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {J : Finset (Fin N)} {Z : Config N × Noise N → ℝ → Config N}
    {T : ℝ} (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z) 2)
    {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω) (Icc 0 T)) :
    lpNorm P r (trkX2_supOn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z) T)
      ≤ ENNReal.ofReal (trkX2_gaussMomentBudget r (2 * T)) :=
  trkX2_supOn_lpNorm h (by norm_num) hTnn hTpos (by norm_num) hr hcont

/-- `lpNorm` bound for the `sqrt(1+E)` martingale term. -/
theorem trkX2_martE_supOn_lpNorm
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {ν : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    {T : ℝ} (hTnn : (Tnn : ℝ) = T) (hTpos : 0 < T)
    (h : trkX2_MartMeshHyp N Tnn P
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) 1)
    {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t =>
      trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc 0 T)) :
    lpNorm P r (trkX2_supOn
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z) T)
      ≤ ENNReal.ofReal (trkX2_gaussMomentBudget r (1 * T)) :=
  trkX2_supOn_lpNorm h (by norm_num) hTnn hTpos (by norm_num) hr hcont

end VPFPChaos.Tracking.X2
