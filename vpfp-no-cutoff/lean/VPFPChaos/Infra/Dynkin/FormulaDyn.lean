module

public import VPFPChaos.Infra.Dynkin.FormulaJ1

/-!
# The killed Dynkin formula (D9): pathwise pieces

Helper lemmas for the telescoping argument: measurability and bounds of the path functions,
the per-step Riemann identity (from `integral_stepPoly`), and the bound on the cell sum.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open Classical

variable {U : Type*} [MeasurableSpace U]

/-- A sum of `n` terms each bounded by `a / n` is bounded by `a` (for `a ≥ 0`). -/
theorem abs_sum_le_of_terms {x : ℕ → ℝ} (n : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ m, |x m| ≤ a / n) : |∑ m ∈ Finset.range n, x m| ≤ a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ha
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => hx m).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

section Helpers

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}

theorem mesh_ge (s t : ℝ≥0) (n m : ℕ) : s ≤ mesh s t n m := by
  unfold mesh
  exact le_self_add

theorem measurable_psi_path (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (r : ℝ≥0) :
    Measurable fun p : Samp U N => ψ (Z r p) :=
  hψ.contDiff.continuous.measurable.comp ((hS.adapted r).mono (filt_le r) le_rfl)

/-- The cell increment of `exp(-A)` times `ψ` is bounded by `Cc K (t-s) / n`. -/
theorem abs_cell_term_le (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    (n m : ℕ) (p : Samp U N) :
    |(Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
        * ψ (Z (mesh s t n (m + 1)) p)| ≤ Cc * K * ((t : ℝ) - s) / n := by
  have hx : mesh s t n m ≤ mesh s t n (m + 1) := mesh_mono hst (Nat.le_succ m)
  have hd := cell_exp_diff hc p hx
  rw [mesh_diff_real hst n m] at hd
  have hψb := hψ.bound0 (Z (mesh s t n (m + 1)) p)
  have hCc := killRate_nonneg_bound hc p
  have hts : (0 : ℝ) ≤ ((t : ℝ) - s) / n :=
    div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (Nat.cast_nonneg n)
  rw [abs_mul]
  calc |Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p)|
        * |ψ (Z (mesh s t n (m + 1)) p)|
      ≤ (Cc * (((t : ℝ) - s) / n)) * K :=
        mul_le_mul hd hψb (abs_nonneg _) (mul_nonneg hCc hts)
    _ = Cc * K * ((t : ℝ) - s) / n := by ring

/-- The cell sum `∑ (e_{m+1} - e_m) ψ_{m+1}` is bounded uniformly in the mesh. -/
theorem abs_cell_sum_le (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    (n : ℕ) (p : Samp U N) :
    |∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
        * ψ (Z (mesh s t n (m + 1)) p)| ≤ Cc * K * ((t : ℝ) - s) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hCc := killRate_nonneg_bound hc p
  have ha : 0 ≤ Cc * K * ((t : ℝ) - s) :=
    mul_nonneg (mul_nonneg hCc hK) (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))
  exact abs_sum_le_of_terms n ha fun m => abs_cell_term_le hc hψ hst n m p

/-- The Riemann-sum integrand is bounded by the uniform killing-generator bound. -/
theorem abs_riemann_sum_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) (p : Samp U N) :
    |∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ) *
        killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p| ≤
      ((t : ℝ) - s) * (k * K * (M + C + 3 * |σ|)) := by
  have hKg : 0 ≤ (k : ℝ) * K * (M + C + 3 * |σ|) := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
    have hM := hS.M_nonneg
    have hC := hS.C_nonneg
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    positivity
  have ha : 0 ≤ ((t : ℝ) - s) * (k * K * (M + C + 3 * |σ|)) :=
    mul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) hKg
  refine abs_sum_le_of_terms n ha fun m => ?_
  have hk' := killGen_abs_le hS hc hψ ((mesh s t n m : ℝ≥0) : ℝ) p
  have hh : (0 : ℝ) ≤ ((t - s : ℝ≥0) / n : ℝ) := by
    have : (0 : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    positivity
  rw [abs_mul, abs_of_nonneg hh]
  calc ((t - s : ℝ≥0) / n : ℝ) * |killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p|
      ≤ ((t - s : ℝ≥0) / n : ℝ) * (k * K * (M + C + 3 * |σ|)) :=
        mul_le_mul_of_nonneg_left hk' hh
    _ = ((t : ℝ) - s) * (k * K * (M + C + 3 * |σ|)) / n := by
        rw [NNReal.coe_sub hst]
        ring

end Helpers

section Riemann

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}

/-- One drift term: the mean of the weighted step polynomial is the step length times the
mean of the weighted generator. -/
theorem integral_term2_eq [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) {s t : ℝ≥0} {G : Samp U N → ℝ}
    (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) (n m : ℕ) :
    ∫ p, G p * (Real.exp (-A (mesh s t n m) p) * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
          (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)) ∂(Pr ν W)
      = (((t - s) / n : ℝ≥0) : ℝ) * ∫ p, G p * killGen σ ψ ζ Z b A
          ((mesh s t n m : ℝ≥0) : ℝ) p ∂(Pr ν W) := by
  have hGm : Measurable[filt (mesh s t n m)] (fun p => G p * Real.exp (-A (mesh s t n m) p)) :=
    (hG.mono (filt_mono (mesh_ge s t n m)) le_rfl).mul
      (Real.continuous_exp.measurable.comp (hc.A_adapted _).neg)
  have hBd : ∀ p, |G p * Real.exp (-A (mesh s t n m) p)| ≤ |B| := fun p => by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    calc |G p| * Real.exp (-A (mesh s t n m) p) ≤ |G p| :=
          mul_le_of_le_one_right (abs_nonneg _) (expA_bounds hc _ p).2
      _ ≤ B := hB p
      _ ≤ |B| := le_abs_self B
  have key := integral_stepPoly hW hσ hS hψ (mesh s t n m) (((t - s) / n : ℝ≥0)) hGm hBd
  simp only [← mul_assoc] at key ⊢
  refine key.trans ?_
  congr 1
  congr 1
  funext p
  simp only [killGen, live, Real.toNNReal_coe]
  split_ifs <;> ring

/-- The drift term of one step is integrable against a bounded weight. -/
theorem integrable_drift [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ}
    (hGm : Measurable G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) (n m : ℕ) :
    Integrable (fun p => G p * (Real.exp (-A (mesh s t n m) p) * (if
        ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
          stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
            (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0))) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hf : AEStronglyMeasurable (fun p => G p * Real.exp (-A (mesh s t n m) p)) (Pr ν W) :=
    (hGm.mul (Real.continuous_exp.measurable.comp (measurable_A_path hc _).neg)).aestronglyMeasurable
  have hbd : ∀ᵐ p ∂(Pr ν W), ‖G p * Real.exp (-A (mesh s t n m) p)‖ ≤ |B| :=
    ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      calc |G p| * Real.exp (-A (mesh s t n m) p) ≤ |G p| :=
            mul_le_of_le_one_right (abs_nonneg _) (expA_bounds hc _ p).2
        _ ≤ B := hB p
        _ ≤ |B| := le_abs_self B
  have hd : Integrable (fun p => ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p))
      (Pr ν W) :=
    integrable_of_abs_le ((measurable_psi_path hS hψ _).sub (measurable_psi_path hS hψ _))
      (c := 2 * K) fun p => by
        have h1 := hψ.bound0 (Z (mesh s t n (m + 1)) p)
        have h0 := hψ.bound0 (Z (mesh s t n m) p)
        calc |ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)|
            ≤ |ψ (Z (mesh s t n (m + 1)) p)| + |ψ (Z (mesh s t n m) p)| := abs_sub _ _
          _ ≤ 2 * K := by linarith
  have h1 := hd.bdd_mul hf hbd
  have h2 := (integrable_stepRem_path hW hS hψ hσ s t n m).bdd_mul hf hbd
  refine (h1.sub h2).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply]
  unfold stepRem
  ring

/-- The weighted step sum of the killed generator is integrable. -/
theorem integrable_sumJ1 [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hσ : 0 ≤ σ)
    (hc : KillRate ζ c Cc A) (s t : ℝ≥0) (n : ℕ) :
    Integrable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      Real.exp (-A (mesh s t n m) p) * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) (Pr ν W) := by
  refine integrable_finsetSum _ fun m _ => ?_
  refine (integrable_stepRem_path hW hS hψ hσ s t n m).bdd_mul
    (measurable_expA_path hc (mesh s t n m)).aestronglyMeasurable (c := 1)
    (ae_of_all _ fun p => ?_)
  obtain ⟨he0, he1⟩ := expA_bounds hc (mesh s t n m) p
  rw [Real.norm_eq_abs, abs_of_nonneg he0]
  exact he1

/-- The pointwise telescoping split of the killed-weight increment over `[s, t]`. -/
theorem pointwise_split (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) (s t : ℝ≥0) (n : ℕ) (G : Samp U N → ℝ) (p : Samp U N) :
    G p * (Real.exp (-A (mesh s t n n) p) * ψ (Z (mesh s t n n) p)
        - Real.exp (-A (mesh s t n 0) p) * ψ (Z (mesh s t n 0) p))
      = G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
            * stepRem hk σ ζ Z b (ψ := ψ) s t n m p)
        + G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p) * (if
            ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
              stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
                (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0))
        + G p * (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
            - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)) := by
  have hsum : ∑ m ∈ Finset.range n,
      (Real.exp (-A (mesh s t n (m + 1)) p) * ψ (Z (mesh s t n (m + 1)) p)
        - Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n m) p))
      = Real.exp (-A (mesh s t n n) p) * ψ (Z (mesh s t n n) p)
        - Real.exp (-A (mesh s t n 0) p) * ψ (Z (mesh s t n 0) p) :=
    Finset.sum_range_sub (fun m => Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n m) p)) n
  have hT : ∑ m ∈ Finset.range n,
      (Real.exp (-A (mesh s t n (m + 1)) p) * ψ (Z (mesh s t n (m + 1)) p)
        - Real.exp (-A (mesh s t n m) p) * ψ (Z (mesh s t n m) p))
      = ∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n m) p)
            * stepRem hk σ ζ Z b (ψ := ψ) s t n m p
          + Real.exp (-A (mesh s t n m) p) * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
              stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
                (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)
          + (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
            * ψ (Z (mesh s t n (m + 1)) p)) :=
    Finset.sum_congr rfl fun m _ => telescope_pointwise s t n m p
  rw [← hsum, hT, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

end Riemann

section Limits

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}

/-- Summing the drift terms over the mesh gives the Riemann sum of the killed generator. -/
theorem integral_riemann_split [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ}
    (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) (n : ℕ) :
    ∫ p, G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p) * (if
        ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
          stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
            (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)) ∂(Pr ν W)
      = ∫ p, G p * (∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ) * killGen σ ψ ζ Z b A
          ((mesh s t n m : ℝ≥0) : ℝ) p) ∂(Pr ν W) := by
  have hGm : Measurable G := hG.mono (filt_le s) le_rfl
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun m _ => integrable_drift hW hS hσ hψ hc hst hGm hB n m]
  have hRint : ∀ m ∈ Finset.range n, Integrable (fun p => G p * (((t - s : ℝ≥0) / n : ℝ)
      * killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p)) (Pr ν W) := by
    intro m _
    have hkm : Measurable fun p => killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p :=
      (measurable_jointKillGen hS hc hψ).comp (measurable_const.prodMk measurable_id)
    have := hW.isProbabilityMeasure
    refine integrable_of_abs_le (hGm.mul (measurable_const.mul hkm)) (c := |B| *
      (|((t - s : ℝ≥0) / n : ℝ)| * (k * K * (M + C + 3 * |σ|)))) fun p => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((hB p).trans (le_abs_self B))
      (mul_le_mul_of_nonneg_left (killGen_abs_le hS hc hψ _ p) (abs_nonneg _))
      (by positivity) (abs_nonneg _)
  rw [integral_finsetSum _ hRint]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_term2_eq hW hS hσ hψ hc hG hB n m, ← integral_const_mul]
  congr 1
  funext p
  push_cast
  ring

end Limits

section Final

variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} {ψ : (Fin k → Phase) → ℝ}
  {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} {A : ℝ≥0 → Samp U N → ℝ}

/-- The telescoping identity over the mesh, split into the three limit pieces. -/
theorem telescope_integral [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hψ : IsC3b ψ K)
    (hc : KillRate ζ c Cc A) {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ}
    (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) (n : ℕ) :
    ∫ p, G p * (Real.exp (-A (mesh s t n n) p) * ψ (Z (mesh s t n n) p)
        - Real.exp (-A (mesh s t n 0) p) * ψ (Z (mesh s t n 0) p)) ∂(Pr ν W)
      = ∫ p, G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
            * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) ∂(Pr ν W)
        + ∫ p, G p * (∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ) * killGen σ ψ ζ Z b A
            ((mesh s t n m : ℝ≥0) : ℝ) p) ∂(Pr ν W)
        + ∫ p, G p * (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
            - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)) ∂(Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hGm : Measurable G := hG.mono (filt_le s) le_rfl
  have hI1 : Integrable (fun p => G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
      * stepRem hk σ ζ Z b (ψ := ψ) s t n m p)) (Pr ν W) :=
    (integrable_sumJ1 hW hS hψ hσ hc s t n).bdd_mul hGm.aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact (hB p).trans (le_abs_self B))
  have hI2 : Integrable (fun p => G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
      * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
          stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
            (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0))) (Pr ν W) := by
    have he : (fun p => G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
        * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
          stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
            (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)))
        = fun p => ∑ m ∈ Finset.range n, G p * (Real.exp (-A (mesh s t n m) p)
          * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
            stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
              (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)) :=
      funext fun p => Finset.mul_sum _ _ _
    rw [he]
    exact integrable_finsetSum _ fun m _ => integrable_drift hW hS hσ hψ hc hst hGm hB n m
  have hI3 : Integrable (fun p => G p * (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
      - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p))) (Pr ν W) := by
    refine integrable_of_abs_le (hGm.mul (Finset.measurable_sum _ fun m _ =>
      ((measurable_expA_path hc _).sub (measurable_expA_path hc _)).mul
        (measurable_psi_path hS hψ _))) (c := |B| * (Cc * K * ((t : ℝ) - s))) fun p => ?_
    rw [abs_mul]
    exact mul_le_mul ((hB p).trans (le_abs_self B)) (abs_cell_sum_le hc hψ hst n p)
      (abs_nonneg _) (abs_nonneg _)
  have hpt : (fun p => G p * (Real.exp (-A (mesh s t n n) p) * ψ (Z (mesh s t n n) p)
        - Real.exp (-A (mesh s t n 0) p) * ψ (Z (mesh s t n 0) p)))
      = fun p => (G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
            * stepRem hk σ ζ Z b (ψ := ψ) s t n m p)
        + G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p) * (if
            ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
              stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
                (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)))
        + G p * (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
            - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)) :=
    funext fun p => pointwise_split hS hψ hc s t n G p
  have hI12 : Integrable (fun p => G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
      * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) + G p * (∑ m ∈ Finset.range n,
        Real.exp (-A (mesh s t n m) p) * (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
          stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
            (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0))) (Pr ν W) := hI1.add hI2
  rw [hpt, integral_add hI12 hI3, integral_add hI1 hI2]
  rw [integral_riemann_split hW hS hσ hψ hc hst hG hB n]

/-- The Riemann sum of the killed generator, integrated against `G`, converges. -/
theorem tendsto_riemann_integral [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hc : KillRate ζ c Cc A)
    {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ} (hGm : Measurable G) {B : ℝ}
    (hB : ∀ p, |G p| ≤ B) :
    Tendsto (fun n : ℕ => ∫ p, G p * (∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ)
        * killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p) ∂(Pr ν W)) atTop
      (𝓝 (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), killGen σ ψ ζ Z b A u p) ∂(Pr ν W))) := by
  have := hW.isProbabilityMeasure
  have hB' : ∀ p, |G p| ≤ max B 0 := fun p => (hB p).trans (le_max_left _ _)
  refine tendsto_integral_of_dominated_convergence
    (fun _ => max B 0 * (((t : ℝ) - s) * (k * K * (M + C + 3 * |σ|)))) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun p => ?_)
    (ae_of_all _ fun p => (tendsto_killGen_riemann hS hc hψ hst p).const_mul (G p))
  · exact (hGm.mul (Finset.measurable_sum _ fun m _ => measurable_const.mul
      ((measurable_jointKillGen hS hc hψ).comp (measurable_const.prodMk measurable_id)))
      ).aestronglyMeasurable
  · show ‖G p * ∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ)
        * killGen σ ψ ζ Z b A ((mesh s t n m : ℝ≥0) : ℝ) p‖
      ≤ max B 0 * (((t : ℝ) - s) * (k * K * (M + C + 3 * |σ|)))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB' p) (abs_riemann_sum_le hS hc hψ hst n p) (abs_nonneg _)
      (le_max_right _ _)

/-- The cell sum integrated against `G` converges to the cell integral of `gamF phiR`. -/
theorem tendsto_cell_integral [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (hc : KillRate ζ c Cc A)
    {s t : ℝ≥0} (hst : s < t) {G : Samp U N → ℝ} (hGm : Measurable G) {B : ℝ}
    (hB : ∀ p, |G p| ≤ B) :
    Tendsto (fun n : ℕ => ∫ p, G p * (∑ m ∈ Finset.range n,
        (Real.exp (-A (mesh s t n (m + 1)) p) - Real.exp (-A (mesh s t n m) p))
          * ψ (Z (mesh s t n (m + 1)) p)) ∂(Pr ν W)) atTop
      (𝓝 (∫ p, G p * (-∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p) ∂(Pr ν W))) := by
  have := hW.isProbabilityMeasure
  refine tendsto_integral_of_dominated_convergence
    (fun _ => max B 0 * (Cc * K * ((t : ℝ) - s))) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun p => ?_)
    (ae_of_all _ fun p => (tendsto_cell_sum hc hψ hS hst p).const_mul (G p))
  · exact (hGm.mul (Finset.measurable_sum _ fun m _ =>
      ((measurable_expA_path hc _).sub (measurable_expA_path hc _)).mul
        (measurable_psi_path hS hψ _))).aestronglyMeasurable
  · show ‖G p * ∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
        - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)‖
      ≤ max B 0 * (Cc * K * ((t : ℝ) - s))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hB p).trans (le_max_left _ _)) (abs_cell_sum_le hc hψ hst.le n p)
      (abs_nonneg _) (le_max_right _ _)

/-- The killed generator, as a function of the time variable, is measurable and bounded. -/
theorem measurable_killInt (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable fun p : Samp U N => ∫ u in (s : ℝ)..(t : ℝ), killGen σ ψ ζ Z b A u p :=
  measurable_intervalIntegral_path (measurable_jointKillGen hS hc hψ) (NNReal.coe_le_coe.2 hst)

theorem abs_killInt_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) (p : Samp U N) :
    |∫ u in (s : ℝ)..(t : ℝ), killGen σ ψ ζ Z b A u p|
      ≤ (k * K * (M + C + 3 * |σ|)) * ((t : ℝ) - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (s : ℝ)) (b := (t : ℝ)) (C := k * K * (M + C + 3 * |σ|))
    (f := fun u => killGen σ ψ ζ Z b A u p)
    (ae_of_all _ fun u _ => by
      rw [Real.norm_eq_abs]
      exact killGen_abs_le hS hc hψ u p)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at h
  exact h

theorem intervalIntegrable_killGen (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (p : Samp U N) (x y : ℝ) :
    IntervalIntegrable (fun u : ℝ => killGen σ ψ ζ Z b A u p) volume x y :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := k * K * (M + C + 3 * |σ|)))
    ((measurable_jointKillGen hS hc hψ).comp
      (measurable_id.prodMk (measurable_const (a := p)))).aestronglyMeasurable
    (ae_of_all _ fun u => by
      show ‖killGen σ ψ ζ Z b A u p‖ ≤ k * K * (M + C + 3 * |σ|)
      rw [Real.norm_eq_abs]
      exact killGen_abs_le hS hc hψ u p)

theorem measurable_gamphi_joint (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) :
    Measurable fun q : ℝ × Samp U N => gamF ζ c q.1 q.2 * phiR A Z ψ q.1 q.2 :=
  (Measurable.ite (measurableSet_jointLive hS) (measurable_jointC hc) measurable_const).mul
    ((Real.continuous_exp.measurable.comp (measurable_jointA hc).neg).mul
      (hψ.contDiff.continuous.measurable.comp (measurable_jointZ hS)))

theorem abs_gamphi_le (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) (u : ℝ) (p : Samp U N) :
    |gamF ζ c u p * phiR A Z ψ u p| ≤ Cc * K := by
  unfold phiR
  have he := (expA_bounds hc u.toNNReal p).2
  have he0 := (expA_bounds hc u.toNNReal p).1
  have hC := killRate_nonneg_bound hc p
  have hψb := hψ.bound0 (Z u.toNNReal p)
  have hin : |Real.exp (-A u.toNNReal p) * ψ (Z u.toNNReal p)| ≤ K := by
    rw [abs_mul, abs_of_nonneg he0]
    calc Real.exp (-A u.toNNReal p) * |ψ (Z u.toNNReal p)| ≤ 1 * K :=
          mul_le_mul he hψb (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  rw [abs_mul]
  exact mul_le_mul (gamF_abs_le hc u p) hin (abs_nonneg _) hC

theorem abs_gamphi_int_le (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    (p : Samp U N) :
    |∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p| ≤ Cc * K * ((t : ℝ) - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (s : ℝ)) (b := (t : ℝ)) (C := Cc * K)
    (f := fun u => gamF ζ c u p * phiR A Z ψ u p)
    (ae_of_all _ fun u _ => by
      rw [Real.norm_eq_abs]
      exact abs_gamphi_le hc hψ u p)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at h
  exact h

theorem intervalIntegrable_gamphi (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (p : Samp U N) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => gamF ζ c u p * phiR A Z ψ u p) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cc * K))
    ((measurable_gamF hc p).mul (phiR_continuous hS hc hψ p).measurable).aestronglyMeasurable
    (ae_of_all _ fun u => by
      show ‖gamF ζ c u p * phiR A Z ψ u p‖ ≤ Cc * K
      rw [Real.norm_eq_abs]
      exact abs_gamphi_le hc hψ u p)

/-- The interval integral of the killed generator minus the cell term is the integral of the
live-indicator form of the blueprint integrand. -/
theorem integral_split_eq (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) (p : Samp U N) (s t : ℝ) :
    (∫ u in s..t, killGen σ ψ ζ Z b A u p) + -(∫ u in s..t, gamF ζ c u p * phiR A Z ψ u p)
      = ∫ u in s..t, (if live (ζ p) u then Real.exp (-A u.toNNReal p)
          * (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
          else 0) := by
  have hg : IntervalIntegrable (fun u : ℝ => -(gamF ζ c u p * phiR A Z ψ u p)) volume s t :=
    (intervalIntegrable_gamphi hS hc hψ p s t).neg
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add
    (intervalIntegrable_killGen hS hc hψ p s t) hg]
  congr 1
  funext u
  simp only [killGen, gamF, phiR]
  split_ifs <;> ring

theorem measurable_gamphi_int (hS : StoppedSys hk σ ν W ζ Z b C M) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable fun p : Samp U N => ∫ u in (s : ℝ)..(t : ℝ), gamF ζ c u p * phiR A Z ψ u p :=
  measurable_intervalIntegral_path (measurable_gamphi_joint hS hc hψ) (NNReal.coe_le_coe.2 hst)

/-- The killed Dynkin formula (D9) for a probability measure and `s < t`. -/
theorem dynkin_killed_lt [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s < t) {G : Samp U N → ℝ}
    (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
      - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), if live (ζ p) u then Real.exp (-A u.toNNReal p)
          * (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
          else 0) ∂(Pr ν W) := by
  have := hW.isProbabilityMeasure
  have hle : s ≤ t := hst.le
  have hGm : Measurable G := hG.mono (filt_le s) le_rfl
  have hint : ∀ r : ℝ≥0,
      Integrable (fun p => G p * (Real.exp (-A r p) * ψ (Z r p))) (Pr ν W) := by
    intro r
    refine integrable_of_abs_le (hGm.mul ((Real.continuous_exp.measurable.comp
      (measurable_A_path hc r).neg).mul (measurable_psi_path hS hψ r)))
      (c := |B| * (1 * K)) fun p => ?_
    have he := (expA_bounds hc r p).2
    have hψb := hψ.bound0 (Z r p)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos (-A r p)).le]
    exact mul_le_mul ((hB p).trans (le_abs_self B))
      (mul_le_mul he hψb (abs_nonneg _) zero_le_one) (by positivity) (abs_nonneg B)
  have hL : ∀ n : ℕ, 0 < n → ∫ p, G p * (Real.exp (-A (mesh s t n n) p)
        * ψ (Z (mesh s t n n) p) - Real.exp (-A (mesh s t n 0) p) * ψ (Z (mesh s t n 0) p))
        ∂(Pr ν W)
      = (∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W))
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W) := by
    intro n hn
    rw [mesh_last s t hn hle, mesh_zero]
    simp only [mul_sub]
    exact integral_sub (hint t) (hint s)
  have hsum := ((tendsto_J1 hW hS hψ hσ hc hle hB).add
    (tendsto_riemann_integral hW hS hψ hc hle hGm hB)).add
    (tendsto_cell_integral hW hS hψ hc hst hGm hB)
  have hfg : (fun n : ℕ => ∫ p, G p * (∑ m ∈ Finset.range n, Real.exp (-A (mesh s t n m) p)
        * stepRem hk σ ζ Z b (ψ := ψ) s t n m p) ∂(Pr ν W)
      + ∫ p, G p * (∑ m ∈ Finset.range n, ((t - s : ℝ≥0) / n : ℝ) * killGen σ ψ ζ Z b A
          ((mesh s t n m : ℝ≥0) : ℝ) p) ∂(Pr ν W)
      + ∫ p, G p * (∑ m ∈ Finset.range n, (Real.exp (-A (mesh s t n (m + 1)) p)
          - Real.exp (-A (mesh s t n m) p)) * ψ (Z (mesh s t n (m + 1)) p)) ∂(Pr ν W))
      =ᶠ[atTop] fun _ => (∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W))
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [← telescope_integral hW hS hσ hψ hc hle hG hB n, hL n hn]
  have heq := tendsto_nhds_unique_of_eventuallyEq hsum tendsto_const_nhds hfg
  rw [zero_add] at heq
  rw [← heq]
  have hXm := measurable_killInt hS hc hψ hle
  have hYm := measurable_gamphi_int hS hc hψ hle
  have hi1 : Integrable (fun p => G p * ∫ u in (s : ℝ)..(t : ℝ), killGen σ ψ ζ Z b A u p)
      (Pr ν W) := by
    refine integrable_of_abs_le (hGm.mul hXm)
      (c := |B| * ((k * K * (M + C + 3 * |σ|)) * ((t : ℝ) - s))) fun p => ?_
    rw [abs_mul]
    exact mul_le_mul ((hB p).trans (le_abs_self B)) (abs_killInt_le hS hc hψ hle p)
      (abs_nonneg _) (abs_nonneg _)
  have hi2 : Integrable (fun p => G p * -(∫ u in (s : ℝ)..(t : ℝ),
      gamF ζ c u p * phiR A Z ψ u p)) (Pr ν W) := by
    refine integrable_of_abs_le (hGm.mul hYm.neg)
      (c := |B| * (Cc * K * ((t : ℝ) - s))) fun p => ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul ((hB p).trans (le_abs_self B)) (abs_gamphi_int_le hc hψ hle p)
      (abs_nonneg _) (abs_nonneg _)
  rw [← integral_add hi1 hi2]
  congr 1
  funext p
  rw [← mul_add, integral_split_eq hS hc hψ p (s : ℝ) (t : ℝ)]

/-- The killed Dynkin formula (D9) for a probability measure and `s ≤ t`. -/
theorem dynkin_killed_prob [IsProbabilityMeasure ν] (hW : IsWienerMeasure W)
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ) (hc : KillRate ζ c Cc A)
    (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t) {G : Samp U N → ℝ}
    (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
      - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ), if live (ζ p) u then Real.exp (-A u.toNNReal p)
          * (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p) - c u.toNNReal p * ψ (Z u.toNNReal p))
          else 0) ∂(Pr ν W) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · exact dynkin_killed_lt hW hS hσ hc hψ hlt hG hB

end Final

end VPFPChaos.Dynkin
