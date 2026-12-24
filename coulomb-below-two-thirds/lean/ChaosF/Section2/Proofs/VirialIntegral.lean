module

public import ChaosF.Section2.Proofs.VirialCore

/-! # Part F, Section 2: continuity of the pair rates and the integrated transport bound (node F-V1)

`vr_core_integral` integrates `vr_pointwise` over `[a,b]` (Part D's `virial_array_rate` bookkeeping); the one-variable
reused lemmas are those of `RepulsiveChaos` (`virialPairTest_bound`, `virialPairTest_deriv`, `virial_active_integral_bound`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open RepulsiveChaos

lemma vr_sat_cont {a : ℝ} (ha : 0 < a) : Continuous (virialSat a) := by
  unfold virialSat
  exact continuous_id.div (continuous_const.add continuous_abs) (fun y => by positivity)

lemma vr_satD_cont {a : ℝ} (ha : 0 < a) : Continuous (virialSatDeriv a) := by
  unfold virialSatDeriv
  exact continuous_const.div ((continuous_const.add continuous_abs).pow 2) (fun y => by positivity)

/-- The pair rate along continuous paths of positions, velocities and accelerations. -/
lemma vr_rate_cont {η ε U : ℝ} (hη : 0 < η) (hε : 0 < ε) (hU : 0 < U) (x w a : ℝ → Pos)
    (hx : Continuous x) (hw : Continuous w) (ha : Continuous a) :
    Continuous fun t => virialPairRate η ε U (x t) (w t) (a t) := by
  unfold virialPairRate
  refine continuous_finsetSum _ fun j _ => ?_
  have hxj : Continuous fun t => x t j := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hx
  have hwj : Continuous fun t => w t j := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hw
  have haj : Continuous fun t => a t j := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp ha
  have hPhiD : Continuous fun t => virialPhiD η ε (x t j) :=
    ((vr_satD_cont hη).comp hxj).add ((vr_satD_cont hε).comp hxj)
  have hPhi : Continuous fun t => virialPhi η ε (x t j) :=
    ((vr_sat_cont hη).comp hxj).add ((vr_sat_cont hε).comp hxj)
  have hPsi : Continuous fun t => virialPsi U (w t j) :=
    continuous_const.mul ((vr_sat_cont hU).comp hwj)
  have hPsiD : Continuous fun t => virialPsiD U (w t j) :=
    continuous_const.mul ((vr_satD_cont hU).comp hwj)
  exact ((hPhiD.mul hwj).mul hPsi).add ((hPhi.mul hPsiD).mul haj)

/-- Real algebra of the integrated bound. -/
lemma vr_key_algebra {Cb s k U Ee I J O : ℝ} (hCb : 0 < Cb) (hs : 0 < s) (hk : 1 ≤ k) (hUdef : U = 24 / vr_c Cb * k * s)
    (h1 : O ≤ I) (h2 : vr_c Cb / 2 * I ≤ J + 12 * k * Ee) (h3 : J ≤ 12 * U * k ^ 2) (h4 : 0 ≤ Ee) :
    O ≤ 24 * (24 / vr_c Cb) / vr_c Cb * (k ^ 3 * s + k * Ee) := by
  have hc := vr_c_pos hCb
  have hcle := vr_c_le hCb
  have hM : 1 ≤ 24 / vr_c Cb := by rw [le_div_iff₀ hc]; linarith [hcle.1]
  have h2' : vr_c Cb / 2 * I ≤ 12 * U * k ^ 2 + 12 * k * Ee := by linarith
  have hI : I ≤ 2 / vr_c Cb * (12 * U * k ^ 2 + 12 * k * Ee) := by
    calc I = 2 / vr_c Cb * (vr_c Cb / 2 * I) := by field_simp
      _ ≤ 2 / vr_c Cb * (12 * U * k ^ 2 + 12 * k * Ee) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
  rw [hUdef] at hI
  have e1 : 2 / vr_c Cb * (12 * (24 / vr_c Cb * k * s) * k ^ 2 + 12 * k * Ee) =
      576 / (vr_c Cb) ^ 2 * (k ^ 3 * s) + 24 / vr_c Cb * (k * Ee) := by
    field_simp; ring
  have e2 : 24 * (24 / vr_c Cb) / vr_c Cb * (k ^ 3 * s + k * Ee) =
      576 / (vr_c Cb) ^ 2 * (k ^ 3 * s) + 576 / (vr_c Cb) ^ 2 * (k * Ee) := by
    field_simp; ring
  have hk3 : 0 ≤ k ^ 3 * s := by positivity
  have hkE : 0 ≤ k * Ee := by positivity
  have hle : 24 / vr_c Cb * (k * Ee) ≤ 576 / (vr_c Cb) ^ 2 * (k * Ee) := by
    have : 24 / vr_c Cb ≤ 576 / (vr_c Cb) ^ 2 := by
      rw [div_le_div_iff₀ hc (by positivity)]
      nlinarith [hcle.1]
    exact mul_le_mul_of_nonneg_right this hkE
  rw [e2]
  linarith [h1, hI, e1, hle]

theorem vr_core_integral {N : ℕ} (Cb η ε U s k : ℝ) (entry : Fin N → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hCb : 0 < Cb) (hη : 0 < η) (hε : 0 < ε) (hs : 0 < s) (hk : 1 ≤ k)
    (hUdef : U = 24 / vr_c Cb * k * s)
    (X V Acc ext : ℝ → Fin N → Pos) (F : ℝ → Fin N → Fin N → ℝ)
    (hXc : ∀ i, Continuous fun t => X t i) (hVc : ∀ i, Continuous fun t => V t i)
    (hAc : ∀ i, Continuous fun t => Acc t i)
    (hXd : ∀ i t, HasDerivAt (fun u => X u i) (V t i) t)
    (hVd : ∀ i t, HasDerivAt (fun u => V u i) (Acc t i) t)
    (hsep : ∀ t ∈ Icc a b, ∀ i j, i ≠ j → η ≤ ‖X t i - X t j‖)
    (hF0 : ∀ t i j, 0 ≤ F t i j) (hFs : ∀ t i j, F t i j = F t j i) (hFd : ∀ t i, F t i i = 0)
    (hFc : ∀ i j, Continuous fun t => F t i j)
    (hcap : ∀ t i j, F t i j ≤ Cb * s ^ 2 * ε / (ε + ‖X t i - X t j‖) ^ 2)
    (hacc : ∀ t i, Acc t i = (∑ l ∈ activeLabels entry t, (F t i l / ‖X t i - X t l‖) • (X t i - X t l)) + ext t i)
    (hcard : ∀ t ∈ Icc a b, ((activeLabels entry t).card : ℝ) ≤ k)
    (hEi : IntegrableOn (fun t => ∑ i ∈ activeLabels entry t, ‖ext t i‖) (Icc a b)) :
    (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
        F t i j * (1 + ‖V t i - V t j‖ / s)) ≤
      24 * (24 / vr_c Cb) / vr_c Cb * ((k : ℝ) ^ 3 * s + k * ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ‖ext t i‖) := by
  have hU : 0 < U := by rw [hUdef]; have := vr_c_pos hCb; positivity
  have hpoint : ∀ t ∈ Icc a b,
      (vr_c Cb / 2) * (∑ i ∈ activeLabels entry t, ∑ j ∈ activeLabels entry t, F t i j * (1 + ‖V t i - V t j‖ / s)) ≤
        (∑ i ∈ activeLabels entry t, ∑ j ∈ activeLabels entry t,
            virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j)) +
          12 * k * ∑ i ∈ activeLabels entry t, ‖ext t i‖ := by
    intro t ht
    exact vr_pointwise Cb η ε U s k (activeLabels entry t) (X t) (V t) (Acc t) (ext t) (F t)
      hCb hη hε hs hk (hcard t ht) hUdef (hF0 t) (hFs t) (hFd t)
      (fun i l hne => hsep t ht i l hne) (hcap t) (hacc t)
  have hWc : ∀ i j, Continuous fun t => F t i j * (1 + ‖V t i - V t j‖ / s) := fun i j =>
    (hFc i j).mul (continuous_const.add (((hVc i).sub (hVc j)).norm.div_const _))
  have hDc : ∀ i j, Continuous fun t => virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j) :=
    fun i j => vr_rate_cont hη hε hU (fun t => X t i - X t j) (fun t => V t i - V t j)
      (fun t => Acc t i - Acc t j) ((hXc i).sub (hXc j)) ((hVc i).sub (hVc j)) ((hAc i).sub (hAc j))
  have hWi := virial_active_integrable entry a b (fun i j t => F t i j * (1 + ‖V t i - V t j‖ / s)) hWc
  have hRi := virial_active_integrable entry a b
    (fun i j t => virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j)) hDc
  have hrate : (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ activeLabels entry t,
      virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j)) ≤ 12 * U * (k : ℝ) ^ 2 := by
    have h := virial_active_integral_bound entry a b hab U hU.le
      (fun i j t => virialPairTest η ε U (X t i - X t j) (V t i - V t j))
      (fun i j t => virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j))
      (fun i j t => virialPairTest_deriv hη hε hU (fun t => X t i - X t j) (fun t => V t i - V t j)
        (fun t => Acc t i - Acc t j) t ((hXd i t).sub (hXd j t)) ((hVd i t).sub (hVd j t)))
      (fun i j => (hDc i j).continuousOn.integrableOn_compact isCompact_Icc)
      (fun i j t _ => virialPairTest_bound hη hε hU _ _)
    have hkc : ((activeLabels entry b).card : ℝ) ≤ k := hcard b ⟨hab, le_rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkc _) (by positivity))
  have hfI := hWi.const_mul (vr_c Cb / 2)
  have hgI : IntegrableOn (fun t => (∑ i ∈ activeLabels entry t, ∑ j ∈ activeLabels entry t,
      virialPairRate η ε U (X t i - X t j) (V t i - V t j) (Acc t i - Acc t j)) +
        12 * k * ∑ i ∈ activeLabels entry t, ‖ext t i‖) (Icc a b) := hRi.add (hEi.const_mul (12 * k))
  have hmono := setIntegral_mono_on hfI hgI measurableSet_Icc hpoint
  rw [integral_const_mul, integral_add hRi (hEi.const_mul _), integral_const_mul] at hmono
  have hord : (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
        F t i j * (1 + ‖V t i - V t j‖ / s)) ≤
      ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ activeLabels entry t, F t i j * (1 + ‖V t i - V t j‖ / s) := by
    have hm : ∀ i j, IntegrableOn ((Ici (max (entry i) (entry j))).indicator
        (fun t => F t i j * (1 + ‖V t i - V t j‖ / s))) (Icc a b) :=
      fun i j => ((hWc i j).continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
    have hi : IntegrableOn (fun t => ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
        F t i j * (1 + ‖V t i - V t j‖ / s)) (Icc a b) := by
      have heq : (fun t => ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
          F t i j * (1 + ‖V t i - V t j‖ / s)) =
          fun t => ∑ i, ∑ j, if i < j then (Ici (max (entry i) (entry j))).indicator
            (fun t => F t i j * (1 + ‖V t i - V t j‖ / s)) t else 0 := by
        funext t
        simp only [activeLabels, Finset.filter_filter, Finset.sum_filter, Set.indicator_apply, mem_Ici, max_le_iff]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : entry i ≤ t
        · simp only [h, ite_true, true_and]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : entry j ≤ t <;> by_cases h2 : i < j <;> simp [h1, h2]
        · simp [h]
      rw [heq]
      apply integrable_finsetSum
      intro i _
      apply integrable_finsetSum
      intro j _
      by_cases h : i < j
      · simp only [h, ite_true]
        exact hm i j
      · simp [h]
    refine setIntegral_mono_on hi hWi measurableSet_Icc fun t _ => ?_
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun j _ _ => mul_nonneg (hF0 t i j) (by positivity)))
  have hE0 : 0 ≤ ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ‖ext t i‖ :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
  exact vr_key_algebra hCb hs hk hUdef hord hmono hrate hE0

end ChaosF.Proofs
