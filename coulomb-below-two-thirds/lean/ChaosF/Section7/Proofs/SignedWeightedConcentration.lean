module

public import ChaosF.Section7.Proofs.SignedCenteredPhase
public import ChaosF.Section7.Proofs.SignedPenaltySplit
public import ChaosF.Section7.Proofs.SignedReplaceTail
public import ChaosF.Section7.Proofs.SignedWeightedReplacement

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set
open scoped ENNReal

/-- Conditional concentration of the near quadratic impulse cost at
fixed first-colour receiver marks. The geometry enters only through a
two-sided source-replacement envelope and its integrated second moment.
Every source in the second colour is retained. -/
theorem signed_weighted_quadratic_tail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : ι → Ω → Phase) (hX : ∀ i, Measurable (X i))
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (T : ℝ) (hT : 0 ≤ T) (hcap : ∀ i z, ‖X i z‖ ≤ T)
    (D : Ω → ℝ) (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hDcap : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hDdom : ∀ z, 2*T*(∑ i, π i*‖X i z‖) ≤ D z)
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t) (hvar : (n:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let ν := Measure.pi fun _ : Fin n => μ
    let cost := fun Z : Fin n → Ω => ∑ i, π i * signedHuber T
      ‖∑ j, (X i (Z j)-∫ z, X i z ∂μ)‖
    let M := ∑ i, π i*(2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ)
    ν {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ cost Z} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let ν := Measure.pi fun _ : Fin n => μ
  let Y := fun i (Z : Fin n → Ω) => ∑ j, (X i (Z j)-∫ z, X i z ∂μ)
  let F := fun Z : Fin n → Ω => ∑ i, π i*signedHuber T ‖Y i Z‖
  let M := ∑ i, π i*(2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ)
  have hXi (i : ι) : Integrable (X i) μ := Integrable.of_bound (hX i).aestronglyMeasurable T
    (ae_of_all _ fun z => hcap i z)
  have hXm (i : ι) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hX i).aestronglyMeasurable T (ae_of_all μ fun z => hcap i z)
  have hY (i : ι) : Measurable (Y i) := Finset.measurable_sum _ fun j _ =>
    ((hX i).comp (measurable_pi_apply j)).sub measurable_const
  have hΦ (i : ι) : Measurable (fun Z => signedHuber T ‖Y i Z‖) :=
    (signed_huber_continuous T).measurable.comp (hY i)
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => (hΦ i).const_mul _
  have hMcap (i : ι) : ‖∫ z, X i z ∂μ‖ ≤ T := (norm_integral_le_integral_norm _).trans
    (by simpa using integral_mono (hXi i).norm (integrable_const T) (hcap i))
  have hYcap (i) (Z) : ‖Y i Z‖ ≤ (n:ℝ)*(2*T) := by
    unfold Y
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, (2*T) := Finset.sum_le_sum fun j _ =>
        (norm_sub_le _ _).trans (by linarith [hcap i (Z j),hMcap i])
      _ = _ := by simp [nsmul_eq_mul]
  have hΦ0 (v : Phase) : 0 ≤ signedHuber T ‖v‖ :=
    (sq_nonneg _).trans (signed_huber_bounds T _ hT (norm_nonneg _)).1
  have hΦcap (i) (Z) : signedHuber T ‖Y i Z‖ ≤ ((n:ℝ)*(2*T))^2 :=
    (signed_huber_bounds T _ hT (norm_nonneg _)).2.trans
      (pow_le_pow_left₀ (norm_nonneg _) (hYcap i Z) 2)
  have hFab (Z) : |F Z| ≤ ∑ i, π i*((n:ℝ)*(2*T))^2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hΦ0 _))]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hΦcap i Z) (hπ i)
  have hrep (j : Fin n) (Z Z' : Fin n → Ω) (hZ : ∀ k, k≠j → Z k=Z' k) :
      |F Z-F Z'| ≤ D (Z j)+D (Z' j) :=
    signed_weighted_replace (fun i _ => X i) (fun i _ => ∫ z, X i z ∂μ)
      π hπ (fun x => signedHuber T ‖x‖) (2*T) (by positivity)
      (signed_huber_lipschitz T hT) D (fun _ => hDdom) j Z Z' hZ
  have hμF : ∫ Z, F Z ∂ν ≤ M := by
    have hΦi (i) : Integrable (fun Z => signedHuber T ‖Y i Z‖) ν :=
      Integrable.of_bound (hΦ i).aestronglyMeasurable _
        (ae_of_all _ fun Z => by rw [Real.norm_of_nonneg (hΦ0 _)]; exact hΦcap i Z)
    have hYi (i) : MemLp (Y i) 2 ν :=
      memLp_finsetSum _ fun j _ => ((hXm i).comp_measurePreserving (measurePreserving_eval _ j)).sub (memLp_const _)
    unfold F
    rw [integral_finsetSum Finset.univ (fun i _ => (hΦi i).const_mul _)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hπ i)
    exact (integral_mono (hΦi i) (hYi i).norm.integrable_sq
      (fun Z => (signed_huber_bounds T _ hT (norm_nonneg _)).2)).trans
      (signed_centered_phase_square μ (fun _ : Fin n => X i) (fun _ => hXm i))
  refine (measure_mono (show {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z} ⊆
    {Z | Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z-∫ Z', F Z' ∂ν} from ?_)).trans
      (signed_replace_tail μ D hD b hb hDcap F hF _ hFab hrep V t hV ht hvar)
  intro Z hZ
  change _ ≤ F Z-∫ Z', F Z' ∂ν
  change M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z at hZ
  linarith

end ChaosF.S7
