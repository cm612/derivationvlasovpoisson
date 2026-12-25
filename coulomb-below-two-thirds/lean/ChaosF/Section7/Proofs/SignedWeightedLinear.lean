module

public import ChaosF.Section7.Proofs.SignedCenteredPhase
public import ChaosF.Section7.Proofs.SignedWeightedReplacement
public import ChaosF.Section7.Proofs.SignedReplaceTail
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Linear analogue of the conditional near impulse estimate. In the
restoration rows this uses the Lipschitz constant one, rather than
paying a spurious factor given by the clipping radius. -/
theorem signed_weighted_linear_tail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
    (X : ι → Ω → Phase) (hX : ∀ i, Measurable (X i))
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (T : ℝ) (hT : 0 ≤ T) (hcap : ∀ i z, ‖X i z‖ ≤ T)
    (D : Ω → ℝ) (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hDcap : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hDdom : ∀ z, (∑ i, π i*‖X i z‖) ≤ D z)
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t) (hvar : (n:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let ν := Measure.pi fun _ : Fin n => μ
    let cost := fun Z : Fin n → Ω => ∑ i, π i * ‖∑ j, (X i (Z j)-∫ z, X i z ∂μ)‖
    let M := ∑ i, π i*Real.sqrt (2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ)
    ν {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ cost Z} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let ν := Measure.pi fun _ : Fin n => μ
  let Y := fun i (Z : Fin n → Ω) => ∑ j, (X i (Z j)-∫ z, X i z ∂μ)
  let F := fun Z : Fin n → Ω => ∑ i, π i*‖Y i Z‖
  let M := ∑ i, π i*Real.sqrt (2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ)
  have hXm (i : ι) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hX i).aestronglyMeasurable T (ae_of_all μ fun z => hcap i z)
  have hXi (i : ι) : Integrable (X i) μ := (hXm i).integrable (by norm_num)
  have hY (i : ι) : Measurable (Y i) := Finset.measurable_sum _ fun j _ =>
    ((hX i).comp (measurable_pi_apply j)).sub measurable_const
  have hF : Measurable F := Finset.measurable_sum _ fun i _ => (hY i).norm.const_mul _
  have hMcap (i : ι) : ‖∫ z, X i z ∂μ‖ ≤ T := (norm_integral_le_integral_norm _).trans
    (by simpa using integral_mono (hXi i).norm (integrable_const T) (hcap i))
  have hYcap (i) (Z) : ‖Y i Z‖ ≤ (n:ℝ)*(2*T) := by
    unfold Y
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, (2*T) := Finset.sum_le_sum fun j _ =>
        (norm_sub_le _ _).trans (by linarith [hcap i (Z j),hMcap i])
      _ = _ := by simp [nsmul_eq_mul]
  have hFab (Z) : |F Z| ≤ ∑ i, π i*((n:ℝ)*(2*T)) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (norm_nonneg _))]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hYcap i Z) (hπ i)
  have hrep (j : Fin n) (Z Z' : Fin n → Ω) (hZ : ∀ k, k≠j → Z k=Z' k) :
      |F Z-F Z'| ≤ D (Z j)+D (Z' j) :=
    signed_weighted_replace (fun i _ => X i) (fun i _ => ∫ z, X i z ∂μ)
      π hπ norm 1 zero_le_one (fun x y => by simpa using abs_norm_sub_norm_le x y)
      D (fun _ z => by simpa using hDdom z) j Z Z' hZ
  have hYm (i) : MemLp (Y i) 2 ν :=
    memLp_finsetSum _ fun j _ => ((hXm i).comp_measurePreserving (measurePreserving_eval _ j)).sub (memLp_const _)
  have hYi (i) : Integrable (fun Z => ‖Y i Z‖) ν := ((hYm i).integrable (by norm_num)).norm
  have hμF : ∫ Z, F Z ∂ν ≤ M := by
    unfold F
    rw [integral_finsetSum Finset.univ (fun i _ => (hYi i).const_mul _)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (hπ i)
    have h2 := signed_centered_phase_square μ (fun _ : Fin n => X i) (fun _ => hXm i)
    change (∫ Z, ‖Y i Z‖^2 ∂ν) ≤ 2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ at h2
    have h2' := (Even.convexOn_pow (𝕜:=ℝ) (n:=2) (by decide)).map_integral_le
      (μ:=ν) (f:=fun Z => ‖Y i Z‖) (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ => mem_univ _) (hYi i) (hYm i).norm.integrable_sq
    have hpos : 0 ≤ 2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ :=
      (integral_nonneg fun _ => sq_nonneg _).trans h2
    have hs := Real.sq_sqrt hpos
    have hpos' := Real.sqrt_nonneg (2*∑ _j : Fin n, ∫ z, ‖X i z‖^2 ∂μ)
    change (∫ Z, ‖Y i Z‖ ∂ν)^2 ≤ ∫ Z, ‖Y i Z‖^2 ∂ν at h2'
    exact (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) hpos').mp
      (by rw [hs]; exact h2'.trans h2)
  refine (measure_mono (show {Z | M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z} ⊆
    {Z | Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z-∫ Z', F Z' ∂ν} from ?_)).trans
      (signed_replace_tail μ D hD b hb hDcap F hF _ hFab hrep V t hV ht hvar)
  intro Z hZ
  change _ ≤ F Z-∫ Z', F Z' ∂ν
  change M+Real.sqrt (2*V*t)+(2*b)*t/3 ≤ F Z at hZ
  linarith

end ChaosF.S7
