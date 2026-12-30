module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- One-time dyadic first moment; a logarithmic allowance is enough
for all subsequent power-saving diagonal estimates. -/
theorem central_diag_dyadic_first {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a∈paddedWindow T pad) (hu : u∈paddedWindow T pad) (K : ℕ) (z : Phase) :
    (∫ w,im_A K φ a z w u ∂markLaw f a)≤4*coarseMassK Cf cf*K := by
  let μ := markLaw f a
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  let G := fun (k : ℕ) (w : Phase)=>if im_R φ a z w u≤(1/2:ℝ)^k then (1:ℝ) else 0
  have hGm (k : ℕ) : Measurable (G k) := measurable_const.piecewise (measurableSet_le (ie_R_cont hφ ha hu z).measurable measurable_const) measurable_const
  have hG (k : ℕ) (w : Phase) : 0≤G k w ∧ G k w≤1 := by unfold G; split <;> norm_num
  have hi (k : ℕ) : Integrable (fun w=> (4:ℝ)^(k+1)*G k w) μ :=
    (visit_integrable_bounded μ _ (hGm k) 1 (hG k)).const_mul _
  have he (w : Phase) : im_A K φ a z w u=∑ k∈range K,(4:ℝ)^(k+1)*G k w := by
    unfold im_A
    apply sum_congr rfl
    intro k _
    unfold G
    split <;> ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _=>hi k)]
  calc
    _ ≤ ∑ _k∈range K,4*coarseMassK Cf cf := by
      apply sum_le_sum
      intro k _
      rw [integral_const_mul]
      let y := (1/2:ℝ)^k
      have hy : 0<y := by dsimp [y]; positivity
      have hy1 : y≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hC : 0≤coarseMassK Cf cf := coarseMassK_nonneg Cf cf hf.C_pos.le
      have hmass := central_visit_one_mass hf hφ ha hu hy z
      have hmass' : (∫ w,G k w ∂μ)≤coarseMassK Cf cf*y^2 := hmass.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hy1 (sq_nonneg y)]) hC)
      refine (mul_le_mul_of_nonneg_left hmass' (by positivity)).trans_eq ?_
      calc
        _ = ((4:ℝ)^(k+1)*y^2)*coarseMassK Cf cf := by ring
        _ = _ := by rw [show (4:ℝ)^(k+1)*y^2=4 from ie_weight k]
    _ = _ := by simp [sum_const,nsmul_eq_mul]; ring

/-- Conditional first moment of the full core force, and its mixed
future-hit moment, uniform in the issuing mark. -/
theorem central_diag_force_moments {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N K : ℕ} (hε : 0<E.ε N) (hK : 4/E.ε N≤(2:ℝ)^K)
    {B u₀ : ℝ} (hB : 0≤B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow E.T pad → s ∈ paddedWindow E.T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (E.f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(E.φ s t w).1 - (E.φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {a u : ℝ} (ha : a∈paddedWindow E.T pad) (hu : u∈paddedWindow E.T pad) (z : Phase) :
    let F := fun w=>‖E.K N ((E.φ u a z).1-(E.φ u a w).1)‖
    let μ := markLaw E.f a
    (∫ w,F w ∂μ)≤2*(1+4*coarseMassK Cf cf*K) ∧
    ∀ v∈paddedWindow E.T pad,∀ r : ℝ,0<r→u<v→v-u≤u₀→
      (∫ w,F w*(if im_R E.φ a z w v≤r then (1:ℝ) else 0) ∂μ)≤
        2*(coarseMassK Cf cf*r^3+16*B*K*r^3/(r+(v-u))^2) := by
  intro F μ
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData a ha).1
  let D := fun w=>im_A K E.φ a z w u
  have hDm : Measurable D := by
    unfold D im_A
    exact Finset.measurable_sum _ fun k _=>measurable_const.piecewise (measurableSet_le (ie_R_cont hE.flow ha hu z).measurable measurable_const) measurable_const
  have hDb (w : Phase) : 0≤D w ∧ D w≤∑ k∈range K,(4:ℝ)^(k+1) := by
    unfold D im_A
    exact ⟨sum_nonneg (fun _ _=>by split; positivity; exact le_rfl),sum_le_sum (fun _ _=>by split; exact le_rfl; positivity)⟩
  have hDi := visit_integrable_bounded μ D hDm _ hDb
  have hle (w : Phase) : F w≤2*(1+D w) := coef_core_dyadic hE.cut hε hK _
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ∫ w,2*(1+D w) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        (((integrable_const _).add hDi).const_mul 2) (ae_of_all _ hle)
      _ = 2*(1+∫ w,D w ∂μ) := by rw [integral_const_mul,integral_add (integrable_const _) hDi]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (central_diag_dyadic_first hE.data hE.flow ha hu K z) _) (by norm_num)
  · intro v hv r hr huv hvu
    let H := fun w=>if im_R E.φ a z w v≤r then (1:ℝ) else 0
    have hHm : Measurable H := measurable_const.piecewise (measurableSet_le (ie_R_cont hE.flow ha hv z).measurable measurable_const) measurable_const
    have hHb (w : Phase) : 0≤H w ∧ H w≤1 := by unfold H; split <;> norm_num
    have hHi := visit_integrable_bounded μ H hHm 1 hHb
    have hDHi := visit_integrable_bounded μ (fun w=>D w*H w) (hDm.mul hHm) _
      (fun w=>⟨mul_nonneg (hDb w).1 (hHb w).1,(mul_le_of_le_one_right (hDb w).1 (hHb w).2).trans (hDb w).2⟩)
    change (∫ w,F w*H w ∂μ)≤_
    calc
      _ ≤ ∫ w,2*(H w+D w*H w) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun w=>mul_nonneg (norm_nonneg _) (hHb w).1)
        ((hHi.add hDHi).const_mul 2) (ae_of_all _ fun w=>by nlinarith only [mul_le_mul_of_nonneg_right (hle w) (hHb w).1])
      _ = 2*((∫ w,H w ∂μ)+∫ w,D w*H w ∂μ) := by rw [integral_const_mul,integral_add hHi hDHi]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (central_visit_one_mass hE.data hE.flow ha hv hr z)
        (central_diag_dyadic_mean hE.data hE.flow hB H2 ha hu hv huv hvu hr K z)) (by norm_num)

end ChaosF.Proofs
