module

public import RieszChaos.ProofsB.Lead.FamDefs
public import RieszChaos.ProofsB.Lead.MasFour
public import RieszChaos.ProofsB.Lead.MasScalar
public import RieszChaos.ProofsB.I1Compare.Trunc

/-! # Mass expansion for the linearised family (pure Hilbert space) -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma mas_adj_sub_one (U : H →L[ℝ] H) :
    ContinuousLinearMap.adjoint (U - 1) = ContinuousLinearMap.adjoint U - 1 := by
  ext x; simp

lemma mas_famA_apply (U : H →L[ℝ] H) (x : H) :
    (ContinuousLinearMap.adjoint U ∘L U - 1) x =
      ContinuousLinearMap.adjoint (U - 1) ((U - 1) x) + ContinuousLinearMap.adjoint (U - 1) x
        + (U - 1) x := by
  rw [mas_adj_sub_one]
  simp [map_sub]

/-- `⟪A e, e⟫ = ‖(U-1)e‖² + 2⟪(U-1)e, e⟫` for `A = U†U - 1`. -/
lemma mas_inner_famA (U : H →L[ℝ] H) (e : H) :
    ⟪(ContinuousLinearMap.adjoint U ∘L U - 1) e, e⟫_ℝ =
      ‖(U - 1) e‖ ^ 2 + 2 * ⟪(U - 1) e, e⟫_ℝ := by
  rw [mas_famA_apply, inner_add_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
  have hc : ⟪e, (U - 1) e⟫_ℝ = ⟪(U - 1) e, e⟫_ℝ := real_inner_comm _ _
  rw [hc]
  ring

/-- `⟪A e, e⟫ = ‖U e‖² - ‖e‖²`. -/
lemma mas_inner_famA_one (U : H →L[ℝ] H) (e : H) :
    ⟪(ContinuousLinearMap.adjoint U ∘L U - 1) e, e⟫_ℝ = ‖U e‖ ^ 2 - ‖e‖ ^ 2 := by
  have h : (ContinuousLinearMap.adjoint U ∘L U - 1) e = ContinuousLinearMap.adjoint U (U e) - e := by
    simp
  rw [h, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

lemma mas_norm_sub_one_le {U : H →L[ℝ] H} {M : ℝ} (hU : ‖U‖ ≤ M) :
    ‖U - 1‖ ≤ M + 1 := by
  have h1 : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  calc ‖U - 1‖ ≤ ‖U‖ + ‖(1 : H →L[ℝ] H)‖ := norm_sub_le _ _
    _ ≤ M + 1 := by linarith

/-- Integral identity `⟪(U t - 1)x, y⟫ = -∫_0^t ⟪T r (U r x), y⟫`. -/
lemma mas_inner_sub_one_integral (T U : ℝ → H →L[ℝ] H) (t : ℝ) (x y : H)
    (hint : IntervalIntegrable (fun r => T r (U r x)) volume 0 t)
    (heq : U t x = x - ∫ r in (0 : ℝ)..t, T r (U r x)) :
    ⟪(U t - 1) x, y⟫_ℝ = -∫ r in (0 : ℝ)..t, ⟪T r (U r x), y⟫_ℝ := by
  have h1 : (U t - 1) x = -∫ r in (0 : ℝ)..t, T r (U r x) := by
    show U t x - x = -∫ r in (0 : ℝ)..t, T r (U r x)
    rw [heq]; abel
  have h2 : ∫ r in (0 : ℝ)..t, ⟪y, T r (U r x)⟫_ℝ = ⟪y, ∫ r in (0 : ℝ)..t, T r (U r x)⟫_ℝ :=
    ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ y) hint
  rw [h1, inner_neg_left, real_inner_comm, ← h2]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  exact real_inner_comm _ _

/-- The Schatten-4 norm of `R ∘ U` for bounded `U`. -/
lemma mas_schatten4_comp_right {R : H →L[ℝ] H} (hR : IsSchatten4 R) (U : H →L[ℝ] H) :
    ∃ h : IsSchatten4 (R ∘L U), schatten4Norm (R ∘L U) h ≤ ‖U‖ * schatten4Norm R hR := by
  have hRR : IsHilbertSchmidt (ContinuousLinearMap.adjoint R ∘L R) := hR
  obtain ⟨hB, -⟩ := RieszChaos.ProofsB.isHilbertSchmidt_comp_bounded_right
    (ContinuousLinearMap.adjoint R ∘L R) U hRR
  obtain ⟨hC, -⟩ := RieszChaos.ProofsB.isHilbertSchmidt_comp_bounded_left
    (ContinuousLinearMap.adjoint U) ((ContinuousLinearMap.adjoint R ∘L R) ∘L U) hB
  have hEq : ContinuousLinearMap.adjoint (R ∘L U) ∘L (R ∘L U)
      = ContinuousLinearMap.adjoint U ∘L ((ContinuousLinearMap.adjoint R ∘L R) ∘L U) := by
    rw [ContinuousLinearMap.adjoint_comp]
    simp only [ContinuousLinearMap.comp_assoc]
  have hcomp : IsSchatten4 (R ∘L U) := by
    unfold IsSchatten4; rw [hEq]; exact hC
  refine ⟨hcomp, ?_⟩
  have hn1 := (RieszChaos.ProofsB.isHilbertSchmidt_comp_bounded_left
    (ContinuousLinearMap.adjoint U) ((ContinuousLinearMap.adjoint R ∘L R) ∘L U) hB).2 hC
  have hn2 := (RieszChaos.ProofsB.isHilbertSchmidt_comp_bounded_right
    (ContinuousLinearMap.adjoint R ∘L R) U hRR).2 hB
  have hnorm_adj : ‖ContinuousLinearMap.adjoint U‖ = ‖U‖ := norm_adjoint_eq' U
  have hcomp_eq : hsNorm (ContinuousLinearMap.adjoint (R ∘L U) ∘L (R ∘L U)) hcomp
      = hsNorm (ContinuousLinearMap.adjoint U ∘L ((ContinuousLinearMap.adjoint R ∘L R) ∘L U)) hC :=
    hsNorm_congr_op hEq hcomp hC
  have hs2 : hsNorm (ContinuousLinearMap.adjoint R ∘L R) hRR = schatten4Norm R hR ^ 2 := by
    unfold schatten4Norm
    rw [Real.sq_sqrt (hsNorm_nonneg _ hRR)]
  have hnn : 0 ≤ hsNorm (ContinuousLinearMap.adjoint R ∘L R) hRR := hsNorm_nonneg _ hRR
  have hbd : hsNorm (ContinuousLinearMap.adjoint (R ∘L U) ∘L (R ∘L U)) hcomp
      ≤ (‖U‖ * schatten4Norm R hR) ^ 2 := by
    rw [hcomp_eq]
    have hU0 : 0 ≤ ‖U‖ := norm_nonneg _
    calc hsNorm (ContinuousLinearMap.adjoint U ∘L ((ContinuousLinearMap.adjoint R ∘L R) ∘L U)) hC
        ≤ ‖ContinuousLinearMap.adjoint U‖ *
            hsNorm ((ContinuousLinearMap.adjoint R ∘L R) ∘L U) hB := hn1
      _ ≤ ‖ContinuousLinearMap.adjoint U‖ * (‖U‖ * hsNorm (ContinuousLinearMap.adjoint R ∘L R) hRR) :=
          mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)
      _ = (‖U‖ * schatten4Norm R hR) ^ 2 := by
          rw [hnorm_adj, hs2]; ring
  unfold schatten4Norm
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg (norm_nonneg _) (schatten4Norm_nonneg R hR), hbd⟩

/-- Finite Cauchy-Schwarz for a Hilbert-Schmidt operator along a basis. -/
lemma mas_cs_hs {ι : Type*} (b : HilbertBasis ι ℝ H) (l : ι → ℝ) {Y : H →L[ℝ] H}
    (hY : IsHilbertSchmidt Y) (F : Finset ι) :
    ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ≤ √(∑ i ∈ F, l i ^ 4) * hsNorm Y hY := by
  have hsum : Summable (fun i => ‖Y (b i)‖ ^ 2) := ps_IsHilbertSchmidt_summable_along hY b
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt F (fun i => l i ^ 2) (fun i => ‖Y (b i)‖)
  have e1 : ∑ i ∈ F, (l i ^ 2) ^ 2 = ∑ i ∈ F, l i ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsq : ∑ i ∈ F, ‖Y (b i)‖ ^ 2 ≤ hsNorm Y hY ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b hY]
    exact Summable.sum_le_tsum F (fun i _ => sq_nonneg _) hsum
  have h2 : √(∑ i ∈ F, ‖Y (b i)‖ ^ 2) ≤ hsNorm Y hY := by
    rw [Real.sqrt_le_left (hsNorm_nonneg _ hY)]
    exact hsq
  rw [e1] at hcs
  calc ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ≤ √(∑ i ∈ F, l i ^ 4) * √(∑ i ∈ F, ‖Y (b i)‖ ^ 2) := hcs
    _ ≤ √(∑ i ∈ F, l i ^ 4) * hsNorm Y hY :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)


lemma mas_cs_s4_sq {ι : Type*} (b : HilbertBasis ι ℝ H) (l : ι → ℝ) {Y : H →L[ℝ] H}
    (hY : IsSchatten4 Y) (F : Finset ι) :
    ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ^ 2 ≤ √(∑ i ∈ F, l i ^ 4) * schatten4Norm Y hY ^ 2 := by
  obtain ⟨h4, hs4⟩ := mas_four_sum b hY
  have hcs : ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ^ 2
      ≤ √(∑ i ∈ F, (l i ^ 2) ^ 2) * √(∑ i ∈ F, (‖Y (b i)‖ ^ 2) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt F (fun i => l i ^ 2) (fun i => ‖Y (b i)‖ ^ 2)
  have e1 : ∑ i ∈ F, (l i ^ 2) ^ 2 = ∑ i ∈ F, l i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ F, (‖Y (b i)‖ ^ 2) ^ 2 = ∑ i ∈ F, ‖Y (b i)‖ ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at hcs
  have hsF : ∑ i ∈ F, ‖Y (b i)‖ ^ 4 ≤ schatten4Norm Y hY ^ 4 :=
    (Summable.sum_le_tsum F (fun i _ => by positivity) h4).trans hs4
  have h2 : √(∑ i ∈ F, ‖Y (b i)‖ ^ 4) ≤ schatten4Norm Y hY ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨sq_nonneg _, ?_⟩
    have : (schatten4Norm Y hY ^ 2) ^ 2 = schatten4Norm Y hY ^ 4 := by ring
    rw [this]; exact hsF
  exact hcs.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

lemma mas_cs_s4 {ι : Type*} (b : HilbertBasis ι ℝ H) (l : ι → ℝ) {Y : H →L[ℝ] H}
    (hY : IsSchatten4 Y) (F : Finset ι) :
    ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ≤
      √(∑ i ∈ F, l i ^ 2) * √(√(∑ i ∈ F, l i ^ 4) * schatten4Norm Y hY ^ 2) := by
  have hcs : ∑ i ∈ F, |l i| * (|l i| * ‖Y (b i)‖)
      ≤ √(∑ i ∈ F, |l i| ^ 2) * √(∑ i ∈ F, (|l i| * ‖Y (b i)‖) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt F (fun i => |l i|) (fun i => |l i| * ‖Y (b i)‖)
  have e1 : ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ = ∑ i ∈ F, |l i| * (|l i| * ‖Y (b i)‖) :=
    Finset.sum_congr rfl fun i _ => by rw [← sq_abs (l i)]; ring
  have e2 : ∑ i ∈ F, |l i| ^ 2 = ∑ i ∈ F, l i ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs (l i)
  have e3 : ∑ i ∈ F, (|l i| * ‖Y (b i)‖) ^ 2 = ∑ i ∈ F, l i ^ 2 * ‖Y (b i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [← sq_abs (l i)]; ring
  rw [e1]
  refine hcs.trans ?_
  rw [e2, e3]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mas_cs_s4_sq b l hY F))
    (Real.sqrt_nonneg _)

/-- Pointwise bound for `∑_F l_i² ⟪(P+R)(U b_i), b_i⟫`. -/
lemma mas_pointwise_bound {ι : Type*} (b : HilbertBasis ι ℝ H) (l : ι → ℝ) (P R U : H →L[ℝ] H)
    (hY1 : IsHilbertSchmidt (P ∘L U)) (hY2 : IsSchatten4 (R ∘L U)) {Q S : ℝ}
    (hQ : ∀ F : Finset ι, ∑ i ∈ F, l i ^ 4 ≤ Q) (hS : ∀ F : Finset ι, ∑ i ∈ F, l i ^ 2 ≤ S)
    (F : Finset ι) :
    |∑ i ∈ F, l i ^ 2 * ⟪(P + R) (U (b i)), b i⟫_ℝ|
      ≤ √Q * hsNorm (P ∘L U) hY1 + √S * √(√Q * schatten4Norm (R ∘L U) hY2 ^ 2) := by
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.norm_eq_one i
  have hterm : ∀ i ∈ F, |l i ^ 2 * ⟪(P + R) (U (b i)), b i⟫_ℝ|
      ≤ l i ^ 2 * ‖(P ∘L U) (b i)‖ + l i ^ 2 * ‖(R ∘L U) (b i)‖ := by
    intro i _
    have hsplit : ⟪(P + R) (U (b i)), b i⟫_ℝ = ⟪P (U (b i)), b i⟫_ℝ + ⟪R (U (b i)), b i⟫_ℝ := by
      rw [show (P + R) (U (b i)) = P (U (b i)) + R (U (b i)) from rfl, inner_add_left]
    have ha : |⟪P (U (b i)), b i⟫_ℝ| ≤ ‖(P ∘L U) (b i)‖ := by
      have := abs_real_inner_le_norm (P (U (b i))) (b i)
      rw [hb1 i, mul_one] at this
      exact this
    have hc : |⟪R (U (b i)), b i⟫_ℝ| ≤ ‖(R ∘L U) (b i)‖ := by
      have := abs_real_inner_le_norm (R (U (b i))) (b i)
      rw [hb1 i, mul_one] at this
      exact this
    rw [hsplit, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hc)) (sq_nonneg _)
  calc |∑ i ∈ F, l i ^ 2 * ⟪(P + R) (U (b i)), b i⟫_ℝ|
      ≤ ∑ i ∈ F, |l i ^ 2 * ⟪(P + R) (U (b i)), b i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ F, (l i ^ 2 * ‖(P ∘L U) (b i)‖ + l i ^ 2 * ‖(R ∘L U) (b i)‖) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ F, l i ^ 2 * ‖(P ∘L U) (b i)‖) + ∑ i ∈ F, l i ^ 2 * ‖(R ∘L U) (b i)‖ :=
        Finset.sum_add_distrib
    _ ≤ √(∑ i ∈ F, l i ^ 4) * hsNorm (P ∘L U) hY1 + √(∑ i ∈ F, l i ^ 2) *
          √(√(∑ i ∈ F, l i ^ 4) * schatten4Norm (R ∘L U) hY2 ^ 2) :=
        add_le_add (mas_cs_hs b l hY1 F) (mas_cs_s4 b l hY2 F)
    _ ≤ √Q * hsNorm (P ∘L U) hY1 + √S * √(√Q * schatten4Norm (R ∘L U) hY2 ^ 2) := by
        have h4 : √(∑ i ∈ F, l i ^ 4) ≤ √Q := Real.sqrt_le_sqrt (hQ F)
        have h2 : √(∑ i ∈ F, l i ^ 2) ≤ √S := Real.sqrt_le_sqrt (hS F)
        have h5 : √(√(∑ i ∈ F, l i ^ 4) * schatten4Norm (R ∘L U) hY2 ^ 2)
            ≤ √(√Q * schatten4Norm (R ∘L U) hY2 ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
        exact add_le_add (mul_le_mul_of_nonneg_right h4 (hsNorm_nonneg _ _))
          (mul_le_mul h2 h5 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma mas_sqrt_D_t {D : ℝ} (hD : 0 ≤ D) (t : ℝ) : √(D * t ^ 4) = √D * t ^ 2 := by
  rw [Real.sqrt_mul hD, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]

lemma mas_sqrt_aux {D t s a : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) (hs : 0 ≤ s) (hsa : s ≤ a) :
    √(√(D * t ^ 4) * s ^ 2) ≤ (1 + √D) * t * a := by
  rw [mas_sqrt_D_t hD t]
  have ha : 0 ≤ a := le_trans hs hsa
  have hsD : √D ≤ (1 + √D) ^ 2 := by nlinarith [Real.sqrt_nonneg D]
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (by positivity) ht) ha, ?_⟩
  have h1 : s ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs hsa 2
  have h2 : √D * t ^ 2 * s ^ 2 ≤ √D * t ^ 2 * a ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : √D * t ^ 2 * a ^ 2 ≤ ((1 + √D) * t * a) ^ 2 := by
    have e : ((1 + √D) * t * a) ^ 2 = (1 + √D) ^ 2 * t ^ 2 * a ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsD (sq_nonneg t)) (sq_nonneg a)
  linarith

lemma mas_tsum_abs_le {ι : Type*} {f : ι → ℝ} (hf : Summable f) {B : ℝ}
    (h : ∀ F : Finset ι, |∑ i ∈ F, f i| ≤ B) : |∑' i, f i| ≤ B := by
  rw [abs_le]
  constructor
  · exact ge_of_tendsto' hf.hasSum (fun F => (abs_le.1 (h F)).1)
  · exact le_of_tendsto' hf.hasSum (fun F => (abs_le.1 (h F)).2)

lemma mas_tsum_le {ι : Type*} {f : ι → ℝ} (hf : Summable f) {B : ℝ}
    (h : ∀ F : Finset ι, ∑ i ∈ F, f i ≤ B) : ∑' i, f i ≤ B :=
  le_of_tendsto' hf.hasSum (fun F => h F)

lemma mas_add_pow4 {x y : ℝ} :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

lemma mas_lam3_finite {ι : Type*} (T U : ℝ → H →L[ℝ] H) {τ M K w t : ℝ}
    (hF : LeadFamily T U τ M K w) (ht : t ∈ Icc (0 : ℝ) τ) (b : HilbertBasis ι ℝ H) (l : ι → ℝ)
    (hl : ∀ i, l i = ‖(U t - 1) (b i)‖ ^ 2 + 2 * ⟪(U t - 1) (b i), b i⟫_ℝ)
    {D hsN : ℝ} (hD : 0 ≤ D) (hsN0 : 0 ≤ hsN)
    (hl4 : ∀ F : Finset ι, ∑ i ∈ F, l i ^ 4 ≤ D * t ^ 4)
    (hl2 : ∀ F : Finset ι, ∑ i ∈ F, l i ^ 2 ≤ hsN ^ 2)
    (hp4 : ∀ F : Finset ι, ∑ i ∈ F, ‖(U t - 1) (b i)‖ ^ 4 ≤ (M * t) ^ 4)
    (F : Finset ι) :
    |∑ i ∈ F, l i ^ 3| ≤ (D * t ^ 4 + (M * t) ^ 4) / 2
      + 2 * ((√D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w))) * t) := by
  have htmem := ht
  obtain ⟨ht0, htτ⟩ := ht
  have hτ0 : 0 ≤ τ := le_trans ht0 htτ
  have hM1 : 1 ≤ M := hF.one_le
  have hMnn : 0 ≤ M := by linarith
  have hcont : ∀ i, ContinuousOn (fun r => T r (U r (b i))) (Icc 0 τ) :=
    fun i => hF.T_cont.clm_apply (hF.U_cont (b i))
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 τ := uIcc_subset_Icc ⟨le_refl 0, hτ0⟩ ⟨ht0, htτ⟩
  have hint : ∀ i, IntervalIntegrable (fun r => T r (U r (b i))) volume 0 t :=
    fun i => ContinuousOn.intervalIntegrable ((hcont i).mono hsub)
  have hφc : ∀ i, ContinuousOn (fun r => ⟪T r (U r (b i)), b i⟫_ℝ) (Icc 0 τ) :=
    fun i => (hcont i).inner continuousOn_const
  have hXint : ∀ i, ⟪(U t - 1) (b i), b i⟫_ℝ = -∫ r in (0 : ℝ)..t, ⟪T r (U r (b i)), b i⟫_ℝ :=
    fun i => mas_inner_sub_one_integral T U t (b i) (b i) (hint i) (hF.U_eq t htmem (b i))
  have hIint : ∀ i, IntervalIntegrable (fun r => l i ^ 2 * ⟪T r (U r (b i)), b i⟫_ℝ) volume 0 t :=
    fun i => ContinuousOn.intervalIntegrable ((continuousOn_const.mul (hφc i)).mono hsub)
  have step : ∀ i, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ
      = -∫ r in (0 : ℝ)..t, l i ^ 2 * ⟪T r (U r (b i)), b i⟫_ℝ := by
    intro i
    rw [hXint i, intervalIntegral.integral_const_mul]; ring
  have hsumI : ∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ
      = -∫ r in (0 : ℝ)..t, ∑ i ∈ F, l i ^ 2 * ⟪T r (U r (b i)), b i⟫_ℝ := by
    rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_neg_distrib,
      intervalIntegral.integral_finsetSum (fun i _ => hIint i)]
  set G : ℝ := √D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w)) with hGdef
  have hG : ∀ r ∈ Set.uIoc (0 : ℝ) t, ‖∑ i ∈ F, l i ^ 2 * ⟪T r (U r (b i)), b i⟫_ℝ‖ ≤ G := by
    intro r hr
    rw [uIoc_of_le ht0] at hr
    have hrτ : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.trans htτ⟩
    obtain ⟨P, R, hTPR, ⟨hP, hPK⟩, ⟨hR, hRw⟩⟩ := hF.split r hrτ
    have hUr : ‖U r‖ ≤ M := hF.U_bd r hrτ
    have hY1 : IsHilbertSchmidt (P ∘L U r) := (isHilbertSchmidt_comp_bounded_right P (U r) hP).1
    obtain ⟨hY2, hY2b⟩ := mas_schatten4_comp_right hR (U r)
    have hN1 : hsNorm (P ∘L U r) hY1 ≤ M * K := by
      have h := (isHilbertSchmidt_comp_bounded_right P (U r) hP).2 hY1
      have h2 : ‖U r‖ * hsNorm P hP ≤ M * K :=
        mul_le_mul hUr hPK (hsNorm_nonneg _ _) hMnn
      linarith
    have hS4 : schatten4Norm (R ∘L U r) hY2 ≤ M * w :=
      le_trans hY2b (mul_le_mul hUr hRw (schatten4Norm_nonneg _ _) hMnn)
    have hpt := mas_pointwise_bound b l P R (U r) hY1 hY2 (Q := D * t ^ 4) (S := hsN ^ 2)
      hl4 hl2 F
    have hA := mas_sqrt_aux hD ht0 (schatten4Norm_nonneg _ _) hS4
    have hm1 : √(D * t ^ 4) * hsNorm (P ∘L U r) hY1 ≤ √(D * t ^ 4) * (M * K) :=
      mul_le_mul_of_nonneg_left hN1 (Real.sqrt_nonneg _)
    have hm2 : hsN * √(√(D * t ^ 4) * schatten4Norm (R ∘L U r) hY2 ^ 2)
        ≤ hsN * ((1 + √D) * t * (M * w)) := mul_le_mul_of_nonneg_left hA hsN0
    have hm1' : √(D * t ^ 4) * (M * K) = √D * t ^ 2 * (M * K) := by
      rw [mas_sqrt_D_t hD t]
    rw [hTPR, Real.norm_eq_abs]
    rw [Real.sqrt_sq hsN0] at hpt
    rw [hGdef]
    linarith [hpt, hm1, hm2, hm1']
  have hIb : ‖∫ r in (0 : ℝ)..t, ∑ i ∈ F, l i ^ 2 * ⟪T r (U r (b i)), b i⟫_ℝ‖ ≤ G * t := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hG
    rwa [sub_zero, abs_of_nonneg ht0] at this
  have hsumI_abs : |∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ| ≤ G * t := by
    rw [hsumI, abs_neg, ← Real.norm_eq_abs]; exact hIb
  have hT1 : |∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2| ≤ (D * t ^ 4 + (M * t) ^ 4) / 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))]
    have hle : ∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2
        ≤ ∑ i ∈ F, (l i ^ 4 + ‖(U t - 1) (b i)‖ ^ 4) / 2 :=
      Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (l i ^ 2 - ‖(U t - 1) (b i)‖ ^ 2)])
    have hsplit : ∑ i ∈ F, (l i ^ 4 + ‖(U t - 1) (b i)‖ ^ 4) / 2
        = (∑ i ∈ F, l i ^ 4 + ∑ i ∈ F, ‖(U t - 1) (b i)‖ ^ 4) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h1 := hl4 F
    have h2 := hp4 F
    linarith
  have hsplit3 : ∑ i ∈ F, l i ^ 3 = ∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2
      + 2 * ∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hi : l i ^ 3 = l i ^ 2 * (‖(U t - 1) (b i)‖ ^ 2 + 2 * ⟪(U t - 1) (b i), b i⟫_ℝ) := by
      rw [← hl i]; ring
    rw [hi]; ring
  rw [hsplit3]
  calc |∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2 + 2 * ∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ|
      ≤ |∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2| + |2 * ∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ| :=
        abs_add_le _ _
    _ = |∑ i ∈ F, l i ^ 2 * ‖(U t - 1) (b i)‖ ^ 2| + 2 * |∑ i ∈ F, l i ^ 2 * ⟪(U t - 1) (b i), b i⟫_ℝ| := by
        rw [abs_mul, abs_two]
    _ ≤ (D * t ^ 4 + (M * t) ^ 4) / 2 + 2 * (G * t) := by linarith [hT1, hsumI_abs]
    _ = (D * t ^ 4 + (M * t) ^ 4) / 2 + 2 * ((√D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w))) * t) := by
        rw [hGdef]


lemma mas_final_arith {D M K w hsN t Cs X Y : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (hs : 0 ≤ hsN) (ht : 0 ≤ t) (hCs : 0 ≤ Cs)
    (hX : |X| ≤ Cs * (D * t ^ 4))
    (hY : |Y| ≤ (D * t ^ 4 + (M * t) ^ 4) / 2
      + 2 * ((√D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w))) * t)) :
    |X - Y / 6| ≤ (Cs * D + (D + M ^ 4) + 2 * √D * M + 2 * (1 + √D) * M)
      * (K * t ^ 3 + w * t ^ 2 * hsN + t ^ 4) := by
  have hs' := Real.sqrt_nonneg D
  have hM4 : 0 ≤ M ^ 4 := by positivity
  have hCsD : 0 ≤ Cs * D := mul_nonneg hCs hD
  have hsM : 0 ≤ √D * M := mul_nonneg hs' hM
  have hsM' : 0 ≤ (1 + √D) * M := mul_nonneg (by linarith) hM
  set C := Cs * D + (D + M ^ 4) + 2 * √D * M + 2 * (1 + √D) * M with hC
  have hA4 : 0 ≤ C - Cs * D - (D + M ^ 4) / 12 := by
    rw [hC]; nlinarith
  have hA3 : 0 ≤ C - √D * M / 3 := by
    rw [hC]; nlinarith
  have hA2 : 0 ≤ C - (1 + √D) * M / 3 := by
    rw [hC]; nlinarith
  have hnn : 0 ≤ (C - Cs * D - (D + M ^ 4) / 12) * t ^ 4 + (C - √D * M / 3) * (K * t ^ 3)
      + (C - (1 + √D) * M / 3) * (w * t ^ 2 * hsN) := by
    have h4 : 0 ≤ t ^ 4 := by positivity
    have h3 : 0 ≤ K * t ^ 3 := mul_nonneg hK (pow_nonneg ht 3)
    have h2 : 0 ≤ w * t ^ 2 * hsN := mul_nonneg (mul_nonneg hw (sq_nonneg t)) hs
    exact add_nonneg (add_nonneg (mul_nonneg hA4 h4) (mul_nonneg hA3 h3)) (mul_nonneg hA2 h2)
  have key : C * (K * t ^ 3 + w * t ^ 2 * hsN + t ^ 4) = Cs * D * t ^ 4
      + ((D * t ^ 4 + (M * t) ^ 4) / 2 + 2 * ((√D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w))) * t)) / 6
      + ((C - Cs * D - (D + M ^ 4) / 12) * t ^ 4 + (C - √D * M / 3) * (K * t ^ 3)
        + (C - (1 + √D) * M / 3) * (w * t ^ 2 * hsN)) := by
    rw [hC]; ring
  have hXY : |X - Y / 6| ≤ |X| + |Y| / 6 := by
    calc |X - Y / 6| ≤ |X| + |Y / 6| := abs_sub _ _
      _ = |X| + |Y| / 6 := by rw [abs_div]; norm_num
  linarith [hX, hY, key, hnn, hXY]

theorem lead_mass_expansion (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T U : ℝ → H →L[ℝ] H) (τ K w t : ℝ), LeadFamily T U τ M K w →
      t ∈ Icc (0 : ℝ) τ → ∀ res : HasSpectralResolution (famA U t),
      ∃ hA : IsHilbertSchmidt (famA U t),
        |RieszChaos.m (famA U t) - hsNorm (famA U t) hA ^ 2 / 4|
          ≤ C * (K * t ^ 3 + w * t ^ 2 * hsNorm (famA U t) hA + t ^ 4) := by
  have hD0 : 0 ≤ 8 * ((M + 2) ^ 4 + 1) * M ^ 4 := by positivity
  have hCs0 : 0 ≤ 16 * |Real.log (M ^ 2)| + 20 := by positivity
  refine ⟨(16 * |Real.log (M ^ 2)| + 20) * (8 * ((M + 2) ^ 4 + 1) * M ^ 4)
      + (8 * ((M + 2) ^ 4 + 1) * M ^ 4 + M ^ 4) + 2 * √(8 * ((M + 2) ^ 4 + 1) * M ^ 4) * |M|
      + 2 * (1 + √(8 * ((M + 2) ^ 4 + 1) * M ^ 4)) * |M|, ?_, ?_⟩
  · have := abs_nonneg M
    have := Real.sqrt_nonneg (8 * ((M + 2) ^ 4 + 1) * M ^ 4)
    have := mul_nonneg hCs0 hD0
    have : 0 ≤ M ^ 4 := by positivity
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg (8 * ((M + 2) ^ 4 + 1) * M ^ 4))) (abs_nonneg M)
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (by linarith [Real.sqrt_nonneg (8 * ((M + 2) ^ 4 + 1) * M ^ 4)] : (0:ℝ) ≤ 1 + √(8 * ((M + 2) ^ 4 + 1) * M ^ 4))) (abs_nonneg M)
    linarith
  intro T U τ K w t hF ht res
  have hK0 : 0 ≤ K := hF.K_nonneg
  have hw0 : 0 ≤ w := hF.w_nonneg
  have htmem := ht
  have hM1 : 1 ≤ M := hF.one_le
  have hMnn : 0 ≤ M := by linarith [hF.one_le]
  have habsM : |M| = M := abs_of_nonneg hMnn
  rw [habsM]
  have ht0 : 0 ≤ t := ht.1
  have htτ : t ≤ τ := ht.2
  have hA : IsHilbertSchmidt (famA U t) := RieszChaos.I1.isHilbertSchmidt_of_hasSpectralResolution res
  refine ⟨hA, ?_⟩
  set hsN : ℝ := hsNorm (famA U t) hA with hsNdef
  have hsN0 : 0 ≤ hsN := hsNorm_nonneg _ _
  set D : ℝ := 8 * ((M + 2) ^ 4 + 1) * M ^ 4 with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  set Cs : ℝ := 16 * |Real.log (M ^ 2)| + 20 with hCsdef
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; positivity
  obtain ⟨hX4, hX4b⟩ := hF.X_four t htmem
  obtain ⟨hXa4, hXa4b⟩ := hF.X_four_adj t htmem
  have hUM : ‖U t‖ ≤ M := hF.U_bd t htmem
  have hXn : ‖U t - 1‖ ≤ M + 1 := mas_norm_sub_one_le hUM
  have hXadj : ‖ContinuousLinearMap.adjoint (U t - 1)‖ ≤ M + 1 := by
    rw [norm_adjoint_eq']; exact hXn
  obtain ⟨hp_sum, hp_le⟩ := mas_four_sum res.b hX4
  obtain ⟨hq_sum, hq_le⟩ := mas_four_sum res.b hXa4
  have hp4 : ∀ F : Finset res.ι, ∑ i ∈ F, ‖(U t - 1) (res.b i)‖ ^ 4 ≤ (M * t) ^ 4 := fun F =>
    (Summable.sum_le_tsum F (fun i _ => by positivity) hp_sum).trans
      (hp_le.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hX4b 4))
  have hq4 : ∀ F : Finset res.ι, ∑ i ∈ F, ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4
      ≤ (M * t) ^ 4 := fun F =>
    (Summable.sum_le_tsum F (fun i _ => by positivity) hq_sum).trans
      (hq_le.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hXa4b 4))
  have hnorm1 : ∀ i, ‖res.b i‖ = 1 := fun i => res.b.orthonormal.norm_eq_one i
  have heig : ∀ i, (ContinuousLinearMap.adjoint (U t) ∘L U t - 1) (res.b i)
      = res.lam i • res.b i := fun i => res.eigen i
  have hlam_inner : ∀ i, res.lam i
      = ⟪(ContinuousLinearMap.adjoint (U t) ∘L U t - 1) (res.b i), res.b i⟫_ℝ := by
    intro i
    rw [heig i, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm1 i]
    ring
  have hl_eq : ∀ i, res.lam i
      = ‖(U t - 1) (res.b i)‖ ^ 2 + 2 * ⟪(U t - 1) (res.b i), res.b i⟫_ℝ :=
    fun i => (hlam_inner i).trans (mas_inner_famA (U t) (res.b i))
  have hc0 : 0 < (M ^ 2)⁻¹ := inv_pos.2 (pow_pos (by linarith) 2)
  have hc1 : (M ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hl_one : ∀ i, (M ^ 2)⁻¹ ≤ 1 + res.lam i := by
    intro i
    have h1 := (hlam_inner i).trans (mas_inner_famA_one (U t) (res.b i))
    rw [hnorm1 i] at h1
    have hlow : 1 ≤ M * ‖U t (res.b i)‖ := by
      have := hF.U_lower t htmem (res.b i)
      rw [hnorm1 i] at this
      exact this
    have hdiv : 1 / M ≤ ‖U t (res.b i)‖ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 / M) hdiv 2
    have e : (M ^ 2)⁻¹ = (1 / M) ^ 2 := by rw [div_pow, one_pow, one_div]
    rw [e]
    have h1' : res.lam i = ‖U t (res.b i)‖ ^ 2 - 1 := by rw [h1]; norm_num
    linarith
  have hscal : ∀ i, |(1 / 2 : ℝ) * (res.lam i - Real.log (1 + res.lam i)) - res.lam i ^ 2 / 4
      + res.lam i ^ 3 / 6| ≤ (16 * (-Real.log (M ^ 2)⁻¹) + 20) * res.lam i ^ 4 := fun i =>
    mas_log_remainder hc0 hc1 (by linarith [hl_one i])
  have hcs_const : 16 * (-Real.log (M ^ 2)⁻¹) + 20 ≤ Cs := by
    have e : -Real.log (M ^ 2)⁻¹ = Real.log (M ^ 2) := by rw [Real.log_inv, neg_neg]
    rw [e, hCsdef]; linarith [le_abs_self (Real.log (M ^ 2))]
  have hlam_abs : ∀ i, |res.lam i| ≤ (M + 2) * ‖(U t - 1) (res.b i)‖
      + ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ := by
    intro i
    have hn : ‖(ContinuousLinearMap.adjoint (U t) ∘L U t - 1) (res.b i)‖ = |res.lam i| := by
      rw [heig i, norm_smul, Real.norm_eq_abs, hnorm1 i, mul_one]
    have hAe := mas_famA_apply (U t) (res.b i)
    have h1 : ‖ContinuousLinearMap.adjoint (U t - 1) ((U t - 1) (res.b i))‖
        ≤ (M + 1) * ‖(U t - 1) (res.b i)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hXadj (norm_nonneg _))
    have h2 := norm_add_le (ContinuousLinearMap.adjoint (U t - 1) ((U t - 1) (res.b i)))
      (ContinuousLinearMap.adjoint (U t - 1) (res.b i))
    have h3 := norm_add_le (ContinuousLinearMap.adjoint (U t - 1) ((U t - 1) (res.b i))
      + ContinuousLinearMap.adjoint (U t - 1) (res.b i)) ((U t - 1) (res.b i))
    rw [← hn, hAe]
    nlinarith [h1, h2, h3]
  have hlam4 : ∀ i, res.lam i ^ 4 ≤ 8 * ((M + 2) ^ 4 * ‖(U t - 1) (res.b i)‖ ^ 4
      + ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4) := by
    intro i
    have h1 : res.lam i ^ 4 = |res.lam i| ^ 4 := by
      rw [pow_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ res.lam i ^ 4)]
    rw [h1]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hlam_abs i) 4
    have h3 := mas_add_pow4 (x := (M + 2) * ‖(U t - 1) (res.b i)‖)
      (y := ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖)
    calc |res.lam i| ^ 4 ≤ _ := h2
      _ ≤ 8 * ((((M + 2) * ‖(U t - 1) (res.b i)‖) ^ 4)
          + ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4) := h3
      _ = _ := by ring
  have hl4_fin : ∀ F : Finset res.ι, ∑ i ∈ F, res.lam i ^ 4 ≤ D * t ^ 4 := by
    intro F
    have hsumF := Finset.sum_le_sum (fun i (_ : i ∈ F) => hlam4 i)
    have hX : (M + 2) ^ 4 * ∑ i ∈ F, ‖(U t - 1) (res.b i)‖ ^ 4 ≤ (M + 2) ^ 4 * (M * t) ^ 4 :=
      mul_le_mul_of_nonneg_left (hp4 F) (by positivity)
    calc ∑ i ∈ F, res.lam i ^ 4
        ≤ ∑ i ∈ F, 8 * ((M + 2) ^ 4 * ‖(U t - 1) (res.b i)‖ ^ 4
          + ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4) := hsumF
      _ = 8 * ((M + 2) ^ 4 * ∑ i ∈ F, ‖(U t - 1) (res.b i)‖ ^ 4
          + ∑ i ∈ F, ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 8 * ((M + 2) ^ 4 * (M * t) ^ 4 + (M * t) ^ 4) := by
          have := hq4 F; linarith
      _ = D * t ^ 4 := by rw [hDdef]; ring
  have hl2s : Summable (fun i => res.lam i ^ 2) := res.summable_sq
  have hbd4 : Summable (fun i => 8 * ((M + 2) ^ 4 * ‖(U t - 1) (res.b i)‖ ^ 4
      + ‖ContinuousLinearMap.adjoint (U t - 1) (res.b i)‖ ^ 4)) :=
    (((hp_sum.mul_left _).add hq_sum)).mul_left _
  have hl4s : Summable (fun i => res.lam i ^ 4) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hlam4 hbd4
  have hl3s : Summable (fun i => res.lam i ^ 3) := by
    refine Summable.of_norm_bounded ((hl2s.add hl4s).div_const 2) (fun i => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have ha : res.lam i ^ 2 = |res.lam i| ^ 2 := (sq_abs _).symm
    have hb : res.lam i ^ 4 = |res.lam i| ^ 4 := by
      rw [show res.lam i ^ 4 = (res.lam i ^ 2) ^ 2 by ring, ha]; ring
    show |res.lam i| ^ 3 ≤ (res.lam i ^ 2 + res.lam i ^ 4) / 2
    rw [ha, hb]
    nlinarith [mul_nonneg (sq_nonneg (|res.lam i|)) (sq_nonneg (|res.lam i| - 1))]
  have hasum : Summable (fun i => (1 / 2 : ℝ) * (res.lam i - Real.log (1 + res.lam i))) :=
    (RieszChaos.HasSpectralResolution.summable_logTerm res).mul_left (1 / 2)
  have hbsum : Summable (fun i => res.lam i ^ 2 / 4) := hl2s.div_const 4
  have hcsum : Summable (fun i => res.lam i ^ 3 / 6) := hl3s.div_const 6
  set G : res.ι → ℝ := fun i => (1 / 2 : ℝ) * (res.lam i - Real.log (1 + res.lam i))
      - res.lam i ^ 2 / 4 + res.lam i ^ 3 / 6 with hGdef
  have hGle : ∀ i, ‖G i‖ ≤ Cs * res.lam i ^ 4 := fun i => by
    rw [Real.norm_eq_abs]
    exact (hscal i).trans (mul_le_mul_of_nonneg_right hcs_const (by positivity))
  have hGs : Summable (fun i => ‖G i‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hGle (hl4s.mul_left Cs)
  have hGsum : Summable G := Summable.of_norm_bounded (hl4s.mul_left Cs) hGle
  have hG_eq : ∑' i, G i = ((1 / 2 : ℝ) * ∑' i, (res.lam i - Real.log (1 + res.lam i))
      - (∑' i, res.lam i ^ 2) / 4) + (∑' i, res.lam i ^ 3) / 6 := by
    have e1 := (hasum.sub hbsum).tsum_add hcsum
    have e2 := hasum.tsum_sub hbsum
    have e3 : ∑' i, (1 / 2 : ℝ) * (res.lam i - Real.log (1 + res.lam i))
        = (1 / 2 : ℝ) * ∑' i, (res.lam i - Real.log (1 + res.lam i)) := tsum_mul_left
    have e4 : ∑' i, res.lam i ^ 2 / 4 = (∑' i, res.lam i ^ 2) / 4 := tsum_div_const
    have e5 : ∑' i, res.lam i ^ 3 / 6 = (∑' i, res.lam i ^ 3) / 6 := tsum_div_const
    have e6 : ∑' i, G i = ∑' i, ((1 / 2 : ℝ) * (res.lam i - Real.log (1 + res.lam i))
        - res.lam i ^ 2 / 4 + res.lam i ^ 3 / 6) := rfl
    rw [e6, e1, e2, e3, e4, e5]
  have hGabs : |∑' i, G i| ≤ Cs * (D * t ^ 4) := by
    calc |∑' i, G i| = ‖∑' i, G i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' i, ‖G i‖ := norm_tsum_le_tsum_norm hGs
      _ ≤ ∑' i, Cs * res.lam i ^ 4 := Summable.tsum_le_tsum hGle hGs (hl4s.mul_left Cs)
      _ = Cs * ∑' i, res.lam i ^ 4 := tsum_mul_left
      _ ≤ Cs * (D * t ^ 4) := mul_le_mul_of_nonneg_left (mas_tsum_le hl4s hl4_fin) hCs0
  have hS : hsN ^ 2 = ∑' i, res.lam i ^ 2 := by
    rw [hsNdef, hsNorm_sq_eq_tsum_basis res.b hA]
    refine tsum_congr fun i => ?_
    rw [res.eigen i, norm_smul, Real.norm_eq_abs, hnorm1 i, mul_one, sq_abs]
  have hl2_fin : ∀ F : Finset res.ι, ∑ i ∈ F, res.lam i ^ 2 ≤ hsN ^ 2 := fun F => by
    rw [hS]; exact Summable.sum_le_tsum F (fun i _ => sq_nonneg _) hl2s
  have hL3 : |∑' i, res.lam i ^ 3| ≤ (D * t ^ 4 + (M * t) ^ 4) / 2
      + 2 * ((√D * t ^ 2 * (M * K) + hsN * ((1 + √D) * t * (M * w))) * t) :=
    mas_tsum_abs_le hl3s (fun F => mas_lam3_finite T U hF ht res.b res.lam hl_eq hD0 hsN0
      hl4_fin hl2_fin hp4 F)
  have hm : RieszChaos.m (famA U t) = (1 / 2 : ℝ) * ∑' i, (res.lam i - Real.log (1 + res.lam i)) := by
    rw [m_eq_spectralLogMass res]; rfl
  have heqm : (1 / 2 : ℝ) * ∑' i, (res.lam i - Real.log (1 + res.lam i))
      - (∑' i, res.lam i ^ 2) / 4 = ∑' i, G i - (∑' i, res.lam i ^ 3) / 6 := by
    rw [hG_eq]; ring
  rw [hm, hS, heqm]
  exact mas_final_arith hD0 hMnn hK0 hw0 hsN0 ht0 hCs0 hGabs hL3

end RieszChaos.ProofsB
