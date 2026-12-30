module

public import RieszChaos.ProofsB.Lead.CovQuad

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

universe u

/-- `x² ≤ c²` with `x, c ≥ 0` gives `x ≤ c`. -/
lemma cov_le_of_sq {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : x ≤ c := by
  nlinarith

/-- Finite Cauchy--Schwarz for the weighted quartic sums:
`∑_G u² v² ≤ a² b²` when `∑' u⁴ ≤ a⁴` and `∑' v⁴ ≤ b⁴`. -/
lemma cov_core {ι : Type*} (G : Finset ι) (u v : ι → ℝ) (a b : ℝ)
    (hu : Summable fun i => u i ^ 4) (hv : Summable fun i => v i ^ 4)
    (hua : ∑' i, u i ^ 4 ≤ a ^ 4) (hvb : ∑' i, v i ^ 4 ≤ b ^ 4) :
    ∑ i ∈ G, u i ^ 2 * v i ^ 2 ≤ a ^ 2 * b ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun i => u i ^ 2) (fun i => v i ^ 2)
  have h1 : ∑ i ∈ G, (u i ^ 2) ^ 2 ≤ ∑' i, u i ^ 4 := by
    have : ∑ i ∈ G, (u i ^ 2) ^ 2 = ∑ i ∈ G, u i ^ 4 := Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]
    exact hu.sum_le_tsum G (fun i _ => by positivity)
  have h2 : ∑ i ∈ G, (v i ^ 2) ^ 2 ≤ ∑' i, v i ^ 4 := by
    have : ∑ i ∈ G, (v i ^ 2) ^ 2 = ∑ i ∈ G, v i ^ 4 := Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]
    exact hv.sum_le_tsum G (fun i _ => by positivity)
  have hX0 : 0 ≤ ∑ i ∈ G, u i ^ 2 * v i ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  have hY0 : 0 ≤ ∑ i ∈ G, (v i ^ 2) ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  have hprod : (∑ i ∈ G, u i ^ 2 * v i ^ 2) ^ 2 ≤ (a ^ 2 * b ^ 2) ^ 2 := by
    have hA : (∑ i ∈ G, u i ^ 2 * v i ^ 2) ^ 2 ≤
        (∑ i ∈ G, (u i ^ 2) ^ 2) * (∑ i ∈ G, (v i ^ 2) ^ 2) := hcs
    have hA2 : (∑ i ∈ G, (u i ^ 2) ^ 2) * (∑ i ∈ G, (v i ^ 2) ^ 2) ≤ a ^ 4 * b ^ 4 :=
      mul_le_mul ((h1.trans hua)) ((h2.trans hvb)) hY0 (by positivity)
    have : a ^ 4 * b ^ 4 = (a ^ 2 * b ^ 2) ^ 2 := by ring
    linarith
  exact cov_le_of_sq hX0 (by positivity) hprod

/-- Term (i): `|∑_G μ ⟪(P∘Y) e, e⟫| ≤ a y ‖P‖_HS`. -/
theorem cov_pt_P_Y {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (Y P : H →L[ℝ] H)
    (hP : IsHilbertSchmidt P) (hμs : Summable fun i => μ i ^ 4)
    (hYs : Summable fun i => ‖Y (e i)‖ ^ 4) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hua : ∑' i, μ i ^ 4 ≤ a ^ 4) (hyb : ∑' i, ‖Y (e i)‖ ^ 4 ≤ y ^ 4) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(P ∘L Y) (e i), e i⟫_ℝ| ≤ a * y * hsNorm P hP := by
  have hPa := ps_isHilbertSchmidt_adjoint P hP
  have hsumq : Summable fun i => ‖(ContinuousLinearMap.adjoint P) (e i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hPa e
  have hqsum : ∑' i, ‖(ContinuousLinearMap.adjoint P) (e i)‖ ^ 2 = hsNorm P hP ^ 2 := by
    have := hsNorm_sq_eq_tsum_basis e hPa
    rw [hsNorm_adjoint_eq P hP] at this
    exact this.symm
  have hterm : ∀ i, ⟪(P ∘L Y) (e i), e i⟫_ℝ = ⟪Y (e i), (ContinuousLinearMap.adjoint P) (e i)⟫_ℝ := by
    intro i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hbound : |∑ i ∈ G, μ i * ⟪(P ∘L Y) (e i), e i⟫_ℝ| ≤
      ∑ i ∈ G, (|μ i| * ‖Y (e i)‖) * ‖(ContinuousLinearMap.adjoint P) (e i)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [hterm i, abs_mul]
    calc |μ i| * |⟪Y (e i), (ContinuousLinearMap.adjoint P) (e i)⟫_ℝ|
        ≤ |μ i| * (‖Y (e i)‖ * ‖(ContinuousLinearMap.adjoint P) (e i)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = (|μ i| * ‖Y (e i)‖) * ‖(ContinuousLinearMap.adjoint P) (e i)‖ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun i => |μ i| * ‖Y (e i)‖)
    (fun i => ‖(ContinuousLinearMap.adjoint P) (e i)‖)
  have hL : ∑ i ∈ G, (|μ i| * ‖Y (e i)‖) ^ 2 ≤ a ^ 2 * y ^ 2 := by
    have : ∑ i ∈ G, (|μ i| * ‖Y (e i)‖) ^ 2 = ∑ i ∈ G, μ i ^ 2 * ‖Y (e i)‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [mul_pow, sq_abs])
    rw [this]
    exact cov_core G μ (fun i => ‖Y (e i)‖) a y hμs hYs hua hyb
  have hR : ∑ i ∈ G, ‖(ContinuousLinearMap.adjoint P) (e i)‖ ^ 2 ≤ hsNorm P hP ^ 2 :=
    hqsum ▸ hsumq.sum_le_tsum G (fun i _ => sq_nonneg _)
  have hS0 : 0 ≤ ∑ i ∈ G, (|μ i| * ‖Y (e i)‖) * ‖(ContinuousLinearMap.adjoint P) (e i)‖ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have hsq : (∑ i ∈ G, (|μ i| * ‖Y (e i)‖) * ‖(ContinuousLinearMap.adjoint P) (e i)‖) ^ 2 ≤
      (a * y * hsNorm P hP) ^ 2 := by
    have h1 := hcs
    have hmul : (∑ i ∈ G, (|μ i| * ‖Y (e i)‖) ^ 2) * (∑ i ∈ G, ‖(ContinuousLinearMap.adjoint P) (e i)‖ ^ 2)
        ≤ (a ^ 2 * y ^ 2) * hsNorm P hP ^ 2 :=
      mul_le_mul hL hR (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have : (a ^ 2 * y ^ 2) * hsNorm P hP ^ 2 = (a * y * hsNorm P hP) ^ 2 := by ring
    linarith
  exact (le_trans hbound (cov_le_of_sq hS0 (mul_nonneg (mul_nonneg ha hy) (hsNorm_nonneg _ _)) hsq))

/-- Term (ii): `|∑_G μ ⟪(R∘Y) e, e⟫| ≤ m S₄(R) S₄(Y)` with `m² = ∑' μ²`. -/
theorem cov_pt_R_Y {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) {m : ℝ} (hm0 : 0 ≤ m)
    (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (R Y : H →L[ℝ] H) (hR : IsSchatten4 R) (hY : IsSchatten4 Y) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(R ∘L Y) (e i), e i⟫_ℝ| ≤ m * (schatten4Norm R hR * schatten4Norm Y hY) := by
  obtain ⟨hRY, hRYb⟩ := schatten4_comp_hs hR hY
  have hb : hsNorm (R ∘L Y) hRY ≤ schatten4Norm R hR * schatten4Norm Y hY := hRYb hRY
  have hsumq : Summable fun i => ‖(R ∘L Y) (e i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hRY e
  have hqsum : ∑' i, ‖(R ∘L Y) (e i)‖ ^ 2 = hsNorm (R ∘L Y) hRY ^ 2 :=
    (hsNorm_sq_eq_tsum_basis e hRY).symm
  have hS0 : 0 ≤ schatten4Norm R hR * schatten4Norm Y hY :=
    mul_nonneg (schatten4Norm_nonneg _ _) (schatten4Norm_nonneg _ _)
  have hterm : ∀ i, |⟪(R ∘L Y) (e i), e i⟫_ℝ| ≤ ‖(R ∘L Y) (e i)‖ := by
    intro i
    have h := abs_real_inner_le_norm ((R ∘L Y) (e i)) (e i)
    have hn1 : ‖e i‖ = 1 := e.orthonormal.1 i
    rw [hn1, mul_one] at h
    exact h
  have hbound : |∑ i ∈ G, μ i * ⟪(R ∘L Y) (e i), e i⟫_ℝ| ≤
      ∑ i ∈ G, |μ i| * ‖(R ∘L Y) (e i)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun i => |μ i|) (fun i => ‖(R ∘L Y) (e i)‖)
  have hL : ∑ i ∈ G, |μ i| ^ 2 ≤ m ^ 2 := by
    have : ∑ i ∈ G, |μ i| ^ 2 = ∑ i ∈ G, μ i ^ 2 := Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [this]
    exact (hμ2s.sum_le_tsum G (fun i _ => sq_nonneg _)).trans hm
  have hR2 : ∑ i ∈ G, ‖(R ∘L Y) (e i)‖ ^ 2 ≤ (schatten4Norm R hR * schatten4Norm Y hY) ^ 2 := by
    have h1 := hsumq.sum_le_tsum G (fun i _ => sq_nonneg _)
    rw [hqsum] at h1
    exact h1.trans (pow_le_pow_left₀ (hsNorm_nonneg _ _) hb 2)
  have hsq : (∑ i ∈ G, |μ i| * ‖(R ∘L Y) (e i)‖) ^ 2 ≤ (m * (schatten4Norm R hR * schatten4Norm Y hY)) ^ 2 := by
    have hmul : (∑ i ∈ G, |μ i| ^ 2) * (∑ i ∈ G, ‖(R ∘L Y) (e i)‖ ^ 2) ≤
        m ^ 2 * (schatten4Norm R hR * schatten4Norm Y hY) ^ 2 :=
      mul_le_mul hL hR2 (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _)
    have : m ^ 2 * (schatten4Norm R hR * schatten4Norm Y hY) ^ 2 =
        (m * (schatten4Norm R hR * schatten4Norm Y hY)) ^ 2 := by ring
    linarith
  have hS1 : 0 ≤ ∑ i ∈ G, |μ i| * ‖(R ∘L Y) (e i)‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  exact le_trans hbound (cov_le_of_sq hS1 (mul_nonneg hm0 hS0) hsq)

/-- Term (iii): `|∑_G μ ⟪(P∘V) e, Z e⟫| ≤ a z ‖V‖ ‖P‖_HS`. -/
theorem cov_pt_P_V_Z {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (V P Z : H →L[ℝ] H)
    (hP : IsHilbertSchmidt P) (hμs : Summable fun i => μ i ^ 4)
    (hZs : Summable fun i => ‖Z (e i)‖ ^ 4) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hua : ∑' i, μ i ^ 4 ≤ a ^ 4) (hzb : ∑' i, ‖Z (e i)‖ ^ 4 ≤ z ^ 4) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(P ∘L V) (e i), Z (e i)⟫_ℝ| ≤ a * z * ‖V‖ * hsNorm P hP := by
  obtain ⟨hPV, hPVb⟩ := isHilbertSchmidt_comp_bounded_right P V hP
  have hb : hsNorm (P ∘L V) hPV ≤ ‖V‖ * hsNorm P hP := hPVb hPV
  have hsumq : Summable fun i => ‖(P ∘L V) (e i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hPV e
  have hqsum : ∑' i, ‖(P ∘L V) (e i)‖ ^ 2 = hsNorm (P ∘L V) hPV ^ 2 :=
    (hsNorm_sq_eq_tsum_basis e hPV).symm
  have hV0 : 0 ≤ ‖V‖ * hsNorm P hP := mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ _)
  have hterm : ∀ i, |μ i * ⟪(P ∘L V) (e i), Z (e i)⟫_ℝ| ≤
      |μ i| * ‖Z (e i)‖ * ‖(P ∘L V) (e i)‖ := by
    intro i
    rw [abs_mul]
    have h := abs_real_inner_le_norm ((P ∘L V) (e i)) (Z (e i))
    have : |μ i| * |⟪(P ∘L V) (e i), Z (e i)⟫_ℝ| ≤ |μ i| * (‖(P ∘L V) (e i)‖ * ‖Z (e i)‖) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    linarith [this, show |μ i| * (‖(P ∘L V) (e i)‖ * ‖Z (e i)‖) =
      |μ i| * ‖Z (e i)‖ * ‖(P ∘L V) (e i)‖ by ring]
  have hbound : |∑ i ∈ G, μ i * ⟪(P ∘L V) (e i), Z (e i)⟫_ℝ| ≤
      ∑ i ∈ G, (|μ i| * ‖Z (e i)‖) * ‖(P ∘L V) (e i)‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
      simpa [mul_assoc] using hterm i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun i => |μ i| * ‖Z (e i)‖)
    (fun i => ‖(P ∘L V) (e i)‖)
  have hL : ∑ i ∈ G, (|μ i| * ‖Z (e i)‖) ^ 2 ≤ a ^ 2 * z ^ 2 := by
    have : ∑ i ∈ G, (|μ i| * ‖Z (e i)‖) ^ 2 = ∑ i ∈ G, μ i ^ 2 * ‖Z (e i)‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [mul_pow, sq_abs])
    rw [this]
    exact cov_core G μ (fun i => ‖Z (e i)‖) a z hμs hZs hua hzb
  have hR : ∑ i ∈ G, ‖(P ∘L V) (e i)‖ ^ 2 ≤ (‖V‖ * hsNorm P hP) ^ 2 := by
    have h1 := hsumq.sum_le_tsum G (fun i _ => sq_nonneg _)
    rw [hqsum] at h1
    exact h1.trans (pow_le_pow_left₀ (hsNorm_nonneg _ _) hb 2)
  have hsq : (∑ i ∈ G, (|μ i| * ‖Z (e i)‖) * ‖(P ∘L V) (e i)‖) ^ 2 ≤
      (a * z * ‖V‖ * hsNorm P hP) ^ 2 := by
    have hmul : (∑ i ∈ G, (|μ i| * ‖Z (e i)‖) ^ 2) * (∑ i ∈ G, ‖(P ∘L V) (e i)‖ ^ 2) ≤
        (a ^ 2 * z ^ 2) * (‖V‖ * hsNorm P hP) ^ 2 :=
      mul_le_mul hL hR (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (by positivity)
    have hc : (a ^ 2 * z ^ 2) * (‖V‖ * hsNorm P hP) ^ 2 = (a * z * ‖V‖ * hsNorm P hP) ^ 2 := by
      ring
    have hcs' := hcs
    linarith
  have hS0 : 0 ≤ ∑ i ∈ G, (|μ i| * ‖Z (e i)‖) * ‖(P ∘L V) (e i)‖ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  exact le_trans hbound (cov_le_of_sq hS0 (mul_nonneg (mul_nonneg (mul_nonneg ha hz) (norm_nonneg _))
    (hsNorm_nonneg _ _)) hsq)

/-- Term (iv): `|∑_G μ ⟪(R∘V) e, Z e⟫| ≤ m z S₄(R) ‖V‖`, `m² = ∑' μ²`. -/
theorem cov_pt_R_V_Z {ι : Type u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) {m : ℝ} (hm0 : 0 ≤ m)
    (hμ2s : Summable fun i => μ i ^ 2) (hm : ∑' i, μ i ^ 2 ≤ m ^ 2)
    (V R Z : H →L[ℝ] H) (hR : IsSchatten4 R)
    (hZs : Summable fun i => ‖Z (e i)‖ ^ 4) {z : ℝ} (hz : 0 ≤ z)
    (hzb : ∑' i, ‖Z (e i)‖ ^ 4 ≤ z ^ 4) (G : Finset ι) :
    |∑ i ∈ G, μ i * ⟪(R ∘L V) (e i), Z (e i)⟫_ℝ| ≤
      m * (z * (schatten4Norm R hR * ‖V‖)) := by
  have hRV := sd_isSchatten4_comp_right_bounded R V hR
  obtain ⟨h4, h4b⟩ := mas_four_sum e hRV
  have hbnd : schatten4Norm (R ∘L V) hRV ≤ schatten4Norm R hR * ‖V‖ :=
    sd_schatten4Norm_comp_right_bounded R V hR
  have hvb : ∑' i, ‖(R ∘L V) (e i)‖ ^ 4 ≤ (schatten4Norm R hR * ‖V‖) ^ 4 :=
    h4b.trans (pow_le_pow_left₀ (schatten4Norm_nonneg _ _) hbnd 4)
  have hS0 : 0 ≤ schatten4Norm R hR * ‖V‖ := mul_nonneg (schatten4Norm_nonneg _ _) (norm_nonneg _)
  have hterm : ∀ i, |μ i * ⟪(R ∘L V) (e i), Z (e i)⟫_ℝ| ≤
      |μ i| * (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) := by
    intro i
    rw [abs_mul]
    calc |μ i| * |⟪(R ∘L V) (e i), Z (e i)⟫_ℝ|
        ≤ |μ i| * (‖(R ∘L V) (e i)‖ * ‖Z (e i)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = |μ i| * (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) := by ring
  have hbound : |∑ i ∈ G, μ i * ⟪(R ∘L V) (e i), Z (e i)⟫_ℝ| ≤
      ∑ i ∈ G, |μ i| * (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hterm i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun i => |μ i|)
    (fun i => ‖Z (e i)‖ * ‖(R ∘L V) (e i)‖)
  have hL : ∑ i ∈ G, |μ i| ^ 2 ≤ m ^ 2 := by
    have : ∑ i ∈ G, |μ i| ^ 2 = ∑ i ∈ G, μ i ^ 2 := Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [this]
    exact (hμ2s.sum_le_tsum G (fun i _ => sq_nonneg _)).trans hm
  have hR2 : ∑ i ∈ G, (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) ^ 2 ≤ (z * (schatten4Norm R hR * ‖V‖)) ^ 2 := by
    have : ∑ i ∈ G, (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) ^ 2 = ∑ i ∈ G, ‖Z (e i)‖ ^ 2 * ‖(R ∘L V) (e i)‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [mul_pow])
    rw [this]
    have hc := cov_core G (fun i => ‖Z (e i)‖) (fun i => ‖(R ∘L V) (e i)‖) z
      (schatten4Norm R hR * ‖V‖) hZs h4 hzb hvb
    rw [mul_pow]
    exact hc
  have hsq : (∑ i ∈ G, |μ i| * (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖)) ^ 2 ≤
      (m * (z * (schatten4Norm R hR * ‖V‖))) ^ 2 := by
    have hmul : (∑ i ∈ G, |μ i| ^ 2) * (∑ i ∈ G, (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) ^ 2) ≤
        m ^ 2 * (z * (schatten4Norm R hR * ‖V‖)) ^ 2 :=
      mul_le_mul hL hR2 (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (sq_nonneg _)
    have hc : m ^ 2 * (z * (schatten4Norm R hR * ‖V‖)) ^ 2 =
        (m * (z * (schatten4Norm R hR * ‖V‖))) ^ 2 := by ring
    have hcs' := hcs
    linarith
  have hS1 : 0 ≤ ∑ i ∈ G, |μ i| * (‖Z (e i)‖ * ‖(R ∘L V) (e i)‖) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact le_trans hbound (cov_le_of_sq hS1 (mul_nonneg hm0 (mul_nonneg hz hS0)) hsq)

end RieszChaos.ProofsB
