module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Explicit orthonormalisation of a rank-one perturbed Gram family (brief Part B, items 3 and 5)

Let `e_a` (`a : Fin l`) be vectors of a real inner product space with Gram matrix
`⟪e_a, e_b⟫ = δ_ab - w_a w_b`, where `s := ∑ w_a² < 1`. Put `r := √(1 - s)`,
`κ := 1/(r(1+r))`, `κ' := 1/(1+r)` and

* `Φ = 1 + κ w wᵀ`, `P = 1 - κ' w wᵀ` (so `P Φ = Φ P = 1`, `0 ≤ P ≤ 1`),
* `ψ_a := ∑_c Φ_ac e_c`.

Then `ψ` is orthonormal (no square roots of matrices), and for every bounded operator `X`
the matrix `M_ab = ⟪e_a, X e_b⟫` satisfies `∑ M_ab² ≤ ∑ ⟪ψ_a, X ψ_b⟫²`
(`M = P N P` with `N_ab = ⟪ψ_a, X ψ_b⟫`, and `P` is a row contraction).

Main results: `tb_gram_abstract`.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos

variable {l : ℕ}

/-- `√(1 - s)`. -/
noncomputable def tbR (s : ℝ) : ℝ := Real.sqrt (1 - s)

/-- The coefficient `κ = 1/(r(1+r))`. -/
noncomputable def tbKap (s : ℝ) : ℝ := 1 / (tbR s * (1 + tbR s))

/-- The coefficient `κ' = 1/(1+r)`. -/
noncomputable def tbKapP (s : ℝ) : ℝ := 1 / (1 + tbR s)

/-- The matrix `Φ = 1 + κ w wᵀ`. -/
noncomputable def tbPhi (w : Fin l → ℝ) (a b : Fin l) : ℝ :=
  (if a = b then 1 else 0) + tbKap (∑ c, w c ^ 2) * w a * w b

/-- The matrix `P = 1 - κ' w wᵀ`. -/
noncomputable def tbPinv (w : Fin l → ℝ) (a b : Fin l) : ℝ :=
  (if a = b then 1 else 0) - tbKapP (∑ c, w c ^ 2) * w a * w b

lemma tbR_sq {s : ℝ} (hs : s ≤ 1) : tbR s ^ 2 = 1 - s := by
  unfold tbR
  rw [Real.sq_sqrt]; linarith

lemma tbR_pos {s : ℝ} (hs : s < 1) : 0 < tbR s := by
  unfold tbR
  exact Real.sqrt_pos.mpr (by linarith)

lemma tbR_le_one {s : ℝ} (hs : 0 ≤ s) : tbR s ≤ 1 := by
  unfold tbR
  exact Real.sqrt_le_one.mpr (by linarith)

lemma tbPhi_symm (w : Fin l → ℝ) (a b : Fin l) : tbPhi w a b = tbPhi w b a := by
  unfold tbPhi
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun h'' => h h''.symm
    simp only [h, h', ite_false]; ring

lemma tbPinv_symm (w : Fin l → ℝ) (a b : Fin l) : tbPinv w a b = tbPinv w b a := by
  unfold tbPinv
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := fun h'' => h h''.symm
    simp only [h, h', ite_false]; ring

/-- Scalar identity behind `P Φ = 1`, in terms of `r = √(1-s)`. -/
lemma tb_scalar_pinv (r s : ℝ) (hr : 0 < r) (hs : s = 1 - r ^ 2) :
    1 / (r * (1 + r)) - 1 / (1 + r) - 1 / (1 + r) * (1 / (r * (1 + r))) * s = 0 := by
  have hr' : r ≠ 0 := hr.ne'
  have h1 : (1 + r) ≠ 0 := by linarith
  subst hs
  field_simp
  ring

/-- Scalar identity behind `Φ` orthonormality, in terms of `r`. -/
lemma tb_scalar_orth (r s : ℝ) (hr : 0 < r) (hs : s = 1 - r ^ 2) :
    2 * (1 / (r * (1 + r))) + (1 / (r * (1 + r))) ^ 2 * s - 1 - 2 * (1 / (r * (1 + r))) * s
      - (1 / (r * (1 + r))) ^ 2 * s ^ 2 = 0 := by
  have hr' : r ≠ 0 := hr.ne'
  have h1 : (1 + r) ≠ 0 := by linarith
  subst hs
  field_simp
  ring

lemma tb_kapP_mul (r s : ℝ) (hr : 0 < r) (hs : s = 1 - r ^ 2) :
    1 / (1 + r) * s = 1 - r := by
  have h1 : (1 + r) ≠ 0 := by linarith
  subst hs
  field_simp
  ring

/-- The scalar identity `κ - κ' - κ'κ s = 0` behind `P Φ = 1`. -/
lemma tb_coeff_pinv {s : ℝ} (hs : s < 1) (hs0 : 0 ≤ s) :
    tbKap s - tbKapP s - tbKapP s * tbKap s * s = 0 := by
  have hr : tbR s ^ 2 = 1 - s := tbR_sq hs.le
  unfold tbKap tbKapP
  exact tb_scalar_pinv (tbR s) s (tbR_pos hs) (by linarith)

/-- The scalar identity `2κ + κ²s - 1 - 2κs - κ²s² = 0` behind orthonormality. -/
lemma tb_coeff_orth {s : ℝ} (hs : s < 1) (hs0 : 0 ≤ s) :
    2 * tbKap s + tbKap s ^ 2 * s - 1 - 2 * tbKap s * s - tbKap s ^ 2 * s ^ 2 = 0 := by
  have hr : tbR s ^ 2 = 1 - s := tbR_sq hs.le
  unfold tbKap
  exact tb_scalar_orth (tbR s) s (tbR_pos hs) (by linarith)

/-- `P Φ = 1`, entrywise. -/
lemma tb_pinv_mul_phi {w : Fin l → ℝ} (hlt : ∑ c, w c ^ 2 < 1) (hs0 : 0 ≤ ∑ c, w c ^ 2)
    (a e : Fin l) : ∑ c, tbPinv w a c * tbPhi w c e = if a = e then 1 else 0 := by
  set s := ∑ c, w c ^ 2 with hs
  have hc := tb_coeff_pinv hlt hs0
  have hexp : ∀ c, tbPinv w a c * tbPhi w c e =
      ((if a = c then 1 else 0) * (if c = e then 1 else 0)) +
        (tbKap s * w e) * ((if a = c then 1 else 0) * w c) -
        (tbKapP s * w a) * ((if c = e then 1 else 0) * w c) -
        (tbKapP s * tbKap s * w a * w e) * (w c * w c) := by
    intro c
    unfold tbPinv tbPhi
    rw [← hs]
    ring
  have f1 : ∑ c, (if a = c then (1:ℝ) else 0) * (if c = e then 1 else 0) =
      if a = e then 1 else 0 := by
    by_cases h : a = e
    · subst h; simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : a = c
      · have h2 : c ≠ e := fun h2 => h (h1.trans h2)
        simp [h1, h2]
      · simp [h1]
  have f2 : ∑ c, (tbKap s * w e) * ((if a = c then (1:ℝ) else 0) * w c) =
      tbKap s * w e * w a := by simp [Finset.mul_sum]
  have f3 : ∑ c, (tbKapP s * w a) * ((if c = e then (1:ℝ) else 0) * w c) =
      tbKapP s * w a * w e := by simp [Finset.mul_sum]
  have f4 : ∑ c, (tbKapP s * tbKap s * w a * w e) * (w c * w c) =
      tbKapP s * tbKap s * w a * w e * s := by
    rw [hs, Finset.mul_sum]; congr 1; ext c; ring
  rw [Finset.sum_congr rfl (fun c _ => hexp c), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, f1, f2, f3, f4]
  by_cases h : a = e
  · subst h; simp; linear_combination (w a * w a) * hc
  · simp only [h, ite_false]; linear_combination (w a * w e) * hc

/-- `Φ P = 1`, entrywise (from `P Φ = 1` and the symmetry of both matrices). -/
lemma tb_phi_mul_pinv {w : Fin l → ℝ} (hlt : ∑ c, w c ^ 2 < 1) (hs0 : 0 ≤ ∑ c, w c ^ 2)
    (a e : Fin l) : ∑ c, tbPhi w a c * tbPinv w c e = if a = e then 1 else 0 := by
  have h := tb_pinv_mul_phi hlt hs0 e a
  rw [← (show (if e = a then (1:ℝ) else 0) = if a = e then 1 else 0 from by
    by_cases h' : a = e <;> simp [h', eq_comm])]
  rw [← h]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [tbPhi_symm, tbPinv_symm]; ring

/-- The `Φ` entries against `w`: `∑_c Φ_ac w_c = (1 + κ s) w_a`. -/
lemma tb_phi_mul_w (w : Fin l → ℝ) (a : Fin l) :
    ∑ c, tbPhi w a c * w c = (1 + tbKap (∑ c, w c ^ 2) * ∑ c, w c ^ 2) * w a := by
  unfold tbPhi
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1
  · simp [Finset.sum_mul]
  · refine Finset.sum_congr rfl (fun c _ => ?_); ring

/-- `∑_c Φ_ac Φ_bc = δ_ab + (2κ + κ² s) w_a w_b`. -/
lemma tb_phi_sq (w : Fin l → ℝ) (a b : Fin l) :
    ∑ c, tbPhi w a c * tbPhi w b c = (if a = b then 1 else 0) +
      (2 * tbKap (∑ c, w c ^ 2) + tbKap (∑ c, w c ^ 2) ^ 2 * (∑ c, w c ^ 2)) * w a * w b := by
  set κ := tbKap (∑ c, w c ^ 2) with hκ
  set s := ∑ c, w c ^ 2 with hs
  have hexp : ∀ c, tbPhi w a c * tbPhi w b c =
      (if a = c then 1 else 0) * (if b = c then 1 else 0) +
        (κ * w b) * ((if a = c then 1 else 0) * w c) +
        (κ * w a) * ((if b = c then 1 else 0) * w c) +
        (κ ^ 2 * w a * w b) * (w c * w c) := by
    intro c; unfold tbPhi; ring
  have g1 : ∑ c, (if a = c then (1:ℝ) else 0) * (if b = c then 1 else 0) =
      if a = b then 1 else 0 := by
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h1 : a = c
      · have h2 : b ≠ c := fun h2 => h (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
  have g2 : ∑ c, (κ * w b) * ((if a = c then (1:ℝ) else 0) * w c) = κ * w b * w a := by
    simp [Finset.mul_sum]
  have g3 : ∑ c, (κ * w a) * ((if b = c then (1:ℝ) else 0) * w c) = κ * w a * w b := by
    simp [Finset.mul_sum]
  have g4 : ∑ c, (κ ^ 2 * w a * w b) * (w c * w c) = κ ^ 2 * w a * w b * s := by
    rw [hs, Finset.mul_sum]; congr 1; ext c; ring
  rw [Finset.sum_congr rfl (fun c _ => hexp c), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, g1, g2, g3, g4]
  ring

/-- Contraction: `P` is a row contraction on `ℝ^l` (since `κ' s ≤ 1`). -/
lemma tb_contract {w : Fin l → ℝ} (hlt : ∑ c, w c ^ 2 < 1) (hs0 : 0 ≤ ∑ c, w c ^ 2)
    (x : Fin l → ℝ) :
    ∑ a, (∑ c, tbPinv w a c * x c) ^ 2 ≤ ∑ c, x c ^ 2 := by
  set s := ∑ c, w c ^ 2 with hs
  set k := tbKapP s with hk
  set t := ∑ c, w c * x c with ht
  have hk0 : 0 ≤ k := by rw [hk, tbKapP]; have := tbR_pos hlt; positivity
  have hks : k * s ≤ 1 := by
    have hr := tbR_sq (s := s) hlt.le
    have hr0 : 0 ≤ tbR s := (tbR_pos hlt).le
    have e : k * s = 1 - tbR s := by
      rw [hk]; unfold tbKapP
      exact tb_kapP_mul (tbR s) s (tbR_pos hlt) (by linarith)
    linarith
  have hrow : ∀ a, ∑ c, tbPinv w a c * x c = x a - k * w a * t := by
    intro a
    have : ∀ c, tbPinv w a c * x c = (if a = c then x c else 0) - k * w a * (w c * x c) := by
      intro c; unfold tbPinv; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← ht]
  simp only [hrow]
  have expand : ∑ a, (x a - k * w a * t) ^ 2 =
      ∑ a, x a ^ 2 - 2 * k * t * t + k ^ 2 * t ^ 2 * s := by
    have : ∀ a, (x a - k * w a * t) ^ 2 =
        x a ^ 2 - 2 * k * t * (w a * x a) + k ^ 2 * t ^ 2 * (w a ^ 2) := by
      intro a; ring
    rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    have ht' : ∑ a, w a * x a = t := by rw [ht]
    rw [ht', ← hs]
  rw [expand]
  nlinarith [mul_nonneg (mul_nonneg hk0 (sq_nonneg t)) (sub_nonneg.2 hks)]

/-- Frobenius inequality for a sandwich `M = P N P` with a symmetric row contraction `P`. -/
lemma tb_frob_mat (Mm Nm Pm : Matrix (Fin l) (Fin l) ℝ) (hsym : ∀ a b, Pm a b = Pm b a)
    (hcon : ∀ x : Fin l → ℝ, ∑ a, (∑ c, Pm a c * x c) ^ 2 ≤ ∑ c, x c ^ 2)
    (hM : Mm = Pm * Nm * Pm) :
    ∑ a, ∑ b, (Mm a b) ^ 2 ≤ ∑ a, ∑ b, (Nm a b) ^ 2 := by
  set Y : Matrix (Fin l) (Fin l) ℝ := Nm * Pm with hY
  have hMY : ∀ a b, Mm a b = ∑ c, Pm a c * Y c b := by
    intro a b; rw [hM, Matrix.mul_assoc, Matrix.mul_apply]
  have step1 : ∑ a, ∑ b, (Mm a b) ^ 2 ≤ ∑ c, ∑ b, (Y c b) ^ 2 := by
    simp only [hMY]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, (∑ c, Pm a c * Y c b) ^ 2 ≤ ∑ b, ∑ c, (Y c b) ^ 2 :=
          Finset.sum_le_sum (fun b _ => hcon (fun c => Y c b))
      _ = ∑ c, ∑ b, (Y c b) ^ 2 := Finset.sum_comm
  have step2 : ∑ c, ∑ b, (Y c b) ^ 2 ≤ ∑ a, ∑ b, (Nm a b) ^ 2 := by
    apply Finset.sum_le_sum
    intro c _
    have hYc : ∀ b, Y c b = ∑ d, Pm b d * Nm c d := by
      intro b
      rw [hY, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun d _ => by rw [hsym d b]; ring)
    simp only [hYc]
    exact hcon (fun d => Nm c d)
  exact step1.trans step2

/-- Expansion of `⟪ψ_a, X ψ_b⟫` in the family `e`. -/
lemma tb_inner_phi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Fin l → E) (w : Fin l → ℝ) (ψ : Fin l → E)
    (hψ : ∀ a, ψ a = ∑ c, tbPhi w a c • e c) (X : E →L[ℝ] E) (a b : Fin l) :
    ⟪ψ a, X (ψ b)⟫_ℝ = ∑ c, ∑ d, tbPhi w a c * tbPhi w b d * ⟪e c, X (e d)⟫_ℝ := by
  rw [hψ a, hψ b, map_sum]
  simp only [map_smul]
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [real_inner_smul_right]
  ring

/-- Abstract orthonormalisation with an explicit rank-one correction, and the Frobenius
comparison: with `ψ_a = ∑_c Φ_ac e_c`, the family `ψ` is orthonormal and
`∑_{ab} ⟪e_a, X e_b⟫² ≤ ∑_{ab} ⟪ψ_a, X ψ_b⟫²` for every bounded operator `X`. -/
theorem tb_gram_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : Fin l → E) (w : Fin l → ℝ) (hlt : ∑ c, w c ^ 2 < 1)
    (hgram : ∀ a b, ⟪e a, e b⟫_ℝ = (if a = b then 1 else 0) - w a * w b)
    (ψ : Fin l → E) (hψ : ∀ a, ψ a = ∑ c, tbPhi w a c • e c) :
    Orthonormal ℝ ψ ∧ ∀ X : E →L[ℝ] E,
      ∑ a, ∑ b, (⟪e a, X (e b)⟫_ℝ) ^ 2 ≤ ∑ a, ∑ b, (⟪ψ a, X (ψ b)⟫_ℝ) ^ 2 := by
  have hs0 : 0 ≤ ∑ c, w c ^ 2 := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  constructor
  · rw [orthonormal_iff_ite]
    intro a b
    have h := tb_inner_phi e w ψ hψ (ContinuousLinearMap.id ℝ E) a b
    simp only [ContinuousLinearMap.id_apply] at h
    rw [h]
    simp only [hgram, mul_sub, Finset.sum_sub_distrib]
    have T1 : ∑ c, ∑ d, tbPhi w a c * tbPhi w b d * (if c = d then (1:ℝ) else 0) =
        ∑ c, tbPhi w a c * tbPhi w b c := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp
    have T2 : ∑ c, ∑ d, tbPhi w a c * tbPhi w b d * (w c * w d) =
        (∑ c, tbPhi w a c * w c) * (∑ d, tbPhi w b d * w d) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => by ring))
    rw [T1, T2, tb_phi_sq, tb_phi_mul_w, tb_phi_mul_w]
    have hc := tb_coeff_orth hlt hs0
    linear_combination (w a * w b) * hc
  · intro X
    set Mm : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun c d => ⟪e c, X (e d)⟫_ℝ with hMm
    set Φm : Matrix (Fin l) (Fin l) ℝ := Matrix.of (tbPhi w) with hΦm
    set Pm : Matrix (Fin l) (Fin l) ℝ := Matrix.of (tbPinv w) with hPm
    set Nm : Matrix (Fin l) (Fin l) ℝ := Φm * Mm * Φm with hNm
    have hPΦ : Pm * Φm = 1 := by
      ext a e'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [hPm, hΦm, Matrix.of_apply]
      exact tb_pinv_mul_phi hlt hs0 a e'
    have hΦP : Φm * Pm = 1 := by
      ext a e'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [hPm, hΦm, Matrix.of_apply]
      exact tb_phi_mul_pinv hlt hs0 a e'
    have hM : Mm = Pm * Nm * Pm := by
      calc Mm = (Pm * Φm) * Mm * (Φm * Pm) := by rw [hPΦ, hΦP]; simp
        _ = Pm * Nm * Pm := by simp only [hNm, Matrix.mul_assoc]
    have hN : ∀ a b, ⟪ψ a, X (ψ b)⟫_ℝ = Nm a b := by
      intro a b
      rw [tb_inner_phi e w ψ hψ X a b]
      simp only [hNm, Matrix.mul_apply, hMm, hΦm, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [tbPhi_symm w b x]; ring
    have key := tb_frob_mat Mm Nm Pm (fun a b => tbPinv_symm w a b)
      (fun x => tb_contract hlt hs0 x) hM
    simp only [hN]
    exact key

end RieszChaos
