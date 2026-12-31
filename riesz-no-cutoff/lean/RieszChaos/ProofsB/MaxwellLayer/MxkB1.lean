module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.KernelGeometry

/-! # Majorants for the Vlasov density with polynomial weights -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The product weight `(1 + |x|^2)^(-2)` on position space, used as the majorant factor. -/
noncomputable def mxkPhi (x : Pos) : ℝ := (1 + ‖x‖ ^ 2) ^ (-(2 : ℝ))

lemma mxkPhi_eq (x : Pos) : mxkPhi x = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  unfold mxkPhi
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

lemma mxkPhi_nonneg (x : Pos) : 0 ≤ mxkPhi x := by
  unfold mxkPhi; positivity

lemma mxkPhi_le_one (x : Pos) : mxkPhi x ≤ 1 := by
  rw [mxkPhi_eq]
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
    have : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
    nlinarith
  exact inv_le_one_of_one_le₀ h1

/-- `mxkPhi` is integrable on position space. -/
lemma mxkPhi_integrable : Integrable mxkPhi (volume : Measure Pos) := by
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [RieszChaos.Geometry.finrank_pos_eq_three]; norm_num
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos))
    (r := 4) hd
  have e : (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) = mxkPhi := by
    funext x
    unfold mxkPhi
    norm_num
  rw [← e]
  exact h

/-- Japanese bracket squared on phase space. -/
lemma mxk_bracket_sq (z : Phase) :
    japaneseBracket z ^ 2 = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  unfold japaneseBracket phaseNormSq
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma mxk_bracket_one_le (z : Phase) : 1 ≤ japaneseBracket z := by
  have h := mxk_bracket_sq z
  have hnn : 0 ≤ japaneseBracket z := Real.sqrt_nonneg _
  have h1 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  nlinarith

/-- Pointwise majorant for the weighted density: the position weight `(1 + |x|)^(2k)` times
`f_t(z)` is bounded by a constant times `mxkPhi x * mxkPhi v`. -/
lemma mxk_density_majorant {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.1‖) ^ (2 * k) ≤ A * (mxkPhi z.1 * mxkPhi z.2) := by
  obtain ⟨C, hC, H⟩ := h.schwartz.bound 0 (2 * k + 8)
  refine ⟨2 ^ k * C, by positivity, ?_⟩
  intro t ht z
  have hpos : 0 < f t z := h.positive t ht z
  have hB := mxk_bracket_one_le z
  have hBsq := mxk_bracket_sq z
  set B := japaneseBracket z with hBdef
  have hH := H t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hpos.le] at hH
  -- (1 + |x|)^2 ≤ 2 B^2
  have hx2 : (1 + ‖z.1‖) ^ 2 ≤ 2 * B ^ 2 := by
    rw [hBsq]
    nlinarith [sq_nonneg (‖z.1‖ - 1), sq_nonneg ‖z.2‖, norm_nonneg z.1]
  have hw : (1 + ‖z.1‖) ^ (2 * k) ≤ 2 ^ k * B ^ (2 * k) := by
    rw [pow_mul, pow_mul]
    have := pow_le_pow_left₀ (by positivity) hx2 k
    calc ((1 + ‖z.1‖) ^ 2) ^ k ≤ (2 * B ^ 2) ^ k := this
      _ = 2 ^ k * (B ^ 2) ^ k := by rw [mul_pow]
  -- the bracket power to the eighth
  have hsq : (1 + ‖z.1‖ ^ 2) ^ 2 * (1 + ‖z.2‖ ^ 2) ^ 2 ≤ B ^ 8 := by
    have ha : 0 ≤ ‖z.1‖ ^ 2 := by positivity
    have hb : 0 ≤ ‖z.2‖ ^ 2 := by positivity
    have key : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (B ^ 2) ^ 2 := by
      rw [hBsq]
      nlinarith [sq_nonneg (‖z.1‖ ^ 2 - 1), sq_nonneg (‖z.2‖ ^ 2 - 1),
        mul_nonneg ha hb]
    have : B ^ 8 = (B ^ 2) ^ 4 := by ring
    rw [this]
    have e2 : (1 + ‖z.1‖ ^ 2) ^ 2 * (1 + ‖z.2‖ ^ 2) ^ 2
        = ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 2 := by ring
    rw [e2]
    have hnn : 0 ≤ (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) := by positivity
    calc ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 2 ≤ ((B ^ 2) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hnn key 2
      _ = (B ^ 2) ^ 4 := by ring
  have hBpos : 0 < B ^ 8 := by positivity
  -- f (1+|x|)^(2k) ≤ 2^k B^(2k) f, and B^(2k) f = B^(-8) (B^(2k+8) f) ≤ C / B^8
  have hfB : f t z * B ^ (2 * k) * B ^ 8 ≤ C := by
    have e : B ^ (2 * k) * B ^ 8 = B ^ (2 * k + 8) := by rw [pow_add]
    calc f t z * B ^ (2 * k) * B ^ 8 = f t z * (B ^ (2 * k) * B ^ 8) := by ring
      _ = B ^ (2 * k + 8) * f t z := by rw [e]; ring
      _ ≤ C := hH
  have hmaj : f t z * (1 + ‖z.1‖) ^ (2 * k) ≤ 2 ^ k * C / B ^ 8 := by
    have hf0 : 0 ≤ f t z := hpos.le
    calc f t z * (1 + ‖z.1‖) ^ (2 * k) ≤ f t z * (2 ^ k * B ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hw hf0
      _ = 2 ^ k * (f t z * B ^ (2 * k)) := by ring
      _ ≤ 2 ^ k * (C / B ^ 8) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hBpos]
          exact hfB
      _ = 2 ^ k * C / B ^ 8 := by ring
  have hinv : 1 / B ^ 8 ≤ mxkPhi z.1 * mxkPhi z.2 := by
    rw [mxkPhi_eq, mxkPhi_eq, ← mul_inv, div_eq_mul_inv, one_mul]
    apply inv_anti₀ (by positivity)
    nlinarith [hsq]
  calc f t z * (1 + ‖z.1‖) ^ (2 * k) ≤ 2 ^ k * C / B ^ 8 := hmaj
    _ = 2 ^ k * C * (1 / B ^ 8) := by ring
    _ ≤ 2 ^ k * C * (mxkPhi z.1 * mxkPhi z.2) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)

end RieszChaos.ProofsB.Mxw
