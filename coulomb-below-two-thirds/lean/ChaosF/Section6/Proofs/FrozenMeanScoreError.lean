module
public import ChaosF.Section6.Proofs.FrozenSpeed

@[expose] public section
namespace ChaosF.S6
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Pointwise error from replacing the left conditional density by the
smooth bump and the pair score by its coarse value. The discarded terms
cost the absolute fine-force mean under that same bump. -/
theorem frozen_score_density_error (b p : Pos → ℝ) (D a : Pos → Pos) (a₀ : Pos)
    (ε δ C : ℝ) (hε : 0≤ε) (hδ : 0≤δ) (hC : 0≤C)
    (hb : ∀ x, 0≤b x) (hp : ∀ x, |p x-b x|≤ε*b x)
    (ha : ∀ x, ‖a x‖≤C) (hδa : ∀ x, ‖a x-a₀‖≤δ) (x : Pos) :
    |p x * inner ℝ (D x) (a x) - b x * inner ℝ (D x) a₀| ≤
      (ε*C+δ)*(b x*‖D x‖) := by
  have he : p x * inner ℝ (D x) (a x) - b x * inner ℝ (D x) a₀ =
      (p x-b x) * inner ℝ (D x) (a x) + b x * inner ℝ (D x) (a x-a₀) := by
    rw [inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |(p x-b x) * inner ℝ (D x) (a x)| + |b x * inner ℝ (D x) (a x-a₀)| := abs_add_le _ _
    _ = |p x-b x| * |inner ℝ (D x) (a x)| + b x * |inner ℝ (D x) (a x-a₀)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hb x)]
    _ ≤ (ε*b x)*(‖D x‖*C) + b x*(‖D x‖*δ) := by
      have h₁ := (abs_real_inner_le_norm (D x) (a x)).trans (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _))
      have h₂ := (abs_real_inner_le_norm (D x) (a x-a₀)).trans (mul_le_mul_of_nonneg_left (hδa x) (norm_nonneg _))
      exact add_le_add (mul_le_mul (hp x) h₁ (abs_nonneg _) (mul_nonneg hε (hb x)))
        (mul_le_mul_of_nonneg_left h₂ (hb x))
    _ = _ := by ring

/-- A speed above the coarse fast threshold absorbs an unweighted shift
error into the saturated coarse score scale. -/
theorem frozen_coarse_speed_absorb (r b w : ℝ) (hr : 0≤r) (hb : 0<b) (hb₁ : b≤1)
    (hw : b/2≤w) : r ≤ 2*(r/b)*min 1 w := by
  have h : b/2 ≤ min 1 w := le_min (by linarith) hw
  calc r = 2*(r/b)*(b/2) := by field_simp
       _ ≤ 2*(r/b)*min 1 w := mul_le_mul_of_nonneg_left h (by positivity)

end ChaosF.S6
