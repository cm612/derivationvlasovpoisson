module

public import RieszChaos.ProofsB.SoftReverse.SdfcCross
public import RieszChaos.ProofsB.SoftReverse.SdfcMean

/-! # C3: the covariance of `A_t` (prefix `sdfc_`)

`sdfc_pair_op`: abstract two-time expansion `⟨A_s, A_v⟩ - ⟨J_s, J_v⟩ = ⟨E_s,E_v⟩ - ⟨E_v,J_s⟩ - ⟨E_s,J_v⟩`
with `E = A + J`, bounded by the cross estimate `sdfc_cross` (C3a) and the HS bound of `E`. -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open RieszChaos RieszChaos.Proofs

universe u

/-- The abstract two-time pairing bound (`s ≤ v ≤ τ`). -/
lemma sdfc_pair_op {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type u} (b : HilbertBasis ι ℝ H) {T U : ℝ → H →L[ℝ] H} {τ M K w Cc Cx : ℝ}
    (F : LeadFamily T U τ M K w) {s v : ℝ} (hs0 : 0 ≤ s) (hsv : s ≤ v) (hvτ : v ≤ τ)
    (hJs : IsHilbertSchmidt (famJ T s)) (hJv : IsHilbertSchmidt (famJ T v))
    (hX : IsHilbertSchmidt (famA U s)) (hZ : IsHilbertSchmidt (famA U v))
    (hcs : ∀ hE : IsHilbertSchmidt (famA U s + famJ T s), hsNorm _ hE ≤ Cc * s ^ 2)
    (hcv : ∀ hE : IsHilbertSchmidt (famA U v + famJ T v), hsNorm _ hE ≤ Cc * v ^ 2)
    (hCx : |hsInner b (famA U v + famJ T v) (famJ T s)| ≤
      Cx * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJs)) :
    |hsInner b (famA U s) (famA U v) - hsInner b (famJ T s) (famJ T v)| ≤
      Cc * s ^ 2 * (Cc * v ^ 2) + Cx * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJs) +
        Cc * s ^ 2 * hsNorm (famJ T v) hJv := by
  have hEs : IsHilbertSchmidt (famA U s + famJ T s) := RieszChaos.Proofs.hl_isHilbertSchmidt_add hX hJs
  have hEv : IsHilbertSchmidt (famA U v + famJ T v) := RieszChaos.Proofs.hl_isHilbertSchmidt_add hZ hJv
  have h1 : hsInner b (famA U s) (famA U v + famJ T v) =
      hsInner b (famA U s) (famA U v) + hsInner b (famA U s) (famJ T v) :=
    hsInner_add_right b hX hZ hJv
  have h2 : hsInner b (famA U s + famJ T s) (famA U v + famJ T v) =
      hsInner b (famA U s) (famA U v + famJ T v) + hsInner b (famJ T s) (famA U v + famJ T v) :=
    hsInner_add_left b hX hJs hEv
  have h3 : hsInner b (famA U s + famJ T s) (famJ T v) =
      hsInner b (famA U s) (famJ T v) + hsInner b (famJ T s) (famJ T v) :=
    hsInner_add_left b hX hJs hJv
  have h4 : hsInner b (famA U v + famJ T v) (famJ T s) =
      hsInner b (famJ T s) (famA U v + famJ T v) :=
    cov_hsInner_comm b hEv hJs
  have key : hsInner b (famA U s) (famA U v) - hsInner b (famJ T s) (famJ T v) =
      hsInner b (famA U s + famJ T s) (famA U v + famJ T v) -
        hsInner b (famA U s + famJ T s) (famJ T v) -
        hsInner b (famJ T s) (famA U v + famJ T v) := by
    linarith [h1, h2, h3]
  rw [key]
  have hEsn : 0 ≤ hsNorm _ hEs := hsNorm_nonneg _ _
  have hEvn : 0 ≤ hsNorm _ hEv := hsNorm_nonneg _ _
  have hJvn : 0 ≤ hsNorm (famJ T v) hJv := hsNorm_nonneg _ _
  have hCs := hcs hEs
  have hCv := hcv hEv
  have hCS1 : |hsInner b (famA U s + famJ T s) (famA U v + famJ T v)| ≤
      Cc * s ^ 2 * (Cc * v ^ 2) :=
    le_trans (hsInner_cauchy_schwarz b hEs hEv)
      (mul_le_mul hCs hCv hEvn (le_trans hEsn hCs))
  have hCS2 : |hsInner b (famA U s + famJ T s) (famJ T v)| ≤ Cc * s ^ 2 * hsNorm (famJ T v) hJv := by
    have := hsInner_cauchy_schwarz b hEs hJv
    exact this.trans (mul_le_mul_of_nonneg_right hCs hJvn)
  have hCx' : |hsInner b (famJ T s) (famA U v + famJ T v)| ≤
      Cx * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJs) := by
    rw [h4] at hCx
    exact hCx

  calc _ ≤ |hsInner b (famA U s + famJ T s) (famA U v + famJ T v) -
        hsInner b (famA U s + famJ T s) (famJ T v)| +
        |hsInner b (famJ T s) (famA U v + famJ T v)| := abs_sub _ _
    _ ≤ (|hsInner b (famA U s + famJ T s) (famA U v + famJ T v)| +
        |hsInner b (famA U s + famJ T s) (famJ T v)|) +
        |hsInner b (famJ T s) (famA U v + famJ T v)| := by
          gcongr
          exact abs_sub _ _
    _ ≤ Cc * s ^ 2 * (Cc * v ^ 2) + Cc * s ^ 2 * hsNorm (famJ T v) hJv +
        Cx * (K * s * v ^ 2 + w * v ^ 2 * hsNorm (famJ T s) hJs) := by
          linarith [hCS1, hCS2, hCx']
    _ = _ := by ring

end RieszChaos.ProofsB
