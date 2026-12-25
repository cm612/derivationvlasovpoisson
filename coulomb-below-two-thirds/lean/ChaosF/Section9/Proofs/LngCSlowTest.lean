module

public import ChaosF.Section9.Proofs.LngCSlowBump
public import ChaosF.Section9.Proofs.LngCSlowLog
public import ChaosF.Section3.Proofs.EncCountB

/-! # Tests with a logarithmic primitive on transported boxes -/

@[expose] public section

namespace ChaosF.Proofs

open Set

noncomputable def lngC_slow_Q (L ε w : ℝ) (c z : Phase) (x : ℝ) :=
  lngC_slow_B L w c z / (ε + |x|)

noncomputable def lngC_slow_test (L ε w : ℝ) (c z : Phase) (x : ℝ) :=
  lngC_slow_B L w c z * (lngC_slow_log ε x - L)

noncomputable def lngC_slow_force (L ε a w : ℝ) (c z : Phase) (s x : ℝ) (v : Pos) :=
  lngC_slow_G L a w c z s v * (lngC_slow_log ε x - L)

lemma lngC_slow_test_deriv {a w σ u : ℝ} {I : Set ℝ} {X V : ℝ → Pos} {v : Pos}
    (hX : HasDerivWithinAt X (V u) I u) (hV : HasDerivWithinAt V v I u)
    (L : ℝ) (c : Phase) {ε : ℝ} (hε : 0 < ε) {ξ : ℝ → ℝ} {vξ : ℝ}
    (hξ : HasDerivWithinAt ξ vξ I u) :
    HasDerivWithinAt
      (fun y => lngC_slow_test L ε w c (Sparse.mark a σ y (X y, V y)) (ξ y))
      (lngC_slow_force L ε a w c (Sparse.mark a σ u (X u, V u)) (u - σ) (ξ u) v +
        lngC_slow_Q L ε w c (Sparse.mark a σ u (X u, V u)) (ξ u) * vξ) I u := by
  have hlog := ((lngC_slow_log_deriv hε (ξ u)).comp_hasDerivWithinAt u hξ).sub_const L
  refine ((lngC_slow_bump_deriv hX hV L c).mul hlog).congr_deriv ?_
  simp only [lngC_slow_force, lngC_slow_Q, Function.comp_apply]
  ring

lemma lngC_slow_test_range {L ε w : ℝ} (hL : 0 ≤ L) (c z : Phase) (x : ℝ)
    (hx : |lngC_slow_log ε x| ≤ L) : lngC_slow_test L ε w c z x ∈ Icc (-2*L) 0 := by
  obtain ⟨hb₀, hb⟩ := lngC_slow_bump_range hL (w⁻¹ • (z-c))
  change 0 ≤ lngC_slow_B L w c z at hb₀
  change lngC_slow_B L w c z + Real.exp (-L) ≤ 1 at hb
  have hb₁ : lngC_slow_B L w c z ≤ 1 := by linarith [Real.exp_pos (-L)]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  unfold lngC_slow_test
  constructor
  · calc
      _ ≤ lngC_slow_B L w c z * (-2 * L) := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hb₁ (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb₀
  · exact mul_nonpos_of_nonneg_of_nonpos hb₀ (by linarith)

lemma lngC_slow_force_add (L ε a w : ℝ) (c z : Phase) (s x : ℝ) (v v' : Pos) :
    lngC_slow_force L ε a w c z s x (v + v') =
      lngC_slow_force L ε a w c z s x v + lngC_slow_force L ε a w c z s x v' := by
  simp only [lngC_slow_force, lngC_slow_G, ec_G_add, mul_add, add_mul]

lemma lngC_slow_force_neg (L ε a w : ℝ) (c z : Phase) (s x : ℝ) (v : Pos) :
    lngC_slow_force L ε a w c z s x (-v) = -lngC_slow_force L ε a w c z s x v := by
  simp only [lngC_slow_force, lngC_slow_G, ec_G_neg, mul_neg, neg_mul]

lemma lngC_slow_force_sum {ι : Type*} (L ε a w : ℝ) (c z : Phase) (s x : ℝ)
    (A : Finset ι) (v : ι → Pos) :
    lngC_slow_force L ε a w c z s x (∑ i ∈ A, v i) =
      ∑ i ∈ A, lngC_slow_force L ε a w c z s x (v i) := by
  simp only [lngC_slow_force, lngC_slow_G, ec_G_sum, Finset.mul_sum, Finset.sum_mul]

end ChaosF.Proofs
