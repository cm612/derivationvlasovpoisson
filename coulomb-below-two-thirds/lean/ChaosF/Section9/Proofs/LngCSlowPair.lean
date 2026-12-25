module

public import ChaosF.Section9.Proofs.LngCSlowForce

/-! The two contributions of a force pair in a box of width U/1000. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

lemma lngC_slow_A_pos {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    0 < lngC_slow_A C D := by unfold lngC_slow_A; positivity

private lemma lngC_slow_cost {U a E F r b Q ρ d : ℝ} (hU : 0 < U) (ha : 0 < a)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hr : 0 ≤ r) (hb : 0 ≤ b) (hQ : 0 ≤ Q)
    (hFr : F*r ≤ 8*b) (hE' : U*E ≤ 1/a) (hd : d ≤ ρ + r/a) :
    F*r/U * (Q + E) + F*d / U^2 ≤
      F * ρ / U^2 + 16 * b / U^2 * (1/a + U*Q) := by
  calc
    _ ≤ (8*b)/U * (Q + E) + F*(ρ + r/a) / U^2 := by gcongr
    _ = F*ρ/U^2 + 8*b/U^2*(U*Q) + 8*b/U^2*(U*E) + F*r/U^2*(1/a) := by field_simp; ring
    _ ≤ F*ρ/U^2 + 8*b/U^2*(U*Q) + 8*b/U^2*(1/a) + 8*b/U^2*(1/a) := by gcongr
    _ ≤ _ := by
      exact le_of_sub_nonneg (by ring_nf; positivity)

lemma lngC_slow_pair {L ε C D a U s x y ρ b r : ℝ} (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ D * ‖x - y‖)
    (ha : 0 < a) (hU : 0 < U) (hε : 0 < ε) (hs : s ∈ Icc 0 a) (c z z' : Phase)
    (hx : |lngC_slow_log ε x| ≤ L) (hy : |lngC_slow_log ε y| ≤ L) (v : Pos)
    (hxy : |x-y| ≤ r) (hρ : 0 ≤ ρ) (hd : ‖z-z'‖ ≤ ρ + r/a) (hb : 0 ≤ b) (hFr : ‖v‖*r ≤ 8*b)
    (hE : U * (Real.exp (-L) / ε) ≤ 1/a) :
    |lngC_slow_force L ε a (U/1000) c z s x v - lngC_slow_force L ε a (U/1000) c z' s y v| ≤
      lngC_slow_A C D * L^3 * (2 * (‖v‖ * min ρ U / U^2) +
        if ρ ≤ U then 16 * b / U^2 * (1/a + U * lngC_slow_Q L ε (U/1000) c z x) else 0) := by
  have h0 := zero_le_one.trans hL
  have hA := lngC_slow_A_pos hC hD
  split_ifs with hr
  · rw [min_eq_left hr]
    have hQ := lngC_slow_Q_nonneg h0 hε (U/1000) c z x
    have h1 := lngC_slow_force_space hL hC hD h ha hU hε hs c z hx hy v
    have h2 := lngC_slow_force_mark hL hC hD h h' ha hU hs c z z' hy v
    refine (abs_sub_le _ (lngC_slow_force L ε a (U/1000) c z s y v) _).trans
      ((add_le_add h1 h2).trans ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc := lngC_slow_cost hU ha (by positivity) (norm_nonneg v)
      ((abs_nonneg _).trans hxy) hb hQ hFr hE hd
    refine le_trans ?_ (hc.trans ?_)
    · gcongr
    · linarith only [show 0 ≤ ‖v‖ * ρ / U^2 by positivity]
  · rw [min_eq_right (le_of_not_ge hr), add_zero]
    have h1 := lngC_slow_force_bound hL hC hD h ha hU hs c z hx v
    have h2 := lngC_slow_force_bound hL hC hD h ha hU hs c z' hy v
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    field_simp
    ring

end ChaosF.Proofs
