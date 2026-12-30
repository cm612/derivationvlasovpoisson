module

public import RieszChaos.ProofsB.Cut.TrpTriangle

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- The distinct-prediction row at three labels, conditional on E1 and E2. -/
theorem cut_triple_triangle_time (H1 : cut_E1) (H2 : cut_E2) (D : CutTrial) :
    cut_uniform D (fun _ => 1) fun n N s K =>
      ∀ a b : CutTripleIndex N, cut_six_count (a,b) = 3 →
      ¬cut_triple_same_prediction a b →
      ∀ β : ℝ → ℝ, Measurable β → (∀ t, |β t| ≤ 1) →
      ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
      (∀ z w, |Θ z w| ≤ switchS D.row N z w) →
      let μ := productLaw (D.F N) s N
      let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
      Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤ K *
        (signH D.row N)^2 * (signRstar D.row N)^(2 + 2 * (D.row.d : ℝ)) *
        cut_tri_scale D.row N := by
  filter_upwards [H1 D, H2 D] with n h1 h2
  intro η hη
  obtain ⟨_, _, h1⟩ := h1 η hη
  obtain ⟨C,hC,h2⟩ := h2 η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h1,h2,eventually_ge_atTop (1 : ℕ),S11.eventually_forty_m_le_h D.row D.hrow]
    with N h1 h2 hN hm
  intro s hs a b hc hne β hβ hβb Θ hΘ hΘb
  let R := signRstar D.row N
  let d : ℝ := D.row.d
  let T := cut_tri_scale D.row N
  let K := C * (N : ℝ)^η
  let B := K * T * (R ^ (1+d))^2
  have hB : 0 ≤ B := by
    dsimp [B,K,T,R,cut_tri_scale,signH,signm,signRstar,signB,predictionTheta,lengthScale]
    positivity
  have hm₀ : 0 ≤ signm D.row N := (lengthScale_pos D.row.m hN).le
  have hmh : 20 * signm D.row N ≤ signH D.row N := by linarith
  have hh := cut_triple_incident_time D n N hN s hs hmh
    (fun i j hij => (h1 s hs i j hij).1) a b β hβ hβb Θ hΘ hΘb hB
    (fun u hu v hv hi => cut_triple_triangle_fixed D n N hN s a b hc hne Θ hΘb u v hi
      (fun i j k hij hk t t' ht => by
        have hmem : t ∈ Icc (20 * signm D.row N) (signH D.row N) ∧
            t' ∈ Icc (20 * signm D.row N) (signH D.row N) := by
          rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hu,hv⟩
          · exact ⟨hv,hu⟩
        have H := h2 s hs i j k hij hk t hmem.1 t' hmem.2
        exact ⟨H.1,H.2.1⟩))
  have hR : 0 ≤ R := (lengthScale_pos D.row.Rstar hN).le
  have he : (R ^ (1+d))^2 = R ^ (2 + 2*d) := by
    rw [← Real.rpow_mul_natCast hR]
    congr 1
    push_cast
    ring
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  unfold B
  rw [he, mul_one]
  dsimp [K,R,d,T]
  ring

end RieszChaos.ProofsB
