module

public import VPFPChaos.Tracking.H4.H4WeightDeriv
public import VPFPChaos.Tracking.H1Time.Measurability

/-!
# H4 support: H1 energy bracket for the spatial weight `𝒲_k`

For the time-independent weight `𝒲_k` (independent of velocities), the H1
bracket `trkH1_bracketT` reduces to the spatial transport term
`∑ i ⟨v_i, 𝒲_k⁻¹ ∇_{x_i} 𝒲_k⟩`; all velocity derivatives and the time
derivative vanish.

Main declarations: `trkH4_Wcal_v_update`, `trkH4_H1_bracket_Wcal`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H1Time

/-- Replacing only the velocity of particle `i` leaves `𝒲_k` unchanged. -/
lemma trkH4_Wcal_v_update (m : ℝ) (q : ℕ) {k : ℕ} (z : Fin k → Phase)
    (i : Fin k) (v : Pos) :
    trkH4_Wcal m q k (Function.update z i ((z i).1, v)) = trkH4_Wcal m q k z := by
  unfold trkH4_Wcal
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpos : (Function.update z i ((z i).1, v) j).1 = (z j).1 := by
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [hpos]

/-- H1 bracket for `w = 𝒲_k`: only the spatial transport term survives. -/
lemma trkH4_H1_bracket_Wcal {m : ℝ} {q : ℕ} {k : ℕ} (ν : ℝ)
    (b : ℝ → (Fin k → Phase) → Fin k → Pos) (s : ℝ) (z : Fin k → Phase) :
    trkH1_bracketT q ν b (fun _ : ℝ => trkH4_Wcal m q k) (s, z)
      = (∑ i : Fin k, inner ℝ (z i).2
          (gradient (fun x : Pos =>
            trkH4_Wcal m q k (Function.update z i (x, (z i).2))) (z i).1)) /
          trkH4_Wcal m q k z := by
  unfold trkH1_bracketT
  have htime : fderiv ℝ (fun r : ℝ => trkH4_Wcal m q k z) s 1 = 0 := by simp
  have hv_grad : ∀ i : Fin k,
      gradient (fun v : Pos => Real.log
          (trkH4_Wcal m q k (Function.update z i ((z i).1, v)))) (z i).2 = 0 := by
    intro i
    have hfun : (fun v : Pos => Real.log
        (trkH4_Wcal m q k (Function.update z i ((z i).1, v))))
        = fun _ => Real.log (trkH4_Wcal m q k z) := by
      funext v
      rw [trkH4_Wcal_v_update]
    rw [hfun]
    simp
  have hv_deriv : ∀ i : Fin k,
      gradient (fun v : Pos =>
        trkH4_Wcal m q k (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
    intro i
    have hfun : (fun v : Pos => trkH4_Wcal m q k (Function.update z i ((z i).1, v)))
        = fun _ => trkH4_Wcal m q k z := by
      funext v
      rw [trkH4_Wcal_v_update]
    rw [hfun]
    simp
  have hv_lap : ∀ i : Fin k,
      Laplacian.laplacian (fun v : Pos =>
        trkH4_Wcal m q k (Function.update z i ((z i).1, v))) (z i).2 = 0 := by
    intro i
    have hfun : (fun v : Pos => trkH4_Wcal m q k (Function.update z i ((z i).1, v)))
        = fun _ => trkH4_Wcal m q k z := by
      funext v
      rw [trkH4_Wcal_v_update]
    rw [hfun]
    simp
  simp [hv_deriv, hv_lap, hv_grad, div_eq_mul_inv]

/-- Uniform bound on the H1 bracket for `𝒲_k` by the total velocity:
`|trkH1_bracketT q ν b 𝒲_k (s,z)| ≤ m(q-1) ∑_i |v_i|`. -/
lemma trkH4_H1_bracket_Wcal_bound {m : ℝ} (hm : 0 ≤ m) {q : ℕ} (hq : 1 ≤ q)
    {k : ℕ} (ν : ℝ) (b : ℝ → (Fin k → Phase) → Fin k → Pos) (s : ℝ)
    (z : Fin k → Phase) :
    |trkH1_bracketT q ν b (fun _ : ℝ => trkH4_Wcal m q k) (s, z)|
      ≤ m * ((q : ℝ) - 1) * ∑ i : Fin k, ‖(z i).2‖ := by
  rw [trkH4_H1_bracket_Wcal, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin k,
      |inner ℝ (z i).2
          (gradient (fun x : Pos =>
            trkH4_Wcal m q k (Function.update z i (x, (z i).2))) (z i).1) /
          trkH4_Wcal m q k z|
        ≤ m * ((q : ℝ) - 1) * ‖(z i).2‖ :=
    fun i => trkH4_Wcal_x_transport_bound hm hq z i (z i).2
  calc ∑ i : Fin k,
        |inner ℝ (z i).2
            (gradient (fun x : Pos =>
              trkH4_Wcal m q k (Function.update z i (x, (z i).2))) (z i).1) /
            trkH4_Wcal m q k z|
      ≤ ∑ i : Fin k, m * ((q : ℝ) - 1) * ‖(z i).2‖ :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = m * ((q : ℝ) - 1) * ∑ i : Fin k, ‖(z i).2‖ := by
        rw [← Finset.mul_sum]

end VPFPChaos.Tracking.H4
