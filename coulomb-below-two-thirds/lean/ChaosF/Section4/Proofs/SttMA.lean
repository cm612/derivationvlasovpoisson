module

public import ChaosF.Section4.Proofs.SttH
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.FdiffNearPosBound
public import ChaosF.Section4.Proofs.SttA

/-! # `signed_to_triple`: helpers of the mean share `stt_MeanPiece` (P3, see `SttM.lean`) -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

theorem stt_sq_aux {X M c : ℝ} (hX : 0 ≤ X) (hM : 0 ≤ M) (hc : 0 ≤ c) (h : X ^ 2 ≤ M ^ 2 * c) :
    X ≤ M * (c + 1) := by
  refine not_lt.1 fun hlt => ?_
  have hY : 0 ≤ M * (c + 1) := mul_nonneg hM (by linarith)
  have h2 : (M * (c + 1)) ^ 2 < X ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < X + M * (c + 1) by linarith)]
  have h3 : (M * (c + 1)) ^ 2 - M ^ 2 * c = M ^ 2 * (c ^ 2 + c + 1) := by ring
  have h4 : 0 ≤ M ^ 2 * (c ^ 2 + c + 1) := mul_nonneg (sq_nonneg M) (by positivity)
  linarith

theorem stt_isList_mono {N : ℕ} (I : Step N) (Z : ℝ → Config N) {Λ Λ' : ℝ} {m₁ : ℕ} {S : Finset (Fin N)}
    (hΛ : Λ ≤ Λ') (hP : 0 ≤ I.P) (h : I.IsList Z Λ m₁ S) : I.IsList Z Λ' m₁ S where
  closed := h.closed
  avoid := h.avoid
  bounded := h.bounded
  speed := h.speed
  missing := h.missing.trans (mul_le_mul_of_nonneg_right hΛ hP)

theorem stt_inv_pow_le {q r ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hρ : r ≤ ρ) :
    q / ρ ^ 3 ≤ r⁻¹ * (q / ρ ^ 2) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hr hρ
  have e : r⁻¹ * (q / ρ ^ 2) = q / (r * ρ ^ 2) := by
    field_simp
  rw [e]
  have hc : r * ρ ^ 2 ≤ ρ ^ 3 := by
    calc r * ρ ^ 2 ≤ ρ * ρ ^ 2 := mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
      _ = ρ ^ 3 := by ring
  exact div_le_div_of_nonneg_left hq (mul_pos hr (pow_pos hρ0 2)) hc

theorem stt_pr_bounds {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (hε : 0 < E.ε N) (ht : I.a ≤ I.b) :
    E.ε N ≤ I.pr E back z z' ∧ ∀ t ∈ Icc I.a I.b,
      I.pr E back z z' ≤ max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ := by
  have hlow : ∀ x ∈ (fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) '' Icc I.a I.b,
      E.ε N ≤ x := by
    rintro x ⟨u, _, rfl⟩
    exact le_max_left _ _
  have hne : ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) '' Icc I.a I.b).Nonempty :=
    ⟨_, I.a, left_mem_Icc.2 ht, rfl⟩
  exact ⟨le_csInf hne hlow, fun t ht' => csInf_le ⟨E.ε N, hlow⟩ ⟨t, ht', rfl⟩⟩

theorem stt_dwell_int {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (ht : I.InTime E.T)
    (hdw : ∫ v in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.path E back v z).1 - (I.path E back v z').1‖) ^ 2 ≤
      16 * I.pb E back z z') :
    ∫ t in I.a..I.b, charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 2 ≤
      16 * I.pb E back z z' := by
  rw [intervalIntegral.integral_of_le ht.order, ← integral_Icc_eq_integral_Ioc]
  exact hdw

/-- The near pairs: the integral of `q/ρ³` is at most `16 b / r`. -/
theorem stt_near_X {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (ht : I.InTime E.T)
    (hε : 0 < E.ε N) (hq : 0 ≤ charge N)
    (hc : ContinuousOn (fun t => max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) (Icc I.a I.b))
    (hD : ∫ v in Icc I.a I.b, charge N / (max (E.ε N) ‖(I.path E back v z).1 - (I.path E back v z').1‖) ^ 2 ≤
      16 * I.pb E back z z') :
    ∫ t in I.a..I.b, charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 3 ≤
      16 * (I.pb E back z z' / I.pr E back z z') := by
  obtain ⟨hr1, hr2⟩ := stt_pr_bounds I E back z z' hε ht.order
  have hr : 0 < I.pr E back z z' := lt_of_lt_of_le hε hr1
  have hc2 : ContinuousOn (fun t => charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 2)
      (Icc I.a I.b) :=
    continuousOn_const.div (hc.pow 2) (fun t _ => pow_ne_zero 2 (lt_of_lt_of_le hε (le_max_left _ _)).ne')
  have hc3 : ContinuousOn (fun t => charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 3)
      (Icc I.a I.b) :=
    continuousOn_const.div (hc.pow 3) (fun t _ => pow_ne_zero 3 (lt_of_lt_of_le hε (le_max_left _ _)).ne')
  have hc2' : ContinuousOn (fun t => (I.pr E back z z')⁻¹ *
      (charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 2)) (Icc I.a I.b) :=
    continuousOn_const.mul hc2
  calc ∫ t in I.a..I.b, charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 3
      ≤ ∫ t in I.a..I.b, (I.pr E back z z')⁻¹ *
          (charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 2) :=
        intervalIntegral.integral_mono_on ht.order (hc3.intervalIntegrable_of_Icc ht.order)
          (hc2'.intervalIntegrable_of_Icc ht.order)
          (fun t ht' => stt_inv_pow_le hq hr (hr2 t ht'))
    _ = (I.pr E back z z')⁻¹ * ∫ t in I.a..I.b,
          charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (I.pr E back z z')⁻¹ * (16 * I.pb E back z z') :=
        mul_le_mul_of_nonneg_left (stt_dwell_int I E back z z' ht hD) (inv_nonneg.2 hr.le)
    _ = 16 * (I.pb E back z z' / I.pr E back z z') := by ring

/-- The far pairs: the integral of `q/ρ³` is at most `h B⁺`, since `ρ ≥ max(d₊, |x̄|)`. -/
theorem stt_far_X {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) (ht : I.InTime E.T)
    (hε : 0 < E.ε N) (hq : 0 ≤ charge N) (hh : 0 < I.h) (hd : 0 < dPlus I.h N)
    (hfar : dPlus I.h N < I.pr E back z z')
    (hc1 : ContinuousOn (fun t => max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) (Icc I.a I.b))
    (hc2 : ContinuousOn (fun t => max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) (Icc I.a I.b)) :
    ∫ t in I.a..I.b, charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 3 ≤
      I.h * I.Bker E back (dPlus I.h N) z z' := by
  have hB : I.h * I.Bker E back (dPlus I.h N) z z' =
      charge N * ∫ t in I.a..I.b, (max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ ^ 3)⁻¹ := by
    unfold Step.Bker
    field_simp
  rw [hB]
  have hc3 : ContinuousOn (fun t => charge N / (max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖) ^ 3)
      (Icc I.a I.b) :=
    continuousOn_const.div (hc1.pow 3) (fun t _ => pow_ne_zero 3 (lt_of_lt_of_le hε (le_max_left _ _)).ne')
  have hc4 : ContinuousOn (fun t => charge N *
      (max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ ^ 3)⁻¹) (Icc I.a I.b) :=
    continuousOn_const.mul ((hc2.pow 3).inv₀ (fun t _ => pow_ne_zero 3 (lt_of_lt_of_le hd (le_max_left _ _)).ne'))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.order (hc3.intervalIntegrable_of_Icc ht.order)
    (hc4.intervalIntegrable_of_Icc ht.order) (fun t ht' => ?_)
  obtain ⟨_, hr2⟩ := stt_pr_bounds I E back z z' hε ht.order
  have hρ1 : dPlus I.h N ≤ max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ :=
    (hfar.trans_le (hr2 t ht')).le
  have hρ2 : ‖(I.path E back t z).1 - (I.path E back t z').1‖ ≤ max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ :=
    le_max_right _ _
  have hM0 : 0 < max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ := lt_of_lt_of_le hd (le_max_left _ _)
  have hMρ : max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ ≤
      max (E.ε N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ := max_le hρ1 hρ2
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hM0 3) (pow_le_pow_left₀ hM0.le hMρ 3)) hq

/-- The row condition of `FdiffTests` on the inner list, from the rows of the contact list. -/
theorem stt_row_cond {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hd : 0 < I.d) (back : Bool) (Z : ℝ → Config N) (S₀ : Finset (Fin N)) (Λ : ℝ)
    (hrows : ∀ i ∈ S₀, ∫ u in I.a..I.b, ∑ k ∈ univ.erase i,
      charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖ ^ 3 ≤ Λ * (I.h * charge N / I.d ^ 3)) :
    ∀ i ∈ S₀, ∑ j ∈ S₀.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) ≤
      Λ * (charge N / I.d ^ 3) := by
  intro i hi
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have h5 : ∑ j ∈ S₀.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) ≤
      ∑ j ∈ univ.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) := by
    refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ _)) (fun j _ _ => ?_)
    unfold Step.Bker
    exact mul_nonneg (div_nonneg hq hh.le)
      (intervalIntegral.integral_nonneg ht.order fun u _ => inv_nonneg.2 (pow_nonneg (le_trans hd.le (le_max_left _ _)) 3))
  have hci (j : Fin N) : ContinuousOn (fun u => charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ ^ 3)
      (Icc I.a I.b) :=
    continuousOn_const.div
      ((continuousOn_const.sup (((stt_ref_cont hE Z I ht back i).fst).sub
        ((stt_ref_cont hE Z I ht back j).fst)).norm).pow 3)
      (fun u _ => (pow_pos (lt_of_lt_of_le hd (le_max_left _ _)) 3).ne')
  have h6 : ∑ j ∈ univ.erase i, I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) j) =
      I.h⁻¹ * ∫ u in I.a..I.b, ∑ j ∈ univ.erase i,
        charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ ^ 3 := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hci j).intervalIntegrable_of_Icc ht.order), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold Step.Bker
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    unfold Step.ref Env.bar Step.path
    ring_nf
  have h7 : I.h⁻¹ * (Λ * (I.h * charge N / I.d ^ 3)) = Λ * (charge N / I.d ^ 3) := by
    field_simp
  exact h5.trans (h6.le.trans ((mul_le_mul_of_nonneg_left (hrows i hi) (inv_nonneg.2 hh.le)).trans_eq h7))

/-- Numerics: the polynomial losses are absorbed by `p h` with room `N^{-1/10}`. -/
theorem stt_numerics {N : ℕ} (hN : 2 ≤ N) :
    (N:ℝ) ^ (1 / 10 : ℝ) * (N:ℝ) ^ eta * (scH N) ^ 3 ≤ (N:ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * scH N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hh : scH N = (N:ℝ) ^ ((-260880:ℝ) * eta) := by
    unfold scH powScale; congr 1; push_cast; ring
  have hh0 : 0 < scH N := by unfold scH powScale; positivity
  have hp : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
  have key : (N:ℝ) ^ ((2:ℝ) / 10 + eta) * (scH N) ^ 2 ≤ likelihoodScale N := by
    rw [hh, hp, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
  have e1 : (N:ℝ) ^ (1 / 10 : ℝ) * (N:ℝ) ^ eta = (N:ℝ) ^ (-(1 / 10 : ℝ)) * (N:ℝ) ^ ((2:ℝ) / 10 + eta) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    ring
  calc (N:ℝ) ^ (1 / 10 : ℝ) * (N:ℝ) ^ eta * (scH N) ^ 3
      = ((N:ℝ) ^ (1 / 10 : ℝ) * (N:ℝ) ^ eta) * (scH N) ^ 3 := rfl
    _ = ((N:ℝ) ^ (-(1 / 10 : ℝ)) * (N:ℝ) ^ ((2:ℝ) / 10 + eta)) * (scH N) ^ 3 := by rw [e1]
    _ = (N:ℝ) ^ (-(1 / 10 : ℝ)) * scH N * ((N:ℝ) ^ ((2:ℝ) / 10 + eta) * (scH N) ^ 2) := by ring
    _ ≤ (N:ℝ) ^ (-(1 / 10 : ℝ)) * scH N * likelihoodScale N :=
        mul_le_mul_of_nonneg_left key (mul_nonneg (Real.rpow_nonneg hn.le _) hh0.le)
    _ = (N:ℝ) ^ (-(1 / 10 : ℝ)) * (likelihoodScale N * scH N) := by ring

end ChaosF.Proofs
