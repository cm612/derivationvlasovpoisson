module

public import RieszChaos.ProofsB.Cut.TrpTriangleTime
public import RieszChaos.ProofsB.Cut.TrpForestInputs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

private theorem cut_triple_repeated_count {N : ℕ} (a b : CutTripleIndex N)
    (hp : cut_triple_same_prediction a b) :
    cut_six_count (a,b) = 3 ∨ cut_six_count (a,b) = 4 := by
  have hr := cut_triple_label_range (a,b)
  simp only [Finset.mem_Icc] at hr
  let A : Finset (Fin N) := {a.i,a.j,a.k}
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  have hA : A.card = 3 := by simp [A,a.hij,hi.symm,hj.symm]
  have hB : ({b.i,b.j,b.k} : Finset (Fin N)) ⊆ insert b.k A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · apply Finset.mem_insert_of_mem
      rcases hp with ⟨h,_⟩ | ⟨h,_⟩
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · apply Finset.mem_insert_of_mem
      rcases hp with ⟨_,h⟩ | ⟨_,h⟩
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
  have hc : cut_six_count (a,b) ≤ 4 := by
    unfold cut_six_count
    rw [cut_triple_labels_union]
    have hU : A ∪ ({b.i,b.j,b.k} : Finset (Fin N)) ⊆ insert b.k A :=
      Finset.union_subset (fun _ hx => Finset.mem_insert_of_mem hx) hB
    exact (Finset.card_le_card hU).trans ((Finset.card_insert_le b.k A).trans_eq (by rw [hA]))
  omega

set_option maxHeartbeats 650000 in
/-- The five incident rows follow from the retained-edge forest moments and
the local triangle and repeated-prediction estimates. -/
theorem cut_triple_incident_of_forest (H1 : cut_E1) (H2 : cut_E2)
    (HF : cut_triple_distinct_forest) (HR : cut_triple_repeated_forest) :
    cut_triple_incident := by
  intro D
  filter_upwards [H1 D, cut_triple_triangle_time H1 H2 D, HF D, HR D]
    with n h1 ht hf hr
  intro η hη
  obtain ⟨_,_,h1⟩ := h1 η hη
  obtain ⟨Ct,hCt,ht⟩ := ht η hη
  obtain ⟨Cf,hCf,hf⟩ := hf η hη
  obtain ⟨Cr,hCr,hr⟩ := hr η hη
  let C := Ct + Cf + Cr
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [h1,ht,hf,hr,eventually_ge_atTop (1 : ℕ),S11.eventually_forty_m_le_h D.row D.hrow]
    with N h1 ht hf hr hN hm
  intro s hs a b hab β hβ hβb Θ hΘ hΘb
  let K := C * (N : ℝ)^η
  let P := cut_six_count (a,b)
  let h := signH D.row N
  let R := signRstar D.row N
  let M := signM D.row N
  let d : ℝ := D.row.d
  let T := cut_tri_scale D.row N
  have hk₀ : 0 ≤ K := by dsimp [K,C]; positivity
  have hM : 0 ≤ M := by dsimp [M,signM,signm,lengthScale]; positivity
  have hh : 0 ≤ h := (lengthScale_pos D.row.h hN).le
  have hR : 0 ≤ R := (lengthScale_pos D.row.Rstar hN).le
  have hT : 0 ≤ T := by dsimp [T,cut_tri_scale,signH,signm,signRstar,signB,predictionTheta,lengthScale]; positivity
  have hKt : Ct * (N : ℝ)^η ≤ K := by
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hKf : Cf * (N : ℝ)^η ≤ K := by
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hKr : Cr * (N : ℝ)^η ≤ K := by
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hm₀ : 0 ≤ signm D.row N := (lengthScale_pos D.row.m hN).le
  have hmh : 20 * signm D.row N ≤ h := by dsimp [h]; linarith
  have hrep := fun i j hij => (h1 s hs i j hij).1
  have hrange : 3 ≤ P ∧ P ≤ 5 := by
    have hw := cut_triple_label_range (a,b)
    have hn : P ≠ 6 := fun e => hab ((cut_triple_label_six e))
    simp only [Finset.mem_Icc] at hw
    dsimp [P] at *
    omega
  change _ ∧ _ ≤ (K * 1) * cut_triple_unit D.row N P
  rw [mul_one]
  by_cases hp : cut_triple_same_prediction a b
  · have hc := cut_triple_repeated_count a b hp
    have hmain := cut_triple_repeated_majorant D n N hN s hs hmh a b hp β hβ hβb Θ hΘ hΘb
      (hrep a.i a.j a.hij)
    have hforest := hr s hs a b hp hc
    refine ⟨hmain.1, (le_abs_self _).trans (hmain.2.2.trans
      (hforest.trans ?_))⟩
    have hweak : Cr * (N : ℝ)^η * 1 * h * R ^ (2*d) * M^(P-2) ≤
        K * (h * R ^ (2*d) * M^(P-2)) := by
      calc
        _ = (Cr * (N : ℝ)^η) * (h * R ^ (2*d) * M^(P-2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by positivity)
    refine hweak.trans (mul_le_mul_of_nonneg_left ?_ hk₀)
    rcases hc with h3 | h4
    · change P = 3 at h3
      rw [h3]
      rw [show 3 - 2 = (1 : ℕ) by decide, pow_one]
      change h * R^(2*d) * M ≤ h * R^(2*d) * M + h^2 * R^(2+2*d) * T
      exact le_add_of_nonneg_right (by positivity)
    · change P = 4 at h4
      rw [h4]
      rw [show 4 - 2 = (2 : ℕ) by decide]
      change h * R^(2*d) * M^2 ≤ h^2 * R^(2+2*d) * M + h * R^(2*d) * M^2
      exact le_add_of_nonneg_left (by positivity)
  by_cases h3 : P = 3
  · have hc := ht s hs a b h3 hp β hβ hβb Θ hΘ hΘb
    refine ⟨hc.1,(le_abs_self _).trans (hc.2.trans ?_)⟩
    rw [h3]
    simp only [cut_triple_unit, show ¬ (3 : ℕ) = 6 by decide, show ¬ (3 : ℕ) = 5 by decide,
      show ¬ (3 : ℕ) = 4 by decide, ite_false, mul_one]
    change Ct * (N : ℝ)^η * h^2 * R^(2+2*d) * T ≤
      K * (h * R^(2*d) * M + h^2 * R^(2+2*d) * T)
    calc
      _ = (Ct * (N : ℝ)^η) * (h^2 * R^(2+2*d) * T) := by ring
      _ ≤ K * (h^2 * R^(2+2*d) * T) := mul_le_mul_of_nonneg_right hKt (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hk₀
  have h45 : P = 4 ∨ P = 5 := by omega
  let B := K * R^(2+2*d) * M^(P-3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc := cut_triple_incident_time D n N hN s hs hmh hrep a b β hβ hβb Θ hΘ hΘb hB
    (fun u hu v hv hi => by
      have hf := hf s hs a b hp u hu v hv
      rcases h45 with h4 | h5
      · rcases hf.2 h4 with ha | hb
        · refine (cut_triple_drop_switch D n N hN s a b Θ u v hΘb hi).trans (ha.trans ?_)
          dsimp [B]
          rw [h4]
          simp only [mul_one, Nat.reduceSub, pow_one]
          gcongr
        · have ht := cut_triple_drop_switch D n N hN s b a Θ v u hΘb
            (by simpa only [mul_comm] using hi)
          refine (by simpa only [mul_comm] using ht : _ ≤ _).trans (hb.trans ?_)
          dsimp [B]
          rw [h4]
          simp only [mul_one, Nat.reduceSub, pow_one]
          gcongr
      · refine (cut_triple_keep_switches D n N hN s a b Θ u v hΘb hi).trans ((hf.1 h5).trans ?_)
        dsimp [B]
        rw [h5]
        simp only [mul_one, Nat.reduceSub]
        gcongr)
  refine ⟨hc.1,(le_abs_self _).trans (hc.2.trans ?_)⟩
  change (K * R^(2+2*d) * M^(P-3)) * h^2 ≤ K * cut_triple_unit D.row N P
  rcases h45 with h4 | h5
  · rw [h4]
    simp only [cut_triple_unit, show ¬ (4 : ℕ) = 6 by decide, show ¬ (4 : ℕ) = 5 by decide,
      ite_false, Nat.reduceSub, pow_one]
    change (K * R^(2+2*d) * M) * h^2 ≤ K * (h^2 * R^(2+2*d) * M + h * R^(2*d) * M^2)
    rw [show (K * R^(2+2*d) * M) * h^2 = K * (h^2 * R^(2+2*d) * M) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hk₀
  · rw [h5]
    simp only [cut_triple_unit, show ¬ (5 : ℕ) = 6 by decide, ite_false, Nat.reduceSub]
    change (K * R^(2+2*d) * M^2) * h^2 ≤ K * (h^2 * R^(2+2*d) * M^2)
    exact le_of_eq (by ring)

end RieszChaos.ProofsB
