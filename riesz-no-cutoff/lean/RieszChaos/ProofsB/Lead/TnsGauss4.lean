module

public import RieszChaos.ProofsB.Lead.TnsGauss3

@[expose] public section
open MeasureTheory Set Real
namespace RieszChaos.ProofsB

lemma tns_int_transfer (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Integrable g ↔ Integrable (fun x : Fin 3 → ℝ => g (WithLp.toLp 2 x)) :=
  ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).symm

lemma tns_M00 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 0 * x 0 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 0 * x 0 * tns_E3 b x
      = (√(π / b) / (2 * b)) * √(π / b) * √(π / b) := by
  have e : (fun x : Fin 3 → ℝ => x 0 * x 0 * tns_E3 b x)
      = fun x => tns_e2 b (x 0) * tns_e0 b (x 1) * tns_e0 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e2]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e2_int hb) (tns_e0_int hb) (tns_e0_int hb), ?_⟩
  rw [tns_t4, tns_e2_val hb, tns_e0_val hb]

lemma tns_M11 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 1 * x 1 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 1 * x 1 * tns_E3 b x
      = (√(π / b) / (2 * b)) * √(π / b) * √(π / b) := by
  have e : (fun x : Fin 3 → ℝ => x 1 * x 1 * tns_E3 b x)
      = fun x => tns_e0 b (x 0) * tns_e2 b (x 1) * tns_e0 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e2]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e0_int hb) (tns_e2_int hb) (tns_e0_int hb), ?_⟩
  rw [tns_t4, tns_e2_val hb, tns_e0_val hb]; ring

lemma tns_M22 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 2 * x 2 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 2 * x 2 * tns_E3 b x
      = (√(π / b) / (2 * b)) * √(π / b) * √(π / b) := by
  have e : (fun x : Fin 3 → ℝ => x 2 * x 2 * tns_E3 b x)
      = fun x => tns_e0 b (x 0) * tns_e0 b (x 1) * tns_e2 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e2]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e0_int hb) (tns_e0_int hb) (tns_e2_int hb), ?_⟩
  rw [tns_t4, tns_e2_val hb, tns_e0_val hb]; ring

lemma tns_M01 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 0 * x 1 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 0 * x 1 * tns_E3 b x = 0 := by
  have e : (fun x : Fin 3 → ℝ => x 0 * x 1 * tns_E3 b x)
      = fun x => tns_e1 b (x 0) * tns_e1 b (x 1) * tns_e0 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e1_int hb) (tns_e1_int hb) (tns_e0_int hb), ?_⟩
  rw [tns_t4, tns_e1_val]; ring

lemma tns_M02 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 0 * x 2 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 0 * x 2 * tns_E3 b x = 0 := by
  have e : (fun x : Fin 3 → ℝ => x 0 * x 2 * tns_E3 b x)
      = fun x => tns_e1 b (x 0) * tns_e0 b (x 1) * tns_e1 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e1_int hb) (tns_e0_int hb) (tns_e1_int hb), ?_⟩
  rw [tns_t4, tns_e1_val]; ring

lemma tns_M12 {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin 3 → ℝ => x 1 * x 2 * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x 1 * x 2 * tns_E3 b x = 0 := by
  have e : (fun x : Fin 3 → ℝ => x 1 * x 2 * tns_E3 b x)
      = fun x => tns_e0 b (x 0) * tns_e1 b (x 1) * tns_e1 b (x 2) := by
    funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
  rw [e]
  refine ⟨tns_P_int _ _ _ (tns_e0_int hb) (tns_e1_int hb) (tns_e1_int hb), ?_⟩
  rw [tns_t4, tns_e1_val]; ring

/-- All nine monomial moments `∫ x_i x_j E` on `Fin 3 → ℝ`. -/
lemma tns_M_all {b : ℝ} (hb : 0 < b) (i j : Fin 3) :
    Integrable (fun x : Fin 3 → ℝ => x i * x j * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x i * x j * tns_E3 b x
      = if i = j then (√(π / b) / (2 * b)) * √(π / b) * √(π / b) else 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · simpa using tns_M00 hb
  · simpa using tns_M01 hb
  · simpa using tns_M02 hb
  · have e : (fun x : Fin 3 → ℝ => x 1 * x 0 * tns_E3 b x)
        = fun x => x 0 * x 1 * tns_E3 b x := by funext x; ring
    rw [e]; simpa using tns_M01 hb
  · simpa using tns_M11 hb
  · simpa using tns_M12 hb
  · have e : (fun x : Fin 3 → ℝ => x 2 * x 0 * tns_E3 b x)
        = fun x => x 0 * x 2 * tns_E3 b x := by funext x; ring
    rw [e]; simpa using tns_M02 hb
  · have e : (fun x : Fin 3 → ℝ => x 2 * x 1 * tns_E3 b x)
        = fun x => x 1 * x 2 * tns_E3 b x := by funext x; ring
    rw [e]; simpa using tns_M12 hb
  · simpa using tns_M22 hb

end RieszChaos.ProofsB
