module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7

/-- Cover bounded relative speeds by a dyadic catalogue beginning at
the effective speed `r/h`. -/
theorem signed_speed_classes (K : ℕ) (r h v : ℝ) (hr : 0 < r) (hh : 0 < h)
    (hv : v ≤ (2:ℝ)^K*(r/h)) :
    ∃ u ∈ (Finset.range (K+1)).image (fun j => (2:ℝ)^j*(r/h)),
      0 < u ∧ r ≤ h*u ∧ v ≤ u ∧ (u ≤ 2*r/h ∨ u/2 ≤ v) := by
  classical
  let A := fun j : ℕ => v ≤ (2:ℝ)^j*(r/h)
  have hA : ∃ j, A j := ⟨K,hv⟩
  let j := Nat.find hA
  have hj : A j := Nat.find_spec hA
  have hjK : j ≤ K := Nat.find_min' hA hv
  let u := (2:ℝ)^j*(r/h)
  have hu0 : 0 < u := by unfold u; positivity
  have he : h*(r/h)=r := by field_simp
  have hju : r/h ≤ u := by
    unfold u
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨u,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,hu0,?_,hj,?_⟩
  · rw [←he]
    exact mul_le_mul_of_nonneg_left hju hh.le
  · cases hj0 : j with
    | zero =>
      left
      unfold u
      rw [hj0,pow_zero,one_mul]
      exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
    | succ k =>
      right
      have hmin : ¬ A k := Nat.find_min hA (by omega)
      have hk := lt_of_not_ge hmin
      unfold A at hk
      unfold u
      rw [hj0,pow_succ]
      linarith [show (2:ℝ)^k*2*(r/h)/2=(2:ℝ)^k*(r/h) by ring]

end ChaosF.S7
