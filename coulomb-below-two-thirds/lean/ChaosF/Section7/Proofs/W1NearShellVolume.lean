module
public import ChaosF.Section7.Proofs.ArrTubeCover
public import ChaosF.Section7.Proofs.W1NearPrices

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S6 ChaosF.S7

/-- A path-window population and an unrestricted time-visit population
differ only by the permitted upper speed factor. The sharp price is
always the minimum of the speed and spatial derivative caps. -/
theorem w1_near_shell_volume (N τ y u B : ℝ)
    (hN : 0<N) (hτ : 0<τ) (hy : 0<y) (hu : 0<u) (hB : 1≤B)
    (hcap : u≤max (4*y/τ) B) :
    let V := if y≤τ then τ*y^2*min 1 (u^4) else y^3
    let θ := min (N⁻¹*τ/(y^2*u)) (N⁻¹*τ^2/y^3)
    0≤θ ∧ θ*(N*V)≤τ^2 ∧ τ*y^2*(u*min 1 (u^3))≤(4+B)*V := by
  intro V θ
  have hθ : 0≤θ := by unfold θ; positivity
  have hm (k : ℕ) : 0≤min (1:ℝ) (u^k) := le_min zero_le_one (pow_nonneg hu.le _)
  have hmin : min (1:ℝ) (u^4)≤u := by
    by_cases h : u≤1
    · have h3 : u^3≤1 := by simpa using pow_le_pow_left₀ hu.le h 3
      have h4 := mul_le_mul_of_nonneg_left h3 hu.le
      exact (min_le_right _ _).trans (by nlinarith only [h4])
    · exact (min_le_left _ _).trans (le_of_not_ge h)
  have hp : u*min (1:ℝ) (u^3)≤max 1 u*min 1 (u^4) := by
    by_cases h : u≤1
    · rw [max_eq_left h,min_eq_right (by simpa using pow_le_pow_left₀ hu.le h 3),
        min_eq_right (by simpa using pow_le_pow_left₀ hu.le h 4)]
      nlinarith only []
    · have h' : 1≤u := le_of_not_ge h
      rw [max_eq_right h',min_eq_left (one_le_pow₀ h'),min_eq_left (one_le_pow₀ h')]
  refine ⟨hθ,?_ ,?_⟩
  · by_cases h : y≤τ
    · simp only [V,if_pos h]
      calc
        _ ≤ (N⁻¹*τ/(y^2*u))*(N*(τ*y^2*min 1 (u^4))) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = τ^2*(min 1 (u^4)/u) := by field_simp <;> ring
        _ ≤ τ^2 := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hu).mpr hmin)
    · simp only [V,if_neg h]
      calc
        _ ≤ (N⁻¹*τ^2/y^3)*(N*y^3) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = τ^2 := by field_simp
  · by_cases h : y≤τ
    · simp only [V,if_pos h]
      have hU : u≤4+B := hcap.trans (max_le (by
        have H := (div_le_iff₀ hτ).mpr (show 4*y≤(4:ℝ)*τ by linarith)
        have hh : 4*y/τ≤4 := H
        linarith) (by linarith))
      have hM : max 1 u≤4+B := max_le (by linarith) hU
      calc
        _ ≤ τ*y^2*(max 1 u*min 1 (u^4)) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ τ*y^2*((4+B)*min 1 (u^4)) := by gcongr
        _ = _ := by ring
    · simp only [V,if_neg h]
      have h' : τ≤y := le_of_not_ge h
      have hU : u≤(4+B)*y/τ := hcap.trans (max_le
        (div_le_div_of_nonneg_right (by nlinarith only [hB,hy]) hτ.le)
        ((le_div_iff₀ hτ).mpr (by nlinarith only [hB,hy,hτ,h',mul_le_mul_of_nonneg_left h' (show 0≤B by linarith)])))
      calc
        _ ≤ τ*y^2*u := by
          calc
            _ ≤ τ*y^2*(u*1) := by gcongr; exact min_le_left _ _
            _ = _ := by ring
        _ ≤ τ*y^2*((4+B)*y/τ) := by gcongr
        _ = _ := by field_simp <;> ring

end ChaosF.Proofs
