module

public import CoulombCutoff.Long.S4Pair.ShortAverageShell
public import CoulombCutoff.Long.S4Pair.ShortAverageWindowEnvelope

/-! Use a single representative speed in the medium-shell envelope. -/

@[expose] public section

namespace CoulombCutoff

/-- The two differentiated shell terms carry different velocity weights.
After using these weights, both give the representative-speed kernel
used by `shortAvg_medium_pair_envelope`. -/
theorem shortAvg_medium_weighted_cap {N m r M Λ v U V B X Y b e : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hV : 0 ≤ V) (hv : 0 ≤ v) (hU : v ≤ 2*U)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : b ≤ m*M) (he : e ≤ M)
    (hB : B ≤ Λ * (v/(N*m*r^2)) * V)
    (hBx : X ≤ Λ * ((1/r^2+v/r^3)/N) * V)
    (hBy : Y ≤ Λ * ((1/r^2+m*v/r^3)/N) * V) :
    B+X*b+Y*e ≤ (4*Λ) *
      (U/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2+U/r^3)) * V := by
  have hU0 : 0 ≤ U := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb hX
  have h2 := mul_le_mul_of_nonneg_left he hY
  have h3 := mul_le_mul_of_nonneg_right hBx (mul_nonneg hm.le hM)
  have h4 := mul_le_mul_of_nonneg_right hBy hM
  calc
    _ ≤ Λ * (v/(N*m*r^2)) * V +
          (Λ * ((1/r^2+v/r^3)/N) * V)*(m*M) +
          (Λ * ((1/r^2+m*v/r^3)/N) * V)*M :=
      add_le_add (add_le_add hB (h1.trans h3)) (h2.trans h4)
    _ ≤ Λ * ((2*U)/(N*m*r^2)) * V +
          (Λ * ((1/r^2+(2*U)/r^3)/N) * V)*(m*M) +
          (Λ * ((1/r^2+m*(2*U)/r^3)/N) * V)*M := by gcongr
    _ = Λ * (2*(U/(N*m*r^2)) + M/(N*r^2) +
          m*M/N*(1/r^2+4*(U/r^3))) * V := by ring
    _ ≤ _ := by
      rw [show (4*Λ)*(U/(N*m*r^2)+M/(N*r^2)+m*M/N*(1/r^2+U/r^3))*V =
        Λ*(4*(U/(N*m*r^2))+4*(M/(N*r^2))+m*M/N*(4*(1/r^2)+4*(U/r^3)))*V by ring]
      gcongr <;> linarith [show 0 ≤ U/(N*m*r^2) by positivity,
        show 0 ≤ M/(N*r^2) by positivity, show 0 ≤ 1/r^2 by positivity]

end CoulombCutoff
