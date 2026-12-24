module
public import ChaosF.Section5.Proofs.FutureMatrixEnergy

@[expose] public section
namespace ChaosF.Proofs

/-- Algebra of the smaller/larger balls in the joint past/future test.
It is valid on either side of the relative shell scales. -/
theorem future_joint_radius_arithmetic (y r : ℝ) (hy : 0<y) (hr : 0<r) :
    (min y r)^2*max y r/y^2≤r ∧ (min y r)^2*max y r/y≤r^2 := by
  by_cases h : y≤r
  · rw [min_eq_left h,max_eq_right h]
    constructor
    · apply (div_le_iff₀ (by positivity : 0<y^2)).mpr
      ring_nf; rfl
    · apply (div_le_iff₀ hy).mpr
      have hh := mul_le_mul_of_nonneg_right h (show 0≤y*r by positivity)
      nlinarith only [hh]
  · have h' : r≤y := le_of_not_ge h
    rw [min_eq_right h',max_eq_left h']
    constructor
    · apply (div_le_iff₀ (by positivity : 0<y^2)).mpr
      have hh := mul_le_mul_of_nonneg_right h' (show 0≤r*y by positivity)
      nlinarith only [hh]
    · exact (div_le_iff₀ hy).mpr (by ring_nf; rfl)

/-- Repeated visit/internal edge: the y and u powers cancel, leaving A*r. -/
theorem future_internal_repeat (N : ℕ) (hN : 1≤N) (A y r u : ℝ)
    (hA : 0≤A) (hy : 0<y) (hr : 0<r) (hu : 0<u) :
    (N:ℝ)^2*(A*(charge N)^2/(y^2*u^3))*
      ((min y r)^2*max y r*u^3)≤A*r := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : (N:ℝ)^2*charge N^2=1 := by unfold charge; field_simp
  calc
    _ = ((N:ℝ)^2*charge N^2)*A*((min y r)^2*max y r/y^2) := by field_simp
    _ ≤ _ := by rw [he,one_mul]; exact mul_le_mul_of_nonneg_left (future_joint_radius_arithmetic y r hy hr).1 hA

/-- Repeated encounter with a second adjacent internal edge: after
the extra leaf is integrated the total still fits A*r up to the
relative velocity caps. -/
theorem future_internal_repeat_wedge (N : ℕ) (hN : 1≤N) (h A y' r u v : ℝ)
    (hh : 0≤h) (hA : 0≤A) (hy' : 0≤y') (hr : 0≤r) (hu : 0≤u) (hv : 0≤v)
    (hyh : y'≤h) (hAh : (N:ℝ)*h^3≤A) :
    (N:ℝ)^3*h^2*charge N^2*r*y'*u^2*v^3≤A*r*u^2*v^3 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : (N:ℝ)^3*charge N^2=N := by unfold charge; field_simp
  calc
    _ = ((N:ℝ)^3*charge N^2)*h^2*y'*r*u^2*v^3 := by ring
    _ ≤ _ := by
      rw [he]
      have h' : (N:ℝ)*h^2*y'≤A := by
        calc
          _ ≤ (N:ℝ)*h^2*h := mul_le_mul_of_nonneg_left hyh (by positivity)
          _ = (N:ℝ)*h^3 := by ring
          _ ≤ _ := hAh
      gcongr

/-- Visit label on the other internal edge. The joint-ball estimate
reduces the scale to r², then r≤h and A≥Nh³ finish the bound. -/
theorem future_internal_other_wedge (N : ℕ) (hN : 1≤N) (h A y r u v : ℝ)
    (hh : 0≤h) (hA : 0≤A) (hy : 0<y) (hr : 0<r) (hu : 0≤u) (hv : 0≤v)
    (hrh : r≤h) (hAh : (N:ℝ)*h^3≤A) :
    (N:ℝ)^3*h^2*charge N^2*u^3*v*((min y r)^2*max y r/y)≤A*r*u^3*v := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have he : (N:ℝ)^3*charge N^2=N := by unfold charge; field_simp
  calc
    _ = ((N:ℝ)^3*charge N^2)*h^2*((min y r)^2*max y r/y)*u^3*v := by ring
    _ ≤ (N:ℝ)*h^2*r^2*u^3*v := by rw [he]; gcongr; exact (future_joint_radius_arithmetic y r hy hr).2
    _ ≤ _ := by
      have hh' : (N:ℝ)*h^2*r^2≤A*r := by
        calc
          _ = ((N:ℝ)*h^2*r)*r := by ring
          _ ≤ ((N:ℝ)*h^3)*r := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hrh (show 0≤(N:ℝ)*h^2 by positivity)).trans_eq (by ring)) hr.le
          _ ≤ _ := mul_le_mul_of_nonneg_right hAh hr.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' (pow_nonneg hu _)) hv

end ChaosF.Proofs
