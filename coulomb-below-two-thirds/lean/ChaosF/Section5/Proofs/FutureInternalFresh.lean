module
public import ChaosF.Section5.Proofs.FutureInternalScales

@[expose] public section
namespace ChaosF.Proofs

/-- Fresh visit mark attached to a past internal edge. After
conditional integration the total is A h m, times velocity factors. -/
theorem future_internal_fresh (N : ℕ) (hN : 1≤N) (A h m y u : ℝ)
    (hy : 0<y) (hu : 0<u) :
    (N:ℝ)^3*(A*charge N^2/(y^2*u^3))*(h*y^2*u^4)*(m/N)=A*h*m*u := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold charge
  field_simp

/-- Fresh visit mark attached to two past internal edges. The
other edge radius is at most a logarithmic velocity times h. -/
theorem future_internal_fresh_wedge (N : ℕ) (hN : 1≤N) (A h m y y' u u' V : ℝ)
    (hA : 0≤A) (hh : 0≤h) (hm : 0≤m) (hy : 0<y) (hy' : 0<y')
    (hu : 0<u) (hu' : 0<u') (hV : 0≤V) (hyh : y'≤h*V) (hAh : (N:ℝ)*h^3≤A) :
    (N:ℝ)^4*(h*charge N^2/(y^2*y'*u*u'))*(h*y^2*u^4)*(h*y'^2*u'^4)*(m/N)≤
      A*h*m*V*u^3*u'^3 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  calc
    _ = ((N:ℝ)*h^3)*y'*m*u^3*u'^3 := by unfold charge; field_simp
    _ ≤ A*(h*V)*m*u^3*u'^3 := by gcongr
    _ = _ := by ring
end ChaosF.Proofs
