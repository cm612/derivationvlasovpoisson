module
public import RieszChaos.ProofsB.Mid.MidQuadLaw
@[expose] public section
namespace RieszChaos.ProofsB
open Finset
set_option backward.isDefEq.respectTransparency false
/-- Four-mark tuple using complementary fourth label. -/
theorem mid_quad_injective {N : ℕ} (i j m k : Fin N)
    (hij : i≠j) (him : i≠m) (hjm : j≠m) (hk : k∉({i,j,m}:Finset (Fin N))) :
    Function.Injective (![i,k,j,m] : Fin 4→Fin N) := by
  have hki : k≠i := fun h=>hk (by simp [h])
  have hkj : k≠j := fun h=>hk (by simp [h])
  have hkm : k≠m := fun h=>hk (by simp [h])
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at *
  all_goals first | exact (hij hab).elim | exact (hij hab.symm).elim | exact (him hab).elim | exact (him hab.symm).elim | exact (hjm hab).elim | exact (hjm hab.symm).elim | exact (hki hab).elim | exact (hki hab.symm).elim | exact (hkj hab).elim | exact (hkj hab.symm).elim | exact (hkm hab).elim | exact (hkm hab.symm).elim
end RieszChaos.ProofsB
