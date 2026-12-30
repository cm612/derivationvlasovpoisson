module

public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.M3.MajorTime
public import RieszChaos.ProofsB.M3.IntegralPrimitive
public import RieszChaos.ProofsB.M3.IntegralMeasurable

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option maxHeartbeats 250000 in
/-- Conditional on the transported shell jet estimate, take all three derivatives
of the triangular primitive and of the drift average in the pair of velocities. -/
theorem mthree_velocity_integrals {α T C r h s : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hΦ : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hC : 0 ≤ C) (hvel : mthree_velocity_bound α T f Φ χ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 T) (x y : Pos) :
    let p := fun q : Pos × Pos => shlP T h α χ r f Φ s (x,q.1) (y,q.2)
    let d := fun q : Pos × Pos =>
      micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s (x,q.1) (y,q.2)
    let B := fun k u (q : Pos × Pos) => mthree_major α C r Φ s (x,q.1) (y,q.2) k u
    (ContDiff ℝ 3 p ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k p q‖ ≤ ∫ u in 0..h, B k u q) ∧
    (ContDiff ℝ 3 d ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k d q‖ ≤
      h⁻¹ * (∫ u in 0..h, B k u q) + B k 0 q) := by
  intro p d B
  let F := fun u (q : Pos × Pos) => mthree_advected T α χ r f Φ s u (x,q.1) (y,q.2)
  have hh := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hm0 :=
    (mthree_advected_continuous hf hα hΦ hχ hr hs').measurable.comp
      (show Measurable (fun q : ℝ × Pos × Pos => (q.1,(x,q.2.1),(y,q.2.2))) by fun_prop)
  have hm : Measurable (Function.uncurry F) := hm0
  have hF : ∀ u ∈ Icc 0 h, ContDiff ℝ (3 : ℕ) (F u) := fun u hu =>
    (hvel r hr s hs u ⟨hu.1, hu.2.trans hh1⟩ x y).1
  have hFm := mthree_interval_integral_measurable_jets (F := F) (n := 3) hh.le hm hF
  have hB : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ B k u q :=
    fun u hu q k hk => (hvel r hr s hs u ⟨hu.1, hu.2.trans hh1⟩ x y).2 k hk q
  have hBA : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, B k u q ≤ mthree_cap α C r h k :=
    fun u hu q k _ => mthree_major_le hC hr hu α Φ s (x,q.1) (y,q.2) k
  have hBi : ∀ q, ∀ k ≤ 3, IntervalIntegrable (fun u => B k u q) volume 0 h :=
    fun q k _ => mthree_major_integrable hf hΦ hC hr hh.le hh1 hs (x,q.1) (y,q.2) k
  have hzero (q : Pos × Pos) :
      F 0 q = shellSymmetrisedKernel α χ r f s (x,q.1) (y,q.2) := by
    unfold F mthree_advected
    rw [add_zero, micClamp_of_mem hs', hΦ.characteristics.identity s hs',
      hΦ.characteristics.identity s hs']
  have hp := mthree_triangular_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap α C r h) hF hFm hB hBA hBi hh
  have hd := mthree_drift_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap α C r h) hF hFm hB hBA hBi hh.le
  have heqp : p = fun q => ∫ u in (0:ℝ)..h, (1 - u / h) • F u q := by
    funext q
    simp only [p, shlP, micTriKernel, F, mthree_advected, smul_eq_mul]
  have heqd : d = fun q => h⁻¹ • (∫ u in (0:ℝ)..h, F u q) - F 0 q := by
    funext q
    rw [hzero]
    rfl
  rw [heqp, heqd]
  exact ⟨hp,hd⟩

end RieszChaos.ProofsB
