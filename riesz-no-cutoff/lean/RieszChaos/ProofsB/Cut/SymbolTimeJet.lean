module

public import RieszChaos.ProofsB.Cut.SymbolPositionJet
public import RieszChaos.ProofsB.M3.IntegralPrimitive
public import RieszChaos.ProofsB.M3.IntegralMeasurable

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Time integration of the one-mark correction. The position estimates are
needed only up to the window length. This also covers the initial time. -/
theorem cut_symbol_time_jet {n : ℕ} {h C B : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : 0 ≤ B) {X : ℝ → Pos → Pos} {G : ℝ → Pos → ℝ}
    (hX : ∀ u ∈ Icc 0 h, ContDiff ℝ n (X u))
    (hG : ∀ u ∈ Icc 0 h, ContDiff ℝ n (G u))
    (hx : ∀ u ∈ Icc 0 h, ∀ v, ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (X u) v‖ ≤ C*h)
    (hg : ∀ u ∈ Icc 0 h, ∀ v, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (G u) v‖ ≤ B)
    (hm : Measurable (fun p : ℝ × Pos => G p.1 (X p.1 p.2))) :
    let F := fun u => G u ∘ X u
    let e := fun v => ∫ u in (0:ℝ)..h, (1-u/h) • F u v
    let d := fun v => h⁻¹ • (∫ u in (0:ℝ)..h, F u v) - F 0 v
    let L := (n.factorial : ℝ) * (max 1 C)^n * B
    ContDiff ℝ n e ∧ ContDiff ℝ n d ∧
    ∀ v, ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k e v‖ ≤ L*h^2 ∧ ‖iteratedFDeriv ℝ k d v‖ ≤ 2*L*h := by
  intro F e d L
  let A : ℕ → ℝ := fun k => if k = 0 then B else L*h
  have hc (u : ℝ) (hu : u ∈ Icc 0 h) : ContDiff ℝ n (F u) := (hG u hu).comp (hX u hu)
  have he (u : ℝ) (hu : u ∈ Icc 0 h) (v : Pos) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (F u) v‖ ≤ A k := by
    by_cases hk0 : k = 0
    · subst k
      simpa only [A, if_true, norm_iteratedFDeriv_zero, F, Function.comp_apply]
        using hg u hu (X u v) 0 hk
    simp only [A, if_neg hk0, L, mul_assoc]
    have ht := cut_symbol_position_jet (hX u hu) (hG u hu) v hh hh1 hB
      (hx u hu v) (hg u hu (X u v)) k (by omega) hk
    simpa only [mul_assoc] using ht
  have hi (v : Pos) (k : ℕ) (_ : k ≤ n) :
      IntervalIntegrable (fun _ => A k) volume (0:ℝ) h := intervalIntegrable_const
  have hme := mthree_interval_integral_measurable_jets (F := F) hh.le hm hc
  obtain ⟨hec,hep⟩ := mthree_triangular_integral_jets (B := fun k _ _ => A k)
    (A := A) hc hme he (fun _ _ _ _ _ => le_rfl) hi hh
  obtain ⟨hdc,hdp⟩ := mthree_drift_integral_jets (B := fun k _ _ => A k)
    (A := A) hc hme he (fun _ _ _ _ _ => le_rfl) hi hh.le
  refine ⟨hec,hdc,?_⟩
  intro v k hk hkn
  have ha : A k = L*h := if_neg (by omega)
  constructor
  · refine (hep v k hkn).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ha]
    ring
  · refine (hdp v k hkn).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ha]
    field_simp
    <;> ring

end RieszChaos.ProofsB
