module

public import RepulsiveChaos.Final.Example.Ladder
public import RepulsiveChaos.Final.Example.Velocity
public import RepulsiveChaos.Final.Example.VlasovFlow
public import RepulsiveChaos.Final.Example.Jet
public import RepulsiveChaos.Final.Example.RegDefs

/-!
# z-regularity of the example (plan `ExampleSplit`, J5)

J5 `ex_zreg`: `LS f φ 4` gives `ZReg 4 c f` for some `c > 0`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- (J5) `z`-regularity data of `f` from the ladder: `LS f φ 4` gives `ZReg 4 c f` for some `c > 0`. -/
theorem ex_zreg {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hL : LS f φ 4) :
    ∃ c : ℝ, 0 < c ∧ ZReg 4 c f := by
  obtain ⟨hM, hE⟩ := hL
  have hE0 : JetH unitW (0 : ℝ) 4 Pos (fun t : TI => E f t) :=
    jet_mono_exponent (le_refl 0) (by norm_num) 4 hE
  have hφ0 : JetH unitW (0 : ℝ) 4 Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by norm_num) hE0
  obtain ⟨c, hc, hJ, K, hK⟩ := ex_density_jet hS (ms_le (by norm_num) hM) (m := 4) (by norm_num)
    (by norm_num) (β := 0) (le_refl 0) (by norm_num) (fun h => absurd h (lt_irrefl 0)) hφ0
  obtain ⟨hcd, ⟨K1, hK1⟩, hcont, -⟩ := jet_to_contDiff 4 hJ
  have hcmap : Continuous (fun t : ℝ => (⟨max (-1) (min 2 t),
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : TI)) :=
    Continuous.subtype_mk (by fun_prop) _
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro t ht
    exact hcd ⟨t, Ioo_subset_Icc_self ht⟩
  · intro j hj
    have hcont' := (hcont j hj).comp (hcmap.comp continuous_fst |>.prodMk continuous_snd)
    refine hcont'.continuousOn.congr ?_
    rintro ⟨t, z⟩ ⟨ht, -⟩
    have he : max (-1) (min 2 t) = t := by
      rw [min_eq_right (le_of_lt ht.2), max_eq_right (le_of_lt ht.1)]
    simp only [Function.comp_apply, he]
  · intro a b ha hb
    refine ⟨|K1| + |K|, fun j hj t ht z => ?_⟩
    have hi : t ∈ I2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hw : 0 ≤ Real.exp (-c * ‖z‖) := (Real.exp_pos _).le
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [norm_iteratedFDeriv_zero]
      have h := hK ⟨t, hi⟩ z
      calc ‖f t z‖ ≤ K * Real.exp (-c * ‖z‖) := h
        _ ≤ |K| * Real.exp (-c * ‖z‖) := mul_le_mul_of_nonneg_right (le_abs_self K) hw
        _ ≤ (|K1| + |K|) * Real.exp (-c * ‖z‖) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K1]) hw
    · have h := hK1 ⟨t, hi⟩ z j hj1 hj
      calc ‖iteratedFDeriv ℝ j (f t) z‖ ≤ K1 * Real.exp (-c * ‖z‖) := h
        _ ≤ |K1| * Real.exp (-c * ‖z‖) := mul_le_mul_of_nonneg_right (le_abs_self K1) hw
        _ ≤ (|K1| + |K|) * Real.exp (-c * ‖z‖) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K]) hw

end RepulsiveChaos.ExampleSplit
