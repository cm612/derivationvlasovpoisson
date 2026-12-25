module

public import ChaosF.Final.Proofs.ExaLadder
public import RepulsiveChaos.Final.Example.JointStage
public import RepulsiveChaos.Final.Example.ZReg

/-! # Joint regularity and smoothness of the example, every order (copy of Part D's `ZReg.lean`
and `JointStage.lean` with the restriction `k ≤ 3` and `m ≤ 4` removed). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- z-regularity of every order: `LS f φ m` (from `exa_ladder`) gives `ZReg m c f` for some `c > 0`. -/
theorem exa_zreg {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ZReg m c f := by
  obtain ⟨hM, hE⟩ := exa_ladder hS m hm
  have hE0 : JetH unitW (0 : ℝ) m Pos (fun t : TI => E f t) :=
    jet_mono_exponent (le_refl 0) (by norm_num) m hE
  have hφ0 : JetH unitW (0 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by omega) hE0
  obtain ⟨c, hc, hJ, K, hK⟩ := exa_density_jet hS (ms_le (show (1 : ℕ) ≤ m by omega) hM) (m := m)
    (by omega) (β := 0) (le_refl 0) (by norm_num) hφ0
  obtain ⟨hcd, ⟨K1, hK1⟩, hcont, -⟩ := jet_to_contDiff m hJ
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

/-- One joint stage for every order: `JointW c k f` and `ZReg (k+1) c f` give `JointW c' (k+1) f`
(`ex_joint_stage` of `JointStage.lean` without the restriction `k ≤ 3`). -/
theorem exa_joint_stage {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f) {c : ℝ}
    (hc : 0 < c) {k : ℕ} (hk1 : 1 ≤ k) (hz : ZReg (k + 1) c f) (hk : JointW c k f) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ JointW c' (k + 1) f := by
  have hE : JointB k (fun t x => E f t x) := ex_joint_field hc hk
  have ha : JointP k (fun t z => (z.2, E f t z.1)) := ex_jointP_vlasov hE
  have hu' : JointW c (k + 1 - 1) f := by simpa using hk
  have hb' : JointW c (k + 1 - 1) (fun (_ : ℝ) (_ : Phase) => (0 : ℝ)) := by
    simpa using (ex_joint_zero_fun (c := c) (k := k))
  have ha' : JointP (k + 1 - 1) (fun t z => (z.2, E f t z.1)) := by simpa using ha
  have heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      HasDerivAt (fun s => f s z)
        ((0 : ℝ) - fderiv ℝ (f t) z ((fun t z => (z.2, E f t z.1)) t z)) t := by
    intro t _ z
    rw [zero_sub]
    exact ex_hasDerivAt_time hf t z
  exact ex_transport_gain (k := k + 1) (by omega) hc hu' hb' ha' hz heq

/-- Joint regularity of every order `k ≥ 1`, for the example (induction on `k`; the constant shrinks by a minimum). -/
theorem exa_joint {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ∀ k, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ JointW c k f := by
  have hM1 : MS f φ 1 := ms_le (show (1 : ℕ) ≤ 2 by norm_num) (exa_ladder hS 2 le_rfl).1
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨c, hc, hJ⟩ := ex_joint_one hS hM1
    exact ⟨c, hc, hJ⟩
  | succ k hk ih =>
    obtain ⟨c, hc, hJ⟩ := ih
    obtain ⟨cz, hcz, hz⟩ := exa_zreg hS (show 2 ≤ k + 1 by omega)
    have hcpos : 0 < min cz c := lt_min hcz hc
    have hz' : ZReg (k + 1) (min cz c) f := zreg_mono (min_le_left _ _) le_rfl hz
    have hJ' : JointW (min cz c) k f := jointW_mono (min_le_right _ _) hJ
    obtain ⟨c2, hc2, -, hJ2⟩ := exa_joint_stage hS.sol hcpos hk hz' hJ'
    exact ⟨c2, hc2, hJ2⟩

/-- Smoothness of the example in the time window `(-1, 2)`: `C^∞` jointly in `(t, z)`. -/
theorem exa_smooth {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  obtain ⟨c, -, hJ⟩ := exa_joint hS (n + 1) (by omega)
  exact hJ.1.of_le (by exact_mod_cast Nat.le_succ n)

end ChaosF.Proofs
