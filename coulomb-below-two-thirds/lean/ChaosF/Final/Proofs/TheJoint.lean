module

public import ChaosF.Final.Proofs.TheLadder
public import ChaosF.Final.Proofs.ExaJoint
public import RepulsiveChaos.Final.Example.Joint

/-! # Joint regularity and smoothness for a general datum `g` (copy of `ExaJoint.lean`, `exa_zreg`, `exa_joint`, `exa_smooth`
with `ExSetup` → `TheSetup g`).  `exa_joint_stage` of `ExaJoint.lean` does not mention the datum and is imported. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- z-regularity of every order `m ≥ 2` (copy of `exa_zreg`). -/
theorem the_zreg {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {m : ℕ} (hm : 2 ≤ m) : ∃ c : ℝ, 0 < c ∧ ZReg m c f := by
  obtain ⟨hM, hE⟩ := the_ladder hS m hm
  have hE0 : JetH unitW (0 : ℝ) m Pos (fun t : TI => E f t) :=
    jet_mono_exponent (le_refl 0) (by norm_num) m hE
  have hφ0 : JetH unitW (0 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2) :=
    the_vlasov_flow_jet hS (β := 0) (le_refl 0) (by norm_num) (by omega) hE0
  obtain ⟨c, hc, hJ, K, hK⟩ := the_density_jet hS (ms_le (show (1 : ℕ) ≤ m by omega) hM) (m := m)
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

/-- The first joint bound (copy of `ex_joint_one`, with `ex_density_decay` replaced by `the_density_decay`). -/
theorem the_joint_one {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (hM : MS f φ 1) : ∃ c : ℝ, 0 < c ∧ JointW c 1 f := by
  obtain ⟨C, c, hc, hdec⟩ := the_density_decay hS (le_refl 1) hM
  obtain ⟨Ce, hCe⟩ := hM
  have hE : ∃ C : ℝ, ∀ t ∈ I2, ∀ x : Pos, ‖E f t x‖ ≤ C := by
    refine ⟨Ce, fun t ht x => ?_⟩
    have h := (hCe t ht).1.2 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at h
  exact ex_joint_one_of hS.sol hE ⟨C, c, hc, fun t ht => (hdec t ht).2⟩

/-- Joint regularity of every order `k ≥ 1` (copy of `exa_joint`). -/
theorem the_joint {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∀ k, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ JointW c k f := by
  have hM1 : MS f φ 1 := ms_le (show (1 : ℕ) ≤ 2 by norm_num) (the_ladder hS 2 le_rfl).1
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨c, hc, hJ⟩ := the_joint_one hS hM1
    exact ⟨c, hc, hJ⟩
  | succ k hk ih =>
    obtain ⟨c, hc, hJ⟩ := ih
    obtain ⟨cz, hcz, hz⟩ := the_zreg hS (show 2 ≤ k + 1 by omega)
    have hcpos : 0 < min cz c := lt_min hcz hc
    have hz' : ZReg (k + 1) (min cz c) f := zreg_mono (min_le_left _ _) le_rfl hz
    have hJ' : JointW (min cz c) k f := jointW_mono (min_le_right _ _) hJ
    obtain ⟨c2, hc2, -, hJ2⟩ := exa_joint_stage hS.sol hcpos hk hz' hJ'
    exact ⟨c2, hc2, hJ2⟩

/-- Smoothness of the solution in `(-1, 2) × Phase` (copy of `exa_smooth`). -/
theorem the_smooth {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  obtain ⟨c, -, hJ⟩ := the_joint hS (n + 1) (by omega)
  exact hJ.1.of_le (by exact_mod_cast Nat.le_succ n)

end ChaosF.Proofs
