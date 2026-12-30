module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatumDeriv
public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet
public import RieszChaos.ProofsB.StrongProfile.Jet.Jet
public import RieszChaos.Setting.ProfileDefs
public import CoulombCutoff.Infra.VP.NonVacuity
public import CoulombCutoff.Infra.VP.BoundsParts.Chain
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The α = 2 endpoint: basic definitions

`I2 = [-1,2]`, the compact time window of Part A's regularity theorem,
`MS f φ m` the `C^m` bounds for the Coulomb self-field and the characteristic
flow, and `LS f φ m = MS f φ m ∧ JetH unitW (1/2) m` for the field jet.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1.AlphaTwo

open RieszChaos

/-- The compact time window `[-1, 2]` (Part A `vp_regularity_chain`, `T = 1`). -/
def I2 : Set ℝ := Icc (-1) 2

/-- Time-index type for the compact window. -/
abbrev TI : Type := ↥(I2)

lemma mem_I2_zero : (0 : ℝ) ∈ I2 := by
  unfold I2; norm_num

/-- The Coulomb self-field `E_t = K_1 * ρ_t = selfField 1 f t`. -/
noncomputable def selfE (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.selfField 1 f t x

/-- `C^m` regularity state on `[-1,2]`: uniform bounds for `D^j E_t` (`j ≤ m`)
and for `D^j φ_{s,t}` (`1 ≤ j ≤ m`). -/
def MS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ I2,
    (ContDiff ℝ m (selfE f t) ∧ ∀ j ≤ m, ∀ x : Pos, ‖iteratedFDeriv ℝ j (selfE f t) x‖ ≤ C) ∧
    ∀ s ∈ I2, ContDiff ℝ m (φ s t) ∧
      ∀ j, 1 ≤ j → j ≤ m → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ s t) z‖ ≤ C

/-- The ladder state at level `m`: `MS` plus the `1/2`-Hölder jet of the field. -/
def LS (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  MS f φ m ∧ JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => selfE f t)

lemma ms_le {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {k m : ℕ} (hk : k ≤ m)
    (hM : MS f φ m) : MS f φ k := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by exact_mod_cast hk), fun j hj x =>
    (hC t ht).1.2 j (hj.trans hk) x⟩, fun s hs => ⟨(((hC t ht).2 s hs).1).of_le (by exact_mod_cast hk),
    fun j hj1 hj2 z => ((hC t ht).2 s hs).2 j hj1 (hj2.trans hk) z⟩⟩⟩

/-- Part A `vp_regularity_chain` gives `MS f φ 2`. -/
theorem ms_two {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (hf0 : f 0 = spExpDatum)
    (hφ : CoulombCutoff.IsVlasovCharacteristic 1 f φ)
    (hM : ∃ M B : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M B spExpDatum) :
    MS f φ 2 := by
  obtain ⟨M, B, hMB⟩ := hM
  obtain ⟨α, C, -, -, -, hreg⟩ :=
    CoulombCutoff.vp_regularity_chain (Or.inl rfl) (T := 1) (by norm_num : (0 : ℝ) ≤ 1)
      (1 / 2) M B
  have hr := hreg spExpDatum f φ hMB hf hf0 hφ
  have hI : ∀ x ∈ I2, x ∈ Icc (-1 : ℝ) (1 + 1) := fun x hx => by
    rw [one_add_one_eq_two]; exact hx
  unfold MS
  refine ⟨C, fun t ht => ⟨?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, -, -, hEc, hEb⟩ := hr 0 (hI 0 (by norm_num [I2])) t (hI t ht)
    exact ⟨hEc, hEb⟩
  · obtain ⟨-, hφc, hφb, -, -⟩ := hr s (hI s hs) t (hI t ht)
    refine ⟨hφc, fun j hj1 hj2 z => ?_⟩
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (hφb z).1
    · exact (hφb z).2

lemma mem_I2_of_mem_profileTimeInterval_one {t : ℝ}
    (h : t ∈ profileTimeInterval 1) : t ∈ I2 := by
  unfold profileTimeInterval I2 at *
  exact ⟨by linarith [h.1], by linarith [h.2]⟩


end RieszChaos.I1.AlphaTwo
