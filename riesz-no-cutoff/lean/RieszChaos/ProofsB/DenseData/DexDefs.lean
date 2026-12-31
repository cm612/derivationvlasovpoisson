module

public import RieszChaos.ProofsB.DenseData.DexDatum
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
# Port of `AlphaTwo.TwoDefs` to a general datum and time horizon

`dexI T = [-1, T+1]` is the compact window of Part A's regularity theorem for a
general horizon `T`; `dexMS T f φ m` and `dexLS T f φ m` are the ported `MS`, `LS`
predicates; `dex_ms_two` is the ported `ms_two` for a `DexDatum F`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.ProofsB

open RieszChaos

/-- The compact time window `[-1, T+1]` of Part A's `vp_regularity_chain`. -/
def dexI (T : ℝ) : Set ℝ := Icc (-1) (T + 1)

/-- Time-index type for the compact window. -/
abbrev DexTI (T : ℝ) : Type := ↥(dexI T)

lemma mem_dexI_zero {T : ℝ} (hT : 0 ≤ T) : (0 : ℝ) ∈ dexI T := by
  unfold dexI
  constructor <;> linarith

lemma mem_dexI_of_mem_profileTimeInterval {T t : ℝ}
    (h : t ∈ profileTimeInterval T) : t ∈ dexI T := by
  unfold profileTimeInterval dexI at *
  exact ⟨by linarith [h.1], h.2⟩

/-- The Coulomb self-field `E_t = K_1 * ρ_t = selfField 1 f t`. -/
noncomputable def dexSelfE (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.selfField 1 f t x

/-- `C^m` regularity state on `[-1,T+1]`: uniform bounds for `D^j E_t` (`j ≤ m`)
and for `D^j φ_{s,t}` (`1 ≤ j ≤ m`). -/
def dexMS (T : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ dexI T,
    (ContDiff ℝ m (dexSelfE f t) ∧ ∀ j ≤ m, ∀ x : Pos, ‖iteratedFDeriv ℝ j (dexSelfE f t) x‖ ≤ C) ∧
    ∀ s ∈ dexI T, ContDiff ℝ m (φ s t) ∧
      ∀ j, 1 ≤ j → j ≤ m → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ s t) z‖ ≤ C

/-- The ladder state at level `m`: `dexMS` plus the `1/2`-Hölder jet of the field. -/
def dexLS (T : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (m : ℕ) : Prop :=
  dexMS T f φ m ∧ JetH unitW (1 / 2 : ℝ) m Pos (fun t : DexTI T => dexSelfE f t)

lemma dexMS_le {T : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {k m : ℕ}
    (hk : k ≤ m) (hM : dexMS T f φ m) : dexMS T f φ k := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by exact_mod_cast hk), fun j hj x =>
    (hC t ht).1.2 j (hj.trans hk) x⟩, fun s hs => ⟨(((hC t ht).2 s hs).1).of_le
    (by exact_mod_cast hk), fun j hj1 hj2 z => ((hC t ht).2 s hs).2 j hj1 (hj2.trans hk) z⟩⟩⟩

/-- Part A `vp_regularity_chain` gives `dexMS T f φ 2` for a classical Coulomb solution
with a `DexDatum` initial value. -/
theorem dex_ms_two {T : ℝ} (hT : 0 ≤ T) {F : Phase → ℝ} (hF : DexDatum F)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (hf0 : f 0 = F)
    (hφ : CoulombCutoff.IsVlasovCharacteristic 1 f φ) :
    dexMS T f φ 2 := by
  obtain ⟨M, B, hMB⟩ := hF.short
  obtain ⟨α, C, -, -, -, hreg⟩ :=
    CoulombCutoff.vp_regularity_chain (Or.inl rfl) hT (1 / 2) M B
  have hr := hreg F f φ hMB hf hf0 hφ
  have hI : ∀ x ∈ dexI T, x ∈ Icc (-1 : ℝ) (T + 1) := fun x hx => hx
  refine ⟨C, fun t ht => ⟨?_, fun s hs => ?_⟩⟩
  · obtain ⟨-, -, -, hEc, hEb⟩ := hr 0 (hI 0 (mem_dexI_zero hT)) t (hI t ht)
    exact ⟨hEc, hEb⟩
  · obtain ⟨-, hφc, hφb, -, -⟩ := hr s (hI s hs) t (hI t ht)
    refine ⟨hφc, fun j hj1 hj2 z => ?_⟩
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (hφb z).1
    · exact (hφb z).2

end RieszChaos.ProofsB
