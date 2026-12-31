module

public import RieszChaos.ProofsB.DenseData.DexStrong

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Port of `AlphaTwo.TwoStrong` (second half): the strong profile for a general datum

For a `DexDatum F` and a horizon `T > 0`, a Coulomb solution `f` with `f 0 = F` is a
`StrongProfile 2 T f`: uniform Schwartz bounds, bounded Lipschitz field and score,
the classical equation, unit mass, and uniform logarithmic derivative bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.ProofsB

open RieszChaos
open RepulsiveChaos.ExampleSplit

/-- Uniform Schwartz bounds on `[0,T+1]`. -/
theorem dex_uniformSchwartz {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) : UniformSchwartz T f := by
  have hdec_of : ∀ n : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ t ∈ dexI T, ContDiff ℝ (max 2 n) (f t) ∧
        ∀ j ≤ max 2 n, ∀ z : Phase,
          ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
    intro n
    obtain ⟨C, c, hC0, hc, hdec⟩ :=
      density_decay_nonneg hS (m := max 2 n) (by omega)
        (ladder hS (max 2 n) (le_max_left 2 n)).1
    exact ⟨C, c, hC0, hc, hdec⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [contDiff_infty]
    intro n
    obtain ⟨C, c, hC0, hc, hdec⟩ := hdec_of n
    have htI := mem_dexI_of_mem_profileTimeInterval ht
    refine (hdec t htI).1.of_le ?_
    show (n : ℕ∞ω) ≤ ((max 2 n : ℕ) : ℕ∞ω)
    exact_mod_cast (le_max_right 2 n : n ≤ max 2 n)
  · intro n k
    obtain ⟨C, c, hC0, hc, hdec⟩ := hdec_of n
    obtain ⟨Ck, hCk0, hCk⟩ := dex_japaneseBracket_pow_mul_expW_le hc k
    refine ⟨C * Ck, mul_nonneg hC0 hCk0, fun t ht z => ?_⟩
    have htI := mem_dexI_of_mem_profileTimeInterval ht
    have h1 := (hdec t htI).2 n (le_max_right 2 n) z
    have hjb0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg (japaneseBracket_pos z).le k
    calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖
        ≤ japaneseBracket z ^ k * (C * expW c z) := by
          gcongr
      _ = C * (japaneseBracket z ^ k * expW c z) := by ring
      _ ≤ C * Ck := mul_le_mul_of_nonneg_left (hCk z) hC0

/-- Uniform boundedness and Lipschitz continuity of the Coulomb field on `[0,T+1]`. -/
theorem dex_field_boundedLipschitz {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) :
    UniformBoundedLipschitzField 2 T f := by
  obtain ⟨C, hC⟩ := hS.base
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 ∈ dexI T := ⟨0, mem_dexI_zero hS.hT⟩
  obtain ⟨x0, _⟩ : ∃ x0 : Pos, True := ⟨0, trivial⟩
  have hC0 : 0 ≤ C :=
    (norm_nonneg (iteratedFDeriv ℝ 0 (dexSelfE f t0) x0)).trans
      ((hC t0 ht0).1.2 0 (Nat.zero_le _) x0)
  refine ⟨⟨C, hC0, fun t ht z => ?_⟩, ⟨C, hC0, fun t ht z z' => ?_⟩⟩
  · have htI := mem_dexI_of_mem_profileTimeInterval ht
    have h0 := (hC t htI).1.2 0 (Nat.zero_le _) (position z)
    rw [norm_iteratedFDeriv_zero] at h0
    rw [show rieszField 2 f t (position z) = dexSelfE f t (position z) from
      (dex_selfField_eq_rieszField f t (position z)).symm]
    exact h0
  · have htI := mem_dexI_of_mem_profileTimeInterval ht
    have hlip : ∀ x y : Pos, ‖dexSelfE f t x - dexSelfE f t y‖ ≤ C * ‖x - y‖ := by
      intro x y
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := dexSelfE f t)
        (s := Set.univ)
        (fun w _ => ((hC t htI).1.1.differentiable (by norm_num)) w)
        (fun w _ => by
          have h1 := (hC t htI).1.2 1 (by norm_num) w
          rwa [norm_iteratedFDeriv_one] at h1)
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
      simpa [norm_sub_rev] using h
    calc ‖rieszField 2 f t (position z) - rieszField 2 f t (position z')‖
        = ‖dexSelfE f t (position z) - dexSelfE f t (position z')‖ := by
          simp only [dexSelfE]
          rw [dex_selfField_eq_rieszField, dex_selfField_eq_rieszField]
      _ ≤ C * ‖position z - position z'‖ := by
          simpa [norm_sub_rev] using hlip (position z') (position z)
      _ ≤ C * phaseDist z z' := by
          gcongr
          have h := RieszChaos.I1.prod_norm_le_phaseDist z z'
          have h1 : ‖position z - position z'‖ ≤ ‖z - z'‖ := by
            rw [Prod.norm_def]; exact le_max_left _ _
          exact h1.trans h

/-- All positive-order logarithmic derivative bounds on `[0,T+1]`. -/
theorem dex_uniformLogDerivativeBounds {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) :
    UniformLogDerivativeBounds T f := by
  refine ⟨fun n hn => ?_⟩
  obtain ⟨C, hC0, hC⟩ := dex_log_f_deriv_bound hS hn
  exact ⟨C, hC0, fun t ht z => hC t (mem_dexI_of_mem_profileTimeInterval ht) z⟩

/-- A Coulomb solution of a `DexSetup` on `[0,T+1]` is a `StrongProfile 2 T`. -/
theorem dex_strongProfile {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hS : DexSetup T F f φ) (hTpos : 0 < T) :
    StrongProfile 2 T f := by
  refine ⟨?_, dex_uniformLogDerivativeBounds hS⟩
  refine ⟨hTpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht z
    exact dex_positive hS t z
  · exact dex_classical hS
  · exact dex_uniformSchwartz hS
  · exact dex_field_boundedLipschitz hS
  · exact dex_score_boundedLipschitz hS
  · rw [hS.datum]
    exact hS.dat.integral_one

/-- Part A supplies a `DexSetup` for every `DexDatum` and every horizon `T ≥ 0`. -/
theorem dex_exists_setup {F : Phase → ℝ} (hF : DexDatum F) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), DexSetup T F f φ := by
  obtain ⟨M, B, hshort⟩ := hF.short
  obtain ⟨f, hf, hf0⟩ :=
    CoulombCutoff.exists_vpSolution_of_isShortDatum (Or.inl rfl) (1 / 2) M B F hshort
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_vlasovCharacteristic (Or.inl rfl) hf
  exact ⟨f, φ, ⟨hT, hF, hf, hf0, hφ, dex_ms_two hT hF hf hf0 hφ⟩⟩

/-- A `DexDatum` is the initial value of a `StrongProfile 2 T` for every `T > 0`. -/
theorem dex_exists_strongProfile {F : Phase → ℝ} (hF : DexDatum F) {T : ℝ} (hT : 0 < T) :
    ∃ f : ℝ → Phase → ℝ, f 0 = F ∧ StrongProfile 2 T f := by
  obtain ⟨f, φ, hS⟩ := dex_exists_setup hF hT.le
  exact ⟨f, hS.datum, dex_strongProfile hS hT⟩

end RieszChaos.ProofsB
