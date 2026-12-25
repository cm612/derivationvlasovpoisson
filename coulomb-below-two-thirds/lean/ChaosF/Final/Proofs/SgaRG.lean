module

public import ChaosF.Final.Proofs.SgaRM

/-! # Job A-R: `sga_good_meas`, the good set of `WeakGood` is measurable (prefix `sga_`)

`sga_Fx` is the expression `<nu_s, phi_s> - <nu_0, phi_0> - int_0^s <nu_u, L phi_u>` of `WeakGood` at time `s`.
`WeakGood` fails iff for some `n` and some `t in [0,T]`, `b + 1/(n+1) <= |sga_Fx t|`; each such event is measurable by
`tag_exists_meas` (continuity in the time, `sga_F_cont`) and the complement is a countable union. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The expression of `WeakGood` at time `s` (copy of the body of `WeakGood`). -/
noncomputable def sga_Fx (ζ : ℝ → ℝ) (β : ℝ) (f φ : ℝ → Phase → ℝ) (s : ℝ) {N : ℕ} (Z : Config N) : ℝ :=
  fluctuationPairing f s (φ s) (particleFlow ζ β s Z) - fluctuationPairing f 0 (φ 0) Z -
    ∫ u in (0 : ℝ)..s, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z)

/-- `b + 1/(n+1) - |sga_Fx (win_cl t)|`: negative iff the bound `b` is exceeded by `1/(n+1)` at time `t`. -/
noncomputable def sga_gn (ζ : ℝ → ℝ) (β : ℝ) (T : ℝ) (f φ : ℝ → Phase → ℝ) (b : ℝ) (n : ℕ) (t : ℝ) {N : ℕ}
    (Z : Config N) : ℝ :=
  (b + 1 / ((n : ℝ) + 1)) - |sga_Fx ζ β f φ (win_cl T t) Z|

theorem sga_good_meas_pos (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ Cg K : ℝ)
    (hpad : 0 < pad) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (φ : ℝ → Phase → ℝ)
    (hφ : WeakTest T pad K φ) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet {Z₀ : Config N | WeakGood ζ β T Cg f φ Z₀} := by
  have hT : 0 < T := hf.T_pos
  set b : ℝ := Cg * likelihoodScale N / N with hb
  have hcl : ∀ t ∈ Icc (0 : ℝ) T, win_cl T t = t := fun t ht => win_cl_eq ht
  have hmeas : ∀ n : ℕ, MeasurableSet {Z : Config N | ∃ t ∈ Icc (0 : ℝ) T, sga_gn ζ β T f φ b n t Z ≤ 0} := by
    intro n
    refine ChaosF.Proofs.tag_exists_meas hT.le (fun t Z => sga_gn ζ β T f φ b n t Z) (fun t => ?_) (fun Z => ?_)
    · have hF := sga_F_meas hζ β hf hφ hT hpad hN (win_cl_mem hT t)
      exact measurable_const.sub (continuous_abs.measurable.comp hF)
    · have hc := (sga_F_cont ζ β hf hφ hT hpad Z).comp_continuous (win_cl_cont T) (fun t => win_cl_mem hT t)
      exact (continuous_const.sub (continuous_abs.comp hc)).continuousOn
  have hset : {Z₀ : Config N | WeakGood ζ β T Cg f φ Z₀}ᶜ =
      ⋃ n : ℕ, {Z : Config N | ∃ t ∈ Icc (0 : ℝ) T, sga_gn ζ β T f φ b n t Z ≤ 0} := by
    ext Z
    simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion]
    constructor
    · intro hW
      obtain ⟨t, ht, hlt⟩ : ∃ t ∈ Icc (0 : ℝ) T, b < |sga_Fx ζ β f φ t Z| := by
        by_contra hc
        apply hW
        unfold WeakGood
        intro t ht
        by_contra hlt
        exact hc ⟨t, ht, not_le.1 hlt⟩
      have hδ : 0 < |sga_Fx ζ β f φ t Z| - b := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, t, ht, ?_⟩
      unfold sga_gn
      rw [hcl t ht]
      linarith
    · rintro ⟨n, t, ht, hg⟩ hW
      unfold WeakGood at hW
      have h1 := hW t ht
      unfold sga_gn at hg
      rw [hcl t ht] at hg
      have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have h3 : |sga_Fx ζ β f φ t Z| ≤ b := h1
      linarith
  have hc : MeasurableSet ({Z₀ : Config N | WeakGood ζ β T Cg f φ Z₀}ᶜ) := by
    rw [hset]
    exact MeasurableSet.iUnion hmeas
  have := hc.compl
  rwa [compl_compl] at this

/-- The good set of `WeakGood` (for the constant `Cg`) is measurable. -/
theorem sga_good_meas (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ Cg K : ℝ)
    (hpad : 0 < pad) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (φ : ℝ → Phase → ℝ) (hφ : WeakTest T pad K φ)
    (N : ℕ) : MeasurableSet {Z₀ : Config N | WeakGood ζ β T Cg f φ Z₀} := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    exact (Set.to_countable _).measurableSet
  · exact sga_good_meas_pos ζ hζ β T pad C₀ c₀ Cg K hpad f hf φ hφ hpos

end ChaosF.Proofs
