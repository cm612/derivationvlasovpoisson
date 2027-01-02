module

public import VPFPChaos.Tracking.H3.Close.FluxRepPath
public import VPFPChaos.Tracking.H3.Close.FluxRepDensity
public import VPFPChaos.Tracking.H3.Close.FluxEdge
public import VPFPChaos.Tracking.H3.Close.FluxProfileW
public import VPFPChaos.Tracking.H3.FluxTestField

/-!
# Flux representation tools

Auxiliary invariance and integrability lemmas for the H3 flux representation:
the corrected exterior profile depends only on the path on `[0,T]`, and the
pairing and bound functions are integrable on the stopped supports.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F2

/-- The corrected exterior profile depends only on the path on `[0,T]`. -/
lemma trkH3M2_extProfile_congr_path
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {hk1 : k + 1 ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z₁ Z₂ : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ r (hr : r ∈ Icc (0 : ℝ) T),
      Z₁ ω r = Z₂ ω r) (i : Fin k) (z : Fin k → Phase) :
    trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z₁ t s i z =
      trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z₂ t s i z := by
  unfold trkH3_m6_extProfile
  have hd := trkH3M_hdens_congr_path (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (n := n) (k := k + 1) (hk := hk1)
    (α := α) (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
    (Z₁ := Z₁) (Z₂ := Z₂) hT hs ht hpath
  rw [hd]

/-- A.e. measurability of `ofReal` of the H3 weight for any a.e. solution. -/
lemma trkH3M2_weight_ofReal_aemeasurable
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 b L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hIn : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {t s : ℝ} (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t) :
    AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      (sampleLaw n fIn W) := by
  exact ENNReal.measurable_ofReal.comp_aemeasurable
    (trkH3_weight_aemeasurable (φ := φ) hφ hT hm hκ hN hL0pos hIn hnlow hD hZ
      hk hB ht hs)

/-- The corrected production exterior profile agrees with the guide profile. -/
lemma trkH3M2_extProfile_eq_W
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (i : Fin k)
    (z : Fin k → Phase) :
    trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z =
      trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z := by
  unfold trkH3_m6_extProfile trkH3W_extProfile
  simp only [trkH3W_append_last]

/-- Integrability of the exterior-profile pairing against a bounded measurable
test field, from the exchangeability pairing and Fubini. -/
lemma trkH3M2_extProfile_integrable_inner
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) (b M0 : ℝ)
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) (α : ℝ)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (mfun : ℝ → ℝ)
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k) {Y : (Fin k → Phase) → Pos} (hYm : Measurable Y)
    (hYb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Y z‖ ≤ C) :
    Integrable (fun z : Fin k → Phase =>
      inner ℝ (trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
        fIn W Z t s i z) (Y z)) (volume : Measure (Fin k → Phase)) := by
  have hpair := (trkH3W_extProfile_pairing (φ := φ) (b := b) (M0 := M0) (mfun := mfun)
    hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk hk1 hα hB ht hs i hYm hYb).1
  have hfun : (fun z : Fin k → Phase =>
      inner ℝ (trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
        fIn W Z t s i z) (Y z)) =
      fun z : Fin k → Phase =>
        inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) (Y z) := by
    funext z
    rw [trkH3M2_extProfile_eq_W]
  rw [hfun]
  exact hpair

/-- Measurability of the vector-valued `c`-part of the flux for a jointly
measurable path. -/
lemma trkH3M2_fluxC_vec_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {E : ℝ → Pos → Pos} (hE : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    {n k : ℕ} (hk : k ≤ n) {Z : Config n × Noise n → ℝ → Config n}
    (hZ : Measurable (Function.uncurry Z)) (s : ℝ) (i : Fin k) :
    Measurable (fun ω : Config n × Noise n => trkH3_m6_fluxC φ N E k Z s hk ω i) := by
  have hpi : Measurable (fun ω : Config n × Noise n => fun r : Fin 3 =>
      (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r) :=
    measurable_pi_iff.2 fun r =>
      trkH3M_fluxC_measurable (φ := φ) hφ hN hE hk hZ s i r
  exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi

end VPFPChaos.Tracking.H3Close
