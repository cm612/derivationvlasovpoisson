module

public import RieszChaos.ProofsB.VarConc.VarConcK4a

/-! # K4b: one step of the chain (overlap plus flow composition), ENNReal helpers -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The overlap error is monotone in the time gap. -/
lemma conc_overlapError_mono (N : ℕ) {τ H : ℝ} (hτ : 0 ≤ τ) (hτH : τ ≤ H) :
    overlapError N τ ≤ overlapError N H := by
  unfold overlapError
  have : 0 ≤ (N : ℝ) ^ coulombOmega := Real.rpow_nonneg (Nat.cast_nonneg N) _
  nlinarith

/-- One step of the chain: the particle laws `Q s = particleLaw S (concF s) (t - s)` at two
times `s ≤ s' ≤ t` are within the overlap bound of the gap `s' - s`. -/
lemma conc_step {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {K : ℝ}
    (hov : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N)
        ≤ K * overlapError N (t - s))
    {s s' t : ℝ} (h0 : 0 ≤ s) (hss' : s ≤ s') (hs't : s' ≤ t) (htT : t ≤ T) :
    tvDistPaper (particleLaw S (concF T f s) (t - s)) (particleLaw S (concF T f s') (t - s'))
      ≤ K * overlapError N (s' - s) := by
  have hT := hf.toBaseProfile.hT
  have hs : s ∈ profileTimeInterval T := ⟨h0, by linarith⟩
  have hs'm : s' ∈ profileTimeInterval T := ⟨by linarith, by linarith⟩
  rw [concF_eq_of_mem hs, concF_eq_of_mem hs'm]
  have hnull : initialProductLaw (f s) N (collisionSet N) = 0 :=
    conc_init_null (conc_slice_continuous hf hs).measurable
  rw [conc_particle_step hS (f s) hnull s s' t]
  have e : particleLaw S (f s') (t - s') = (productLaw f s' N).map (S (t - s')) := rfl
  rw [e]
  haveI := conc_particleLaw_isProb hf hS hs (s' - s)
  haveI := conc_productLaw_isProb hf hs'm N
  have h1 := conc_tv_map (particleLaw S (f s) (s' - s)) (productLaw f s' N) (S (t - s'))
    (hS.measurable (t - s'))
  have h2 := hov s s' h0 hss' (by linarith)
  exact h1.trans h2

/-- At the final time the particle law is the product law. -/
lemma conc_end {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    particleLaw S (concF T f t) (t - t) = productLaw f t N := by
  rw [conc_particleLaw_self hS, concF_eq_of_mem ht]
  rfl

/-- Division by a step `H` of an ENNReal integral bounded by `H * B` gives a bound by `B`. -/
lemma conc_ennreal_div_step {H B : ℝ} (hH : 0 < H) (hB : 0 ≤ B) {x : ℝ≥0∞}
    (hx : x ≤ ENNReal.ofReal (H * B)) :
    x * (ENNReal.ofReal H)⁻¹ ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_inv_of_pos hH]
  calc x * ENNReal.ofReal H⁻¹ ≤ ENNReal.ofReal (H * B) * ENNReal.ofReal H⁻¹ := by gcongr
    _ = ENNReal.ofReal (H * B * H⁻¹) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal B := by
          congr 1
          field_simp

end RieszChaos.ProofsB
