module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.PointwiseExteriorTests
public import ChaosF.Section3.Proofs.SparseCells

/-! Exterior impulse tests at the two longer step lengths. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private theorem out_long_impulse_at (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (T pad Cf cf a : ℝ) (ha : 0 < a) (δh : ℝ)
    (hexp : ExteriorExponents (100315 * eta) (390269 * eta) δh) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.h = (N : ℝ) ^ (-δh) →
        I.d = scd1 N → I.InTime T → ∀ b, ∃ G : Set (Config N),
        SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧ ∀ z ∈ G,
          ExteriorImpulseBounds (C * logScale N ^ m) I.h I.d (I.from' b) (I.to' b)
            (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u
              (fun j => I.path E b u (z j)) Finset.univ i) := by
  obtain ⟨ζ, hζ⟩ := exists_cutoff
  obtain ⟨C, hC, m, N₁, htest⟩ :=
    exterior_impulse_proof χ ζ hχ hζ (390269 * eta) δh hexp T pad Cf cf a ha
  obtain ⟨N₂, hcore⟩ := miss_core_small
  refine ⟨C, hC, m, max N₁ N₂, ?_⟩
  intro E hE hET N hN hN2 I hI hh hd ht b
  obtain ⟨hs, ht', _, hlen⟩ := price_step_ends ht b
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hd₀ : 0 < I.d := by rw [hd]; unfold scd1 powScale; positivity
  have hεd : E.ε N ≤ I.d / 4 :=
    (hcore N ((le_max_right _ _).trans hN) hN2 E.β hE.beta I hI).trans (by linarith)
  have hEq := pointwise_out_profile_eq hχ hE.cut hζ hε hd₀ hεd
  have hdEq : (N : ℝ) ^ (-(390269 * eta)) = I.d := by
    rw [hd]
    unfold scd1 powScale
    congr 1
    norm_num
  obtain ⟨G, hG, hbound⟩ := htest E.β hE.beta E.f (hET ▸ hE.data)
    E.φ (hET ▸ hE.flow) N ((le_max_left _ _).trans hN) hN2
    (I.from' b) hs (I.to' b) ht' (hlen.trans_eq hh) Finset.univ
  refine ⟨G, hG, fun z hz => ?_⟩
  rw [hEq]
  simpa only [hdEq, ← hh, Env.ε, Step.path] using (hbound z hz).1

theorem out_long_impulse (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, (I.h = sch1 N ∨ I.h = scHm N) → I.d = scd1 N →
        I.InTime T → ∀ b, ∃ G : Set (Config N),
        SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧ ∀ z ∈ G,
          ExteriorImpulseBounds (C * logScale N ^ m) I.h I.d (I.from' b) (I.to' b)
            (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u
              (fun j => I.path E b u (z j)) Finset.univ i) := by
  have hAux : ExteriorExponents (100315 * eta) (390269 * eta) (233783 * eta) := by
    constructor <;> norm_num [eta]
  obtain ⟨C₁, hC₁, m₁, N₁, hout⟩ :=
    out_long_impulse_at χ hχ T pad Cf cf a ha (219583 * eta) exteriorExponents_outer
  obtain ⟨C₂, hC₂, m₂, N₂, haux⟩ :=
    out_long_impulse_at χ hχ T pad Cf cf a ha (233783 * eta) hAux
  refine ⟨C₁ + C₂, by positivity, m₁ + m₂, max N₁ N₂, ?_⟩
  intro E hE hET N hN hN2 I hh hd ht b
  have hlog : 1 ≤ logScale N := st_logScale_one hN2
  have hraising (Ci : ℝ) (hCi : 0 ≤ Ci) (hC : Ci ≤ C₁ + C₂) (mi : ℕ) (hm : mi ≤ m₁ + m₂) :
      Ci * logScale N ^ mi ≤ (C₁ + C₂) * logScale N ^ (m₁ + m₂) := by
    exact mul_le_mul hC (pow_le_pow_right₀ hlog hm)
      (pow_nonneg (zero_le_one.trans hlog) _) (by positivity)
  have hh₀ : 0 ≤ I.h := sub_nonneg.mpr ht.order |>.trans ht.length
  rcases hh with hh | hh
  · have hh' : I.h = (N : ℝ) ^ (-(219583 * eta)) := by
      rw [hh]; unfold sch1 powScale; congr 1; norm_num
    obtain ⟨G, hG, H⟩ := hout E hE hET N ((le_max_left _ _).trans hN) hN2 I
      (Or.inr (Or.inl ⟨hh, hd⟩)) hh' hd ht b
    exact ⟨G, hG, fun z hz => inl_ext_mono
      (hraising C₁ hC₁.le (by linarith) m₁ (by omega)) hh₀ (H z hz)⟩
  · have hh' : I.h = (N : ℝ) ^ (-(233783 * eta)) := by
      rw [hh]; unfold scHm powScale; congr 1; norm_num
    obtain ⟨G, hG, H⟩ := haux E hE hET N ((le_max_right _ _).trans hN) hN2 I
      (Or.inr (Or.inr ⟨hh, hd⟩)) hh' hd ht b
    exact ⟨G, hG, fun z hz => inl_ext_mono
      (hraising C₂ hC₂.le (by linarith) m₂ (by omega)) hh₀ (H z hz)⟩

end ChaosF.Proofs
