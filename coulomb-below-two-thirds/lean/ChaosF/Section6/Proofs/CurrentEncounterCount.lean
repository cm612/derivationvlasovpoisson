module
public import ChaosF.Section6.Proofs.CurrentEncounterBall

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Total directed current encounter count, on every adaptive set with
bounded incidence. This is the unlocalized part of the weighted
receiver mass test. -/
theorem current_encounter_count {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (m n : ℕ) (hn : 1≤n) :
    let A₀ := 16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))
    ∃ G : Set (Config N),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Zh∈G,∀ A : Finset (Fin N×Fin N),
        (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m) →
        (∀ a∈A,a.1≠a.2 ∧ currentEncounter F L r U Cf (Zh a.1) (Zh a.2)) →
        (A.card:ℝ)≤2*Real.exp 1*((N:ℝ)^2*A₀)+4*(n:ℝ)*m := by
  intro A₀
  let f := currentEncounterWeight F L r U Cf 1
  have hfm : Measurable (Function.uncurry f) :=
    measurable_const.piecewise (currentEncounter_meas L r U P Bs T pad Cf cf hF Λ hL hh hpad) measurable_const
  have hfb (z z' : Phase) : 0≤f z z' ∧ f z z'≤1 := by unfold f currentEncounterWeight; split <;> norm_num
  have hm : 0≤A₀ := by
    have := coarseMassK_nonneg Cf cf hF.env.data.C_pos.le
    have := hF.env.data.C_pos.le
    unfold A₀
    positivity
  have hmean (z : Phase) : ∫ z',f z z' ∂μ≤A₀ := by
    let S := {z' | currentEncounter F L r U Cf z z'}
    have hS : MeasurableSet S := (measurable_const.prodMk measurable_id)
      (currentEncounter_meas L r U P Bs T pad Cf cf hF Λ hL hh hpad)
    have he : f z=S.indicator 1 := by
      funext z'
      by_cases h : z'∈S
      · rw [indicator_of_mem h]; exact if_pos h
      · rw [indicator_of_notMem h]; exact if_neg h
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (currentEncounter_prob L r U P Bs T pad Cf cf hF Λ hL hh hpad hr hU μ K hK hμ z)
    rw [ENNReal.toReal_ofReal hm] at hp
    rw [he,integral_indicator hS]
    simpa [Measure.real] using hp
  obtain ⟨G,hG,hPr,hG'⟩ := coef_pair_budget μ f 1 A₀ zero_le_one hm hfm hfb hmean N n hn
  refine ⟨G,hG,hPr,?_⟩
  intro Z hZ A hinc hgood
  have hOne (a : Fin N×Fin N) (ha : a∈A) : coefPairValue f a Z=1 := by
    obtain ⟨hij,hg⟩ := hgood a ha
    simp [coefPairValue,f,currentEncounterWeight,hij,hg]
  have H := future_tuple_budget_subset coefPairSupport (fun a=>coefPairValue f a Z) ((N:ℝ)^2*A₀) n 2
      (hG' Z hZ) A m (by positivity)
      (fun l=>by
        have he : ∑ a∈A.filter (fun a=>l∈coefPairSupport a),coefPairValue f a Z=
            ((A.filter (fun a=>l∈coefPairSupport a)).card:ℝ) := by
          rw [show ∑ a∈A.filter (fun a=>l∈coefPairSupport a),coefPairValue f a Z=
            ∑ a∈A.filter (fun a=>l∈coefPairSupport a),(1:ℝ) from sum_congr rfl fun a ha=>hOne a (mem_filter.mp ha).1]
          simp
        rw [he]; exact_mod_cast hinc l)
  have he : ∑ a∈A,coefPairValue f a Z=(A.card:ℝ) := by
    rw [show ∑ a∈A,coefPairValue f a Z=∑ _a∈A,(1:ℝ) from sum_congr rfl hOne]; simp
  rw [he] at H
  exact H.trans_eq (by norm_num <;> ring <;> simp)

end ChaosF.Proofs
