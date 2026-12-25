module
public import ChaosF.Section6.Proofs.CurrentSampledRoot
public import ChaosF.Section6.Proofs.CurrentEncounterBall

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Measurable exceptional event for the sampled centre. All edges
meeting the centre label are excluded before applying the pair test. -/
def CurrentRootBallBad {F : Pred} {N : ℕ} (L : Restart N)
    (r U Cf t y θ : ℝ) (k : Fin N) (m : ℕ) : Set (Phase×Config N) :=
  {p | ∃ A : Finset (Fin N×Fin N), θ<(A.card:ℝ) ∧
    (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m) ∧
    ∀ a∈A,a.1≠a.2 ∧ a.1≠k ∧ a.2≠k ∧
      currentEncounter F L r U Cf (p.2 a.1) (p.2 a.2) ∧
      ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a (p.2 a.1)).1‖≤y}

set_option maxHeartbeats 750000 in
theorem current_root_ball_event {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (y : ℝ) (hy : 0<y)
    (k : Fin N) (m n : ℕ) (hn : 1≤n) :
    let A₀ := 16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))
    let θ := 2*Real.exp 1*((N:ℝ)^2*(A₀*(K*coarseMassK Cf cf*y^3)))+4*(n:ℝ)*m
    ∃ G : Set (Config N),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Zh∈G,∀ A : Finset (Fin N×Fin N),
        (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m) →
        (∀ a∈A,a.1≠a.2 ∧ a.1≠k ∧ a.2≠k ∧
          currentEncounter F L r U Cf (Zh a.1) (Zh a.2) ∧
          ‖(F.E.φ t L.I.a (Zh k)).1-(F.E.φ t L.I.a (Zh a.1)).1‖≤y) →
        (A.card:ℝ)≤θ := by
  intro A₀ θ
  let E := CurrentRootBallBad (F:=F) L r U Cf t y θ k m
  let ν := Measure.pi fun _ : Fin N=>μ
  have hCf := hF.env.data.C_pos.le
  have hs : L.I.a∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hF.mem.1],by linarith [hF.ok.stop,hF.mem.2]⟩
  have ht' : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.stop,hL.suffix,ht.2,hF.env.data.pad_pos]⟩
  obtain ⟨hc,_⟩ := coarse_reference_transport hF.env.data hF.env.flow hs ht'
  have hE : MeasurableSet E := by
    have heq : E=⋃ A : Finset (Fin N×Fin N), {p : Phase×Config N | θ<(A.card:ℝ) ∧
      (∀ l,(A.filter (fun a=>l∈coefPairSupport a)).card≤m)}∩
      ⋂ a∈A,{p | a.1≠a.2 ∧ a.1≠k ∧ a.2≠k ∧
      currentEncounter F L r U Cf (p.2 a.1) (p.2 a.2) ∧
      ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a (p.2 a.1)).1‖≤y} := by
      ext p
      simp [E,CurrentRootBallBad,and_assoc]
    rw [heq]
    apply MeasurableSet.iUnion
    intro A
    apply MeasurableSet.inter (MeasurableSet.const _)
    apply Finset.measurableSet_biInter
    intro a _
    have hpos : MeasurableSet {p : Phase×Config N |
        ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a (p.2 a.1)).1‖≤y} :=
      measurableSet_le ((hc.measurable.comp measurable_fst).fst.sub
        ((hc.measurable.comp ((measurable_pi_apply a.1).comp measurable_snd)).fst)).norm measurable_const
    have henc : MeasurableSet {p : Phase×Config N | currentEncounter F L r U Cf (p.2 a.1) (p.2 a.2)} := by
      let e := fun p : Phase×Config N=>(p.2 a.1,p.2 a.2)
      have hm : Measurable e := ((measurable_pi_apply a.1).comp measurable_snd).prodMk ((measurable_pi_apply a.2).comp measurable_snd)
      change MeasurableSet (e ⁻¹' {p : Phase×Phase | currentEncounter F L r U Cf p.1 p.2})
      exact hm (currentEncounter_meas L r U P Bs T pad Cf cf hF Λ hL hh hpad)
    exact (MeasurableSet.const _).inter (MeasurableSet.const _ |>.inter ((MeasurableSet.const _).inter (henc.inter hpos)))
  have hdep (x : Phase) (Z : Config N) (z : Phase) : (x,Function.update Z k z)∈E ↔ (x,Z)∈E := by
    unfold E CurrentRootBallBad
    constructor
    · rintro ⟨A,hA,hinc,hgood⟩
      refine ⟨A,hA,hinc,?_⟩
      intro a ha
      obtain ⟨hij,hi,hj,hg,hball⟩ := hgood a ha
      dsimp only at hg hball
      rw [Function.update_of_ne hi,Function.update_of_ne hj] at hg
      rw [Function.update_of_ne hi] at hball
      exact ⟨hij,hi,hj,hg,hball⟩
    · rintro ⟨A,hA,hinc,hgood⟩
      refine ⟨A,hA,hinc,?_⟩
      intro a ha
      obtain ⟨hij,hi,hj,hg,hball⟩ := hgood a ha
      dsimp only
      rw [Function.update_of_ne hi,Function.update_of_ne hj]
      exact ⟨hij,hi,hj,hg,hball⟩
  have hprob (x : Phase) : ν {Z | (x,Z)∈E}≤ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
    obtain ⟨G,hG,hPr,hG'⟩ := current_encounter_ball_budget L r U 1 P Bs T pad Cf cf Λ hF hL hh hpad hr hU zero_le_one
      μ K hK hμ t ht (F.E.φ t L.I.a x).1 y hy n hn
    refine (measure_mono (show {Z | (x,Z)∈E}⊆Gᶜ from ?_)).trans hPr
    intro Z hZ
    intro hZG
    obtain ⟨A,hA,hinc,hgood⟩ := hZ
    let f := fun z z'=>if ‖(F.E.φ t L.I.a x).1-(F.E.φ t L.I.a z).1‖≤y then currentEncounterWeight F L r U Cf 1 z z' else 0
    have hOne (a : Fin N×Fin N) (ha : a∈A) : coefPairValue f a Z=1 := by
      obtain ⟨hij,hi,hj,hg,hball⟩ := hgood a ha
      simp [coefPairValue,f,currentEncounterWeight,hij,hg,hball]
    have H := future_tuple_budget_subset coefPairSupport (fun a=>coefPairValue f a Z) ((N:ℝ)^2*(A₀*(K*coarseMassK Cf cf*y^3))) n 2
      (by simpa only [one_mul,f,A₀,Set.mem_setOf_eq] using hG' Z hZG) A m (by positivity)
      (fun l=>by
        have he : ∑ a∈A.filter (fun a=>l∈coefPairSupport a),coefPairValue f a Z=
            ((A.filter (fun a=>l∈coefPairSupport a)).card:ℝ) := by
          rw [show ∑ a∈A.filter (fun a=>l∈coefPairSupport a),coefPairValue f a Z=
            ∑ a∈A.filter (fun a=>l∈coefPairSupport a),(1:ℝ) from sum_congr rfl fun a ha=>hOne a (mem_filter.mp ha).1]
          simp
        rw [he]
        exact_mod_cast hinc l)
    have he : ∑ a∈A,coefPairValue f a Z=(A.card:ℝ) := by
      rw [show ∑ a∈A,coefPairValue f a Z=∑ _a∈A,(1:ℝ) from sum_congr rfl hOne]
      simp
    rw [he] at H
    exact hA.not_ge (H.trans_eq (by unfold θ; ring))
  let G := {Z : Config N | (Z k,Z)∉E}
  have hGm : MeasurableSet G := by
    let e := fun Z : Config N=>(Z k,Z)
    have hm : Measurable e := (measurable_pi_apply k).prodMk measurable_id
    change MeasurableSet (e ⁻¹' Eᶜ)
    exact hm hE.compl
  refine ⟨G,hGm,?_,?_⟩
  · have hcomp : Gᶜ={Z : Config N | (Z k,Z)∈E} := by ext Z; simp [G]
    rw [hcomp]
    exact current_sampled_root_event μ k E hE hdep _ hprob
  · intro Z hZ A hinc hgood
    by_contra hbad
    exact hZ ⟨A,lt_of_not_ge hbad,hinc,hgood⟩

end ChaosF.Proofs
