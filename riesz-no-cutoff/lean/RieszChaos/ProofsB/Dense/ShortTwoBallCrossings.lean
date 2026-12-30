module

public import RieszChaos.ProofsB.InfoGram.ShortEncounterPullback

public import RieszChaos.ProofsB.Dense.TwoBallVolume
public import RieszChaos.ProofsB.InfoGram.EncounterPullback
public import RieszChaos.ProofsB.InfoGram.EncounterUnion

/-! # Disjoint crossing slices with their exact small-velocity-ball power -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric
open scoped ENNReal

/-- The union of the transported crossing boxes carries weighted mass
of order t ξ⁶ r²; the aperture and position radius do not shrink with ξ. -/
theorem dense_short_two_ball_crossing_mass {t : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase)
    (hPush : ∀ σ∈Icc (t/4) (3*t/4),
      MeasurePreserving (Φ σ 0) (vlasovMeasure f 0) (vlasovMeasure f σ))
    (hf : ∀ σ∈Icc (t/4) (3*t/4), Measurable (f σ))
    (x v w e : Pos) (δ ξ r M : ℝ) (hδ : 0≤δ) (hξ : 0≤ξ) (hξδ : ξ≤δ)
    (hr : 0<r) (ht : 0<t) (hr64 : r≤t/64) (hM : 0≤M)
    (hmass : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ p ∈ infoGram_encounterBox
      (closedBall x δ) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r δ,
        M≤f σ p.1 ∧ M≤f σ p.2)
    (henc : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ z z' : Phase,
      (Φ σ 0 z,Φ σ 0 z') ∈ tbStates x v w e δ r →
        (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
        ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖≤2*r) :
    ∃ U : Set (Phase × Phase), MeasurableSet U ∧
      ENNReal.ofReal ((M^2*tbW^4*δ^6*ξ^6/32)*(t*r^2)) ≤
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) U ∧
      ∀ p ∈ U, ∃ σ ∈ Icc (t/4) (3*t/4),
        (Φ σ 0 p.1,Φ σ 0 p.2) ∈ infoGram_encounterBox
          (closedBall x δ) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r δ := by
  let B := infoGram_encounterBox (closedBall x δ) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r δ
  let E (σ : ℝ) := (Prod.map (Φ σ 0) (Φ σ 0)) ⁻¹' B
  let sep (s : ℝ) (p : Phase × Phase) := ‖(Φ s 0 p.1).1-(Φ s 0 p.2).1‖
  let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let C := M^2*tbW^4*δ^6*ξ^6
  have hC : 0≤C := by dsimp [C]; positivity
  obtain ⟨hB,hsub,hvol⟩ := dense_two_ball_crossing_volume x v w e δ ξ r hδ hξ hξδ hr.le
  have hP (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) :
      MeasurableSet (E σ) ∧ ENNReal.ofReal (C*r^3) ≤ μ (E σ) := by
    have hV : ENNReal.ofReal (tbW^4*δ^6*ξ^6*r^3) ≤ volume B := hvol.ge
    have P := infoGram_short_encounter_pullback Φ (hPush σ hσ) (hf σ hσ) hB hM hV (hmass σ hσ)
    convert P using 3
    dsimp [C]
    ring
  have hLo (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p : Phase × Phase) (hp : p∈E σ)
      (s : ℝ) (hs : s∈Icc 0 t) : (r+|s-σ|)/4≤sep s p :=
    (henc σ hσ p.1 p.2 (hsub hp)).1 s hs
  have hHi (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (p : Phase × Phase) (hp : p∈E σ) :
      sep σ p≤2*r := (henc σ hσ p.1 p.2 (hsub hp)).2
  let U := ⋃ j ∈ Finset.range ⌊t/(16*r)⌋₊, E (t/4+8*r*j)
  have hσ (j : ℕ) (hj : j ∈ Finset.range ⌊t/(16*r)⌋₊) :
      t/4+8*r*j ∈ Icc (t/4) (3*t/4) := tb_sigma_mem ht hr (Finset.mem_range.mp hj)
  refine ⟨U, ?_,
    infoGram_encounter_union μ E sep ht hr hr64 hC (fun σ hσ => (hP σ hσ).1)
      (fun σ hσ => (hP σ hσ).2) hLo hHi, ?_⟩
  · exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => (hP _ (hσ j hj)).1
  · intro p hp
    obtain ⟨j,hj,hq⟩ := mem_iUnion₂.mp hp
    exact ⟨_,hσ j hj,hq⟩

end RieszChaos.ProofsB
