module
public import ChaosF.Section6.Proofs.CurrentSignedEncounter
public import ChaosF.Section6.Proofs.CurrentRootPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S6 ChaosF.S7
open scoped ENNReal

noncomputable def currentEncounterWeight (F : Pred) {N : ℕ}
    (L : Restart N) (r U Cf B : ℝ) (z z' : Phase) : ℝ :=
  if currentEncounter F L r U Cf z z' then B else 0

set_option maxHeartbeats 750000 in
/-- The current encounter kernel has expectation proportional to the
current duration. For a prescribed ball, the root probability supplies
the additional spatial volume factor. -/
theorem current_encounter_ball_budget {F : Pred} {N : ℕ} (L : Restart N) (r U B : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hr : 0<r) (hU : 0<U) (hB : 0≤B)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (x : Pos) (y : ℝ) (hy : 0<y)
    (n : ℕ) (hn : 1≤n) :
    let V := {z : Phase | ‖x-(F.E.φ t L.I.a z).1‖≤y}
    let W := fun z z'=>if z∈V then currentEncounterWeight F L r U Cf B z z' else 0
    let m := B*(16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h)))
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Zh∈G,FutureTupleBudget coefPairSupport (fun a=>coefPairValue W a Zh)
        ((N:ℝ)^2*(m*(K*coarseMassK Cf cf*y^3))) n 2 := by
  intro V W m
  have hCf := hF.env.data.C_pos.le
  have hs : L.I.a∈paddedWindow F.E.T pad := ⟨by linarith [hF.ok.start,hF.mem.1],by linarith [hF.ok.stop,hF.mem.2]⟩
  have ht' : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.stop,hL.suffix,ht.2,hF.env.data.pad_pos]⟩
  obtain ⟨hcont,_⟩ := coarse_reference_transport hF.env.data hF.env.flow hs ht'
  have hVm : MeasurableSet V := measurableSet_le (measurable_const.sub hcont.measurable.fst).norm measurable_const
  let f := currentEncounterWeight F L r U Cf B
  have hfm : Measurable (Function.uncurry f) :=
    measurable_const.piecewise (currentEncounter_meas L r U P Bs T pad Cf cf hF Λ hL hh hpad) measurable_const
  have hfb (z z' : Phase) : 0≤f z z' ∧ f z z'≤B := by
    unfold f currentEncounterWeight
    split <;> simp_all
  have hm : 0≤m := by
    have hM := coarseMassK_nonneg Cf cf hCf
    unfold m
    positivity
  have hmean (z : Phase) : ∫ z',f z z' ∂μ≤m := by
    let S := {z' | currentEncounter F L r U Cf z z'}
    have hS : MeasurableSet S := (measurable_const.prodMk measurable_id)
      (currentEncounter_meas L r U P Bs T pad Cf cf hF Λ hL hh hpad)
    have he : f z=S.indicator (fun _=>B) := by
      funext z'
      by_cases h : z'∈S
      · rw [indicator_of_mem h]
        exact if_pos h
      · rw [indicator_of_notMem h]
        exact if_neg h
    have hpp := currentEncounter_prob L r U P Bs T pad Cf cf hF Λ hL hh hpad hr hU μ K hK hμ z
    have hp₀ : 0≤16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h)) := by
      have := coarseMassK_nonneg Cf cf hCf
      positivity
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpp
    rw [ENNReal.toReal_ofReal hp₀] at hp
    rw [he,integral_indicator hS,setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hp hB).trans_eq (by unfold m; ring)
  obtain ⟨G,hG,hPr,hG'⟩ := current_root_pair_budget μ f B m hB hm hfm hfb hmean V hVm N n hn
  refine ⟨G,hG,hPr,?_⟩
  intro Zh hZh w hw J hJ hinc
  have h := hG' Zh hZh w hw J hJ hinc
  have hmass := coarse_one_mass hF.env.data hF.env.flow hs ht' μ K hK hμ x y hy
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  have hM : 0≤K*coarseMassK Cf cf*y^3 := by have := coarseMassK_nonneg Cf cf hCf; positivity
  rw [ENNReal.toReal_ofReal hM] at hp
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hm) (by positivity : 0≤(N:ℝ)^2))
    (by positivity : 0≤2*Real.exp 1)) _)

end ChaosF.Proofs
