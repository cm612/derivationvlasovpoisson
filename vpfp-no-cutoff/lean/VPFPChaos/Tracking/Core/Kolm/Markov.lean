module

public import VPFPChaos.Tracking.Core.Kolm.Hyps
public import VPFPChaos.Tracking.Core.Kolm.FlowMeas
public import VPFPChaos.Tracking.Core.Kolm.Indep
public import VPFPChaos.Tracking.Core.Kolm.FlowBase

/-!
# The Markov property of the backward test (L6)

`trkCK_markov_proved`: for `s ≤ r ≤ t ≤ T`, `U(s,z) = ∫ U(r, Φ^w_{s,r} z) dW(w)`, where
`U(s,z) = ∫ J_a(y, (Φ^w_{s,t} z).1) dW(w)`.

Proof.  Put `ρ = r`.  By the cocycle property, `Φ^w_{s,t} z = Φ^w_{ρ,t}(Φ^w_{s,ρ} z)`.  The stopped
path `stop_ρ w` determines `Φ^w_{s,ρ}` and the future increment path `incr_ρ w` determines
`Φ^w_{ρ,t}` (`trkCK_flowMap_stop`, `trkCK_flowMap_incr`).  So both sides are integrals of the
function `K(p,q) = J_a(y, (Φ^q_{ρ,t}(Φ^p_{s,ρ} z)).1)` of the pair `(stop_ρ w, incr_ρ w')`, and the
two sides agree by the independence of `stop_ρ` and `incr_ρ` under `W` and Fubini on `W ⊗ W`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.P3 VPFPChaos.Tracking.A4
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The integrand of the Markov identity: `J_a(y, (Φ^q_{ρ,t}(Φ^p_{s,ρ} z)).1)`. -/
noncomputable def trkCK_Kf {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (φ : Pos → ℝ) (a : ℝ)
    (y : Pos) (jc : Fin 3) (s ρ t : ℝ) (z : Phase) (p q : C(ℝ≥0, Pos)) : ℝ :=
  trkP3_Ja φ a y (trkS2_flowMap hField hT hν0 q ρ t (trkS2_flowMap hField hT hν0 p s ρ z)).1 jc

/-- `J_a(y, ·)` is bounded, for a mollifier and `a > 0`. -/
lemma trkCK_Ja_bdd {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos)
    (jc : Fin 3) : ∃ B : ℝ, ∀ x : Pos, ‖trkP3_Ja φ a y x jc‖ ≤ B := by
  obtain ⟨C, -, hC⟩ := trkA4_Ja_bound (trkP3_mollifier_toA4 hφ)
  refine ⟨C * a ^ (-(2 : ℝ)), fun x => ?_⟩
  rw [trkP3_Ja_eq_A4]
  exact hC a ha y x jc

/-- The integrand `K` is measurable on the product of path spaces. -/
lemma trkCK_Kf_measurable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {s ρ t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hsρ : s ≤ ρ) (hρ : ρ ∈ Icc (0 : ℝ) T)
    (ht : t ∈ Icc ρ T) (z : Phase) :
    Measurable (fun q : C(ℝ≥0, Pos) × C(ℝ≥0, Pos) => trkCK_Kf hField hT.le hν0 φ a y jc s ρ t z
      q.1 q.2) := by
  have ht' : ρ ∈ Icc s T := ⟨hsρ, hρ.2⟩
  have h := trkCK_flowMap_continuous hField hT hν0 hν1 hs ht'
  have h2 : Continuous (fun p : C(ℝ≥0, Pos) => ((p, z) : C(ℝ≥0, Pos) × Phase)) :=
    Continuous.prodMk continuous_id continuous_const
  have hA0 := h.comp h2
  have hA : Continuous (fun p : C(ℝ≥0, Pos) => trkS2_flowMap hField hT.le hν0 p s ρ z) := hA0
  have hF1' := trkCK_flowMap_continuous hField hT hν0 hν1 hρ ht
  have hF1 : Continuous (fun c : C(ℝ≥0, Pos) × Phase =>
      (trkS2_flowMap hField hT.le hν0 c.1 ρ t c.2).1) := continuous_fst.comp hF1'
  have hJ := (trkP3_Ja_continuous hφ ha y jc).comp hF1
  have hG2m : Measurable (fun c : C(ℝ≥0, Pos) × Phase =>
      trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 c.1 ρ t c.2).1 jc) := hJ.measurable
  have hpr : Measurable (fun q : C(ℝ≥0, Pos) × C(ℝ≥0, Pos) =>
      ((q.2, trkS2_flowMap hField hT.le hν0 q.1 s ρ z) : C(ℝ≥0, Pos) × Phase)) :=
    measurable_snd.prodMk (hA.measurable.comp measurable_fst)
  have hfin := hG2m.comp hpr
  unfold trkCK_Kf
  exact hfin

/-- The Markov property of the backward test. -/
theorem trkCK_markov_proved {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t : ℝ) :
    trkCK_MarkovProp hField hT hν0 φ a y jc W t := by
  intro s r z hs hsr hrt htT
  haveI := hW.isProbabilityMeasure
  have hr0 : 0 ≤ r := hs.trans hsr
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = r := ⟨r.toNNReal, Real.coe_toNNReal r hr0⟩
  have hρT : (ρ : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg ρ, hrt.trans htT⟩
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hsr.trans (hrt.trans htT)⟩
  have htρ : t ∈ Icc (ρ : ℝ) T := ⟨hrt, htT⟩
  obtain ⟨B, hB⟩ := trkCK_Ja_bdd hφ ha y jc
  -- the three identities of the flow
  have hS : ∀ w, trkS2_flowMap hField hT.le hν0 w s (ρ : ℝ) z =
      trkS2_flowMap hField hT.le hν0 (stopPath ρ w) s (ρ : ℝ) z :=
    fun w => trkCK_flowMap_stop hField hT.le hν0 w ρ hs hsr (hrt.trans htT) z
  have hI : ∀ w (x : Phase), trkS2_flowMap hField hT.le hν0 w (ρ : ℝ) t x =
      trkS2_flowMap hField hT.le hν0 (trkCK_incrPath ρ w) (ρ : ℝ) t x :=
    fun w x => trkCK_flowMap_incr hField hT.le hν0 w ρ hrt htT x
  have hC : ∀ w, trkS2_flowMap hField hT.le hν0 w s t z =
      trkS2_flowMap hField hT.le hν0 w (ρ : ℝ) t (trkS2_flowMap hField hT.le hν0 w s (ρ : ℝ) z) :=
    fun w => trkCK_flowMap_comp hT hν0 hν1 hField hEm W w hs hsr hrt htT z
  -- pointwise identities
  have hpt1 : ∀ w, trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc =
      trkCK_Kf hField hT.le hν0 φ a y jc s ρ t z (stopPath ρ w) (trkCK_incrPath ρ w) := by
    intro w
    rw [hC w, hI w, hS w]
    rfl
  have hpt2 : ∀ w w', trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w' (ρ : ℝ) t
      (trkS2_flowMap hField hT.le hν0 w s (ρ : ℝ) z)).1 jc =
      trkCK_Kf hField hT.le hν0 φ a y jc s ρ t z (stopPath ρ w) (trkCK_incrPath ρ w') := by
    intro w w'
    rw [hS w, hI w']
    rfl
  -- measurability and integrability
  set K : C(ℝ≥0, Pos) × C(ℝ≥0, Pos) → ℝ := fun q => trkCK_Kf hField hT.le hν0 φ a y jc s ρ t z
    q.1 q.2 with hKdef
  have hKm : Measurable K := trkCK_Kf_measurable hField hT hν0 hν1 hφ ha y jc hsT hsr hρT htρ z
  have hmS : Measurable (stopPath ρ) := measurable_stopPath ρ
  have hmI : Measurable (trkCK_incrPath ρ) := measurable_trkCK_incrPath ρ
  have hGm : Measurable (fun p : C(ℝ≥0, Pos) × C(ℝ≥0, Pos) => K (stopPath ρ p.1, trkCK_incrPath ρ p.2)) :=
    hKm.comp (hmS.comp measurable_fst |>.prodMk (hmI.comp measurable_snd))
  have hGi : Integrable (fun p : C(ℝ≥0, Pos) × C(ℝ≥0, Pos) =>
      K (stopPath ρ p.1, trkCK_incrPath ρ p.2)) (W.prod W) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    exact hB _
  have hind := trkCK_indepFun_stop_incr hW ρ
  have hjoint : W.map (fun w => (stopPath ρ w, trkCK_incrPath ρ w)) =
      (W.map (stopPath ρ)).prod (W.map (trkCK_incrPath ρ)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmS.aemeasurable hmI.aemeasurable).1 hind
  have hpair : Measurable (fun w => (stopPath ρ w, trkCK_incrPath ρ w)) := hmS.prodMk hmI
  have e1 : ∫ w, K (stopPath ρ w, trkCK_incrPath ρ w) ∂W =
      ∫ q, K q ∂((W.map (stopPath ρ)).prod (W.map (trkCK_incrPath ρ))) := by
    rw [← hjoint, integral_map hpair.aemeasurable hKm.aestronglyMeasurable]
  have e2 : ∫ p, K (stopPath ρ p.1, trkCK_incrPath ρ p.2) ∂(W.prod W) =
      ∫ q, K q ∂((W.map (stopPath ρ)).prod (W.map (trkCK_incrPath ρ))) := by
    rw [Measure.map_prod_map W W hmS hmI, integral_map
      (hmS.prodMap hmI).aemeasurable hKm.aestronglyMeasurable]
    rfl
  have eR : ∫ w, ∫ w', K (stopPath ρ w, trkCK_incrPath ρ w') ∂W ∂W =
      ∫ p, K (stopPath ρ p.1, trkCK_incrPath ρ p.2) ∂(W.prod W) :=
    (integral_prod _ hGi).symm
  -- assemble
  unfold trkCK_U
  calc _ = ∫ w, K (stopPath ρ w, trkCK_incrPath ρ w) ∂W :=
        integral_congr_ae (ae_of_all _ hpt1)
    _ = ∫ q, K q ∂((W.map (stopPath ρ)).prod (W.map (trkCK_incrPath ρ))) := e1
    _ = ∫ p, K (stopPath ρ p.1, trkCK_incrPath ρ p.2) ∂(W.prod W) := e2.symm
    _ = ∫ w, ∫ w', K (stopPath ρ w, trkCK_incrPath ρ w') ∂W ∂W := eR.symm
    _ = _ := integral_congr_ae (ae_of_all _ fun w =>
        integral_congr_ae (ae_of_all _ fun w' => (hpt2 w w').symm))

end VPFPChaos.Tracking.Core
