module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.W1NearTupleMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The triple with the past edge incident on the fine receiver. -/
def w1NearTriple (F : Pred) (N : ℕ) (s a b v w : ℝ) (x : Fin 3→Phase) : Prop :=
  w1NearPast F s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2) (x 0) (x 1) ∧
  w1NearPast F s a b v w (x 0) (x 2)

set_option maxHeartbeats 750000 in
theorem w1_near_triple_mass (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s a b v w : ℝ),
      N₀≤N→F.Setup s P Bs T pad Cf cf N→F.α≤a→a≤b→b≤F.α+scTau N→
      0<v→0<w→v≤(b-a)*w→
      MeasurableSet {x : Fin 3→Phase | w1NearTriple F N s a b v w x} ∧
      (Measure.pi fun _ : Fin 3=>RepulsiveChaos.markLaw F.E.f s) {x | w1NearTriple F N s a b v w x}≤
      ENNReal.ofReal (C*logScale N^2*(scTau N*scRf N^2)*((b-a)*v^2*(w*min 1 (w^3)))) := by
  obtain ⟨D,hD,N₁,hfib⟩ := mkt_fibre P hP Bs T pad Cf cf
  obtain ⟨N₂,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₃,h20⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨3200*D^2,by positivity,N₁+N₂+N₃,?_⟩
  intro F N s a b v w hN hF ha hab hb hv hw hvw
  have hτpad := (hpad F N s (by omega) hF).1
  have hL := mid_logScale_one_le N hF.two
  have hτ : 0<scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hW (t : ℝ) (ht : t∈Icc F.α (F.α+scTau N)) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hF.env.data.pad_pos,ht.1],by linarith [hF.ok.order,hF.ok.stop,hF.env.data.pad_pos,hτpad,ht.2]⟩
  have hs : s∈paddedWindow F.E.T pad := hW s ⟨hF.mem.1,by linarith [hF.mem.2,hF.ok.length]⟩
  have habW : Icc a b⊆paddedWindow F.E.T pad := fun t ht=>hW t ⟨ha.trans ht.1,ht.2.trans hb⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := (dns_markLaw_facts hF.env.data.toDensData s hs).1
  let p := w1NearPast F s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2)
  let r := w1NearPast F s a b v w
  have hp : MeasurableSet {x : Phase×Phase | p x.1 x.2} := mkt_visit_meas hF.env.flow hs _ _ _ _ hW
  have hr : MeasurableSet {x : Phase×Phase | r x.1 x.2} := mkt_visit_meas hF.env.flow hs a b v w habW
  constructor
  · let f : (Fin 3→Phase)→Phase×Phase := fun x=>(x 0,x 1)
    let g : (Fin 3→Phase)→Phase×Phase := fun x=>(x 0,x 2)
    have hf : Measurable f := (measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply 1)
    have hg : Measurable g := (measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply 2)
    change MeasurableSet (f ⁻¹' {x | p x.1 x.2}∩g ⁻¹' {x | r x.1 x.2})
    exact (hp.preimage hf).inter (hr.preimage hg)
  let D₁ := D*scTau N*(20*scRf N)^2*(8*logScale N^2)
  let D₂ := D*(b-a)*v^2*(w*min 1 (w^3))
  have h18 : 1≤8*logScale N^2 := by nlinarith [sq_nonneg (logScale N-1)]
  have h₁ (x : Phase) : RepulsiveChaos.markLaw F.E.f s {z | p x z}≤ENNReal.ofReal D₁ := by
    have hR20 := h20 N (by omega)
    have hR' : 20*scRf N≤((F.α+scTau N)-F.α)*(8*logScale N^2) := by
      rw [add_sub_cancel_left]
      exact hR20.trans (le_mul_of_one_le_right hτ.le h18)
    have H := hfib F N s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2) x
      (by omega) hF le_rfl (by linarith) le_rfl (by positivity) (by positivity) hR'
    rw [add_sub_cancel_left,min_eq_left (one_le_pow₀ h18),mul_one] at H
    exact H
  have h₂ (x : Phase) : RepulsiveChaos.markLaw F.E.f s {z | r x z}≤ENNReal.ofReal D₂ :=
    hfib F N s a b v w x (by omega) hF ha hab hb hv hw hvw
  have H := mkt_fubini_three (RepulsiveChaos.markLaw F.E.f s) p r (ENNReal.ofReal D₁) (ENNReal.ofReal D₂) hp hr h₁ h₂
  refine H.trans_eq ?_
  rw [←ENNReal.ofReal_mul (by unfold D₁; positivity)]
  congr 1
  unfold D₁ D₂
  ring
end ChaosF.Proofs
