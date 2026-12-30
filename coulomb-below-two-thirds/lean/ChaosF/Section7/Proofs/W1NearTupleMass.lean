module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MktQuad
public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section7.Proofs.W1NearPastTail

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A tree of three visits on distinct labels; the fine partner is
the first edge, and the past edge can attach at either end of the
middle derivative edge. -/
def w1NearTree (F : Pred) (N : ℕ) (s a b y u v w : ℝ) (c : Fin 4) (x : Fin 4→Phase) : Prop :=
  w1NearPast F s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2) (x 0) (x 1) ∧
  w1NearPast F s F.α (F.α+scTau N) y u (x 0) (x 2) ∧
  w1NearPast F s a b v w (x c) (x 3)

theorem w1_near_tree_meas {Ω : Type*} [MeasurableSpace Ω] (p q r : Ω→Ω→Prop) (c : Fin 4)
    (hp : MeasurableSet {x : Ω×Ω | p x.1 x.2}) (hq : MeasurableSet {x : Ω×Ω | q x.1 x.2})
    (hr : MeasurableSet {x : Ω×Ω | r x.1 x.2}) :
    MeasurableSet {x : Fin 4→Ω | p (x 0) (x 1) ∧ q (x 0) (x 2) ∧ r (x c) (x 3)} := by
  have m01 : Measurable (fun x : Fin 4→Ω=>(x 0,x 1)) := (measurable_pi_apply (0:Fin 4)).prodMk (measurable_pi_apply 1)
  have m02 : Measurable (fun x : Fin 4→Ω=>(x 0,x 2)) := (measurable_pi_apply (0:Fin 4)).prodMk (measurable_pi_apply 2)
  have mc3 : Measurable (fun x : Fin 4→Ω=>(x c,x 3)) := (measurable_pi_apply c).prodMk (measurable_pi_apply 3)
  exact (hp.preimage m01).inter ((hq.preimage m02).inter (hr.preimage mc3))

set_option maxHeartbeats 750000 in
/-- The sharp tree product of one coarse fine precursor, one
derivative encounter and one near-past encounter. -/
theorem w1_near_tree_mass (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s a b y u v w : ℝ) (c : Fin 4),
      N₀≤N→F.Setup s P Bs T pad Cf cf N→(c=0∨c=2)→
      F.α≤a→a≤b→b≤F.α+scTau N→0<y→0<u→y≤scTau N*u→0<v→0<w→v≤(b-a)*w→
      MeasurableSet {x : Fin 4→Phase | w1NearTree F N s a b y u v w c x} ∧
      (Measure.pi fun _ : Fin 4=>RepulsiveChaos.markLaw F.E.f s) {x | w1NearTree F N s a b y u v w c x}≤
      ENNReal.ofReal (C*logScale N^2*(scTau N*scRf N^2)*
        (scTau N*y^2*(u*min 1 (u^3)))*((b-a)*v^2*(w*min 1 (w^3)))) := by
  obtain ⟨D,hD,N₁,hf⟩ := mkt_fibre P hP Bs T pad Cf cf
  obtain ⟨N₂,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₃,h20⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨3200*D^3,by positivity,N₁+N₂+N₃,?_⟩
  intro F N s a b y u v w c hN hF hc ha hab hb hy hu hyu hv hw hvw
  have hτpad := (hpad F N s (by omega) hF).1
  have hL := mid_logScale_one_le N hF.two
  have hτ : 0<scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hW : ∀ t∈Icc F.α (F.α+scTau N),t∈paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [hF.ok.start,hF.env.data.pad_pos,ht.1],by linarith [hF.ok.order,hF.ok.stop,hF.env.data.pad_pos,hτpad,ht.2]⟩
  have hs : s∈paddedWindow F.E.T pad := hW _ ⟨hF.mem.1,by linarith [hF.mem.2,hF.ok.length]⟩
  have habW : Icc a b⊆paddedWindow F.E.T pad := fun t ht=>hW t ⟨ha.trans ht.1,ht.2.trans hb⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := (dns_markLaw_facts hF.env.data.toDensData s hs).1
  let p := w1NearPast F s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2)
  let q := w1NearPast F s F.α (F.α+scTau N) y u
  let r := w1NearPast F s a b v w
  have hp : MeasurableSet {x : Phase×Phase | p x.1 x.2} := mkt_visit_meas hF.env.flow hs _ _ _ _ hW
  have hq : MeasurableSet {x : Phase×Phase | q x.1 x.2} := mkt_visit_meas hF.env.flow hs _ _ y u hW
  have hr : MeasurableSet {x : Phase×Phase | r x.1 x.2} := mkt_visit_meas hF.env.flow hs a b v w habW
  constructor
  · change MeasurableSet {x : Fin 4→Phase | p (x 0) (x 1) ∧ q (x 0) (x 2) ∧ r (x c) (x 3)}
    exact w1_near_tree_meas p q r c hp hq hr
  let D₁ := D*(scTau N)*(20*scRf N)^2*(8*logScale N^2)
  let D₂ := D*(scTau N)*y^2*(u*min 1 (u^3))
  let D₃ := D*(b-a)*v^2*(w*min 1 (w^3))
  have h18 : 1≤8*logScale N^2 := by nlinarith [sq_nonneg (logScale N-1)]
  have h₁ (x : Phase) : RepulsiveChaos.markLaw F.E.f s {z | p x z}≤ENNReal.ofReal D₁ := by
    have h20R := h20 N (by omega)
    have h20R' : 20*scRf N≤((F.α+scTau N)-F.α)*(8*logScale N^2) := by
      rw [add_sub_cancel_left]
      exact h20R.trans (le_mul_of_one_le_right hτ.le h18)
    have H := hf F N s F.α (F.α+scTau N) (20*scRf N) (8*logScale N^2) x
      (by omega) hF le_rfl (by linarith) le_rfl (by positivity) (by positivity) h20R'
    have hmin : min 1 ((8*logScale N^2)^3)=1 := min_eq_left (one_le_pow₀ h18)
    rw [add_sub_cancel_left,hmin,mul_one] at H
    exact H
  have h₂ (x : Phase) : RepulsiveChaos.markLaw F.E.f s {z | q x z}≤ENNReal.ofReal D₂ := by
    have H := hf F N s F.α (F.α+scTau N) y u x (by omega) hF le_rfl (by linarith) le_rfl hy hu (by simpa only [add_sub_cancel_left] using hyu)
    rw [add_sub_cancel_left] at H
    exact H
  have h₃ (x : Phase) : RepulsiveChaos.markLaw F.E.f s {z | r x z}≤ENNReal.ofReal D₃ :=
    hf F N s a b v w x (by omega) hF ha hab hb hv hw hvw
  have H := mkt_fubini_four (RepulsiveChaos.markLaw F.E.f s) p q r
    (ENNReal.ofReal D₁) (ENNReal.ofReal D₂) (ENNReal.ofReal D₃) hp hq hr h₁ h₂ h₃ c hc
  refine H.trans_eq ?_
  have hD₁ : 0≤D₁ := by unfold D₁; positivity
  have hD₂ : 0≤D₂ := by unfold D₂; positivity
  rw [mkt_ofReal_mul3 hD₁ hD₂]
  congr 1
  unfold D₁ D₂ D₃
  ring

end ChaosF.Proofs
