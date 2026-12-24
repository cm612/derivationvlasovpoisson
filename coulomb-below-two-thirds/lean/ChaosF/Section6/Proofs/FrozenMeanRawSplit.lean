module
public import ChaosF.Section6.Proofs.FrozenMeanPositionSplit
public import ChaosF.Section6.Proofs.PairCapGeometry
public import ChaosF.Section5.Proofs.FieldIntegralJets

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs

/-- The unguarded physical position has the split form to which the
row-weighted estimates apply. This holds even on the whole radius-three
extension used for the density argument. -/
theorem frozen_actual_split {F : Pred} {N n : ℕ} (s t : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t∈Icc s F.θ) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenRawArray Zh M ξ Q ω e x
    let Z₀ := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0))))
    let X := frozenLeftPath F (N:=N) s (Zh i)
    let Y := fun k u => (F.path s Z₀ k u).1
    (F.path s Z i t+F.corr s Z i j t).1 =
      X t x + charge N • (∑ k ∈ (Finset.univ.erase i).erase j,
        ∫ u in Ioc s t, (t-u) • F.KR (X u x-Y k u)) -
        ∫ u in Ioc s t, (t-u) • E F.E.f u (X u x) := by
  dsimp only
  let i := (M e).1
  let j := (M e).2
  let Z := frozenRawArray Zh M ξ Q ω e x
  let Z₀ := shift Zh (freeze M Q e (glue M ξ (Function.update ω e (0,0))))
  let X := frozenLeftPath F (N:=N) s (Zh i)
  let Y := fun k u => (F.path s Z₀ k u).1
  let S := (Finset.univ.erase i).erase j
  rw [frozen_actual_model F s t Zh M ξ Q ω e x]
  have hsw : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],
      by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hW : Icc s t⊆paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1,hu.1],
      by linarith [h.env.data.pad_pos,h.ok.stop,ht.2,hu.2]⟩
  have hc (z : Phase) : ContinuousOn (fun u => (F.E.φ u s z).1) (Icc s t) :=
    (show ContinuousOn (fun u => F.E.φ u s z) (Icc s t) from fun u hu =>
      (h.env.flow.deriv s hsw u (hW hu) z).continuousAt.continuousWithinAt).fst
  have hX : ContinuousOn (fun u => X u x) (Icc s t) :=
    hc ((Zh i).1-scRf N • x,(Zh i).2)
  have hK (k : Fin N) (_ : k∈S) :
      IntegrableOn (fun u => (t-u) • F.KR (X u x-Y k u)) (Ioc s t) :=
    (((continuousOn_const.sub continuousOn_id).smul
      (h.ok.trunc.smooth.continuous.comp_continuousOn (hX.sub (hc (Z₀ k))))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨hEf,_,_⟩ := clampedField_jets h.env.data
  have hEc : ContinuousOn (fun u => E F.E.f u (X u x)) (Icc s t) := by
    apply (hEf.first.joint.comp_continuousOn (continuousOn_id.prodMk hX)).congr
    intro u hu
    change E F.E.f u (X u x) = clampedField F.E.T pad F.E.f u (X u x)
    unfold clampedField
    rw [fieldClamp_eq (show u∈Icc (-pad/2) (F.E.T+pad/2) from
      ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1,hu.1],
        by linarith [h.env.data.pad_pos,h.ok.stop,ht.2,hu.2]⟩)]
  have hE : IntegrableOn (fun u => (t-u) • E F.E.f u (X u x)) (Ioc s t) :=
    (((continuousOn_const.sub continuousOn_id).smul hEc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact frozen_position_model_split S (charge N) s t ht.1 F.KR X (fun u x => E F.E.f u (X u x)) Y x hK hE

end ChaosF.S6
