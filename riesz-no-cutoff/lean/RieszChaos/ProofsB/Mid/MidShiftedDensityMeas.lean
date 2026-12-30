module
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
public import RieszChaos.ProofsB.Mid.MidPairPartialMeas
public import RieszChaos.ProofsB.IndIntDeriv
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 500000
/-- Measurability of the exact shifted transport density, using
only the true pair kernels and measurable force discrepancy. -/
theorem mid_shifted_density_measurable {N : ℕ} {α s : ℝ} {f : ℝ→Phase→ℝ}
    (p : Phase→Phase→ℝ) (A : Phase→Phase→Pos) (F : Phase→Phase→ℝ) (U R : Phase→Phase→Pos)
    (hp : Continuous (Function.uncurry p)) (hA : Continuous (Function.uncurry A))
    (hF : Measurable (Function.uncurry F)) (hU : Measurable (Function.uncurry U)) (hR : Measurable (Function.uncurry R))
    (hΔ : ∀ i : Fin N,Measurable (fun X : Config N=>rieszAcceleration α X i-rieszField α f s (position (X i))))
    (i j k : Fin N) :
    Measurable (fun X : Config N=>midShiftedResidualDensity α f s p A F U R X i j k) := by
  obtain ⟨hgm,hgtm,hxm⟩ := mid_pair_partial_meas p hp
  obtain ⟨hAim,hAkm,_⟩ := mid_pair_partial_meas A hA
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let gt (i j : Phase) := fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2
  let gx (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
  let ai (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
  let ak (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
  let t (X : Config N) := (N:ℝ)⁻¹•A (X i) (X k)
  let ip (X : Config N) := ((X i).1,(X i).2+t X)
  let Δ (m : Fin N) (X : Config N) := rieszAcceleration α X m-rieszField α f s (position (X m))
  have hAm : Measurable (fun X : Config N=>A (X i) (X k)) := by
    change Measurable (Function.uncurry A ∘ (fun X : Config N=>(X i,X k)))
    exact hA.measurable.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have ht : Measurable t := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hip : Measurable ip := (measurable_pi_apply i).fst.prodMk ((measurable_pi_apply i).snd.add ht)
  have hpair (B : Phase→Phase→ℝ) (hB : Measurable (Function.uncurry B)) :
      Measurable (fun X : Config N=>B (ip X) (X j)-B (X i) (X j)) := by
    have h1 : Measurable (fun X : Config N=>B (ip X) (X j)) := hB.comp (hip.prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>B (X i) (X j)) := by
      change Measurable (Function.uncurry B ∘ (fun X : Config N=>(X i,X j)))
      exact hB.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact h1.sub h2
  have hCLM (B : Phase→Phase→(Pos→L[ℝ]ℝ)) (hB : Measurable (Function.uncurry B)) :
    Measurable (fun X : Config N=>B (ip X) (X j)) ∧
    Measurable (fun X : Config N=>B (ip X) (X j)-B (X i) (X j)) := by
    have h1 : Measurable (fun X : Config N=>B (ip X) (X j)) := hB.comp (hip.prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>B (X i) (X j)) := by
      change Measurable (Function.uncurry B ∘ (fun X : Config N=>(X i,X j)))
      exact hB.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact ⟨h1,h1.sub h2⟩
  have hAi : Measurable (fun X : Config N=>ai (X i) (X k)) := by
    change Measurable ((fun q : Phase×Phase=>ai q.1 q.2) ∘ (fun X : Config N=>(X i,X k)))
    exact hAim.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hDAi : Measurable (fun X : Config N=>ai (X i) (X k) (Δ i X)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hAi.prodMk (hΔ i))
  have hAk : Measurable (fun X : Config N=>ak (X i) (X k)) := by
    change Measurable ((fun q : Phase×Phase=>ak q.1 q.2) ∘ (fun X : Config N=>(X i,X k)))
    exact hAkm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hDAk : Measurable (fun X : Config N=>ak (X i) (X k) (Δ k X)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hAk.prodMk (hΔ k))
  have hUi : Measurable (fun X : Config N=>U (X i) (X k)) := by
    change Measurable (Function.uncurry U ∘ (fun X : Config N=>(X i,X k)))
    exact hU.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hRi : Measurable (fun X : Config N=>R (X i) (X k)) := by
    change Measurable (Function.uncurry R ∘ (fun X : Config N=>(X i,X k)))
    exact hR.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hsp : Measurable (fun X : Config N=>gx (ip X) (X j) (t X)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hCLM gx hxm).1.prodMk ht)
  have hUda : Measurable (fun X : Config N=>g (ip X) (X j) (U (X i) (X k)+(ai (X i) (X k) (Δ i X)+ak (X i) (X k) (Δ k X)))) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hCLM g hgm).1.prodMk (hUi.add (hDAi.add hDAk)))
  have hfirst : Measurable (fun X : Config N=>(g (ip X) (X j)-g (X i) (X j)) (Δ i X-(N:ℝ)⁻¹•R (X i) (X k))) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hCLM g hgm).2.prodMk ((hΔ i).sub ((measurable_const (a:=(N:ℝ)⁻¹)).smul hRi)))
  have hsecond : Measurable (fun X : Config N=>(gt (ip X) (X j)-gt (X i) (X j)) (Δ j X)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hCLM gt hgtm).2.prodMk (hΔ j))
  exact ((((hpair F hF).sub hsp).add (measurable_const.mul hUda)).add hfirst).add hsecond
end RieszChaos.ProofsB
