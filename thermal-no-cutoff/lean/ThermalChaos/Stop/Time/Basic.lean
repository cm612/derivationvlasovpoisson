module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Flow.Assembly

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem stop_init_distinct (g : Geometry) (a M : ℝ) (ρ : Position g→ℝ) {N : ℕ}
    (hN : 2≤N) (Z : Config g N) (hZ : InitGood g a ρ M Z) :
    distinct g (FlowProofs.liftConfig g Z) := by
  intro i j hij hc
  obtain ⟨_,_,_,_,_,_,_,hz,_,_⟩ := GreenProofs.geometry_facts_proof
  have hzero := ((hz g (Z i).1.val (Z j).1.val).2.2).mpr hc
  have h := hZ.2.2.2 i j hij
  change 4*q N < distance g (Z i).1.val (Z j).1.val at h
  rw [hzero] at h
  have hq : 0<q N := by unfold q;positivity
  linarith

theorem stop_le_of_event (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g→ℝ)
    (M A : ℝ) {N : ℕ} (Z : Config g N) (t : ℝ) (ht : 0≤t)
    (hs : survives g s t Z) (he : StopEvent g s a ρ M A t (liveFlow g s t Z)) :
    stopTime g s a ρ M A Z ≤ ENNReal.ofReal t := by
  classical
  unfold stopTime
  split
  · exact sInf_le ⟨t,ht,rfl,hs,he⟩
  · exact zero_le

theorem stop_lt_lifetime_finite (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g→ℝ) (M A : ℝ) (N : ℕ) (hN : 2≤N) (Z : Config g N)
    (hZ : InitGood g a ρ M Z) (hf : lifetime g s Z < ⊤) :
    stopTime g s a ρ M A Z < lifetime g s Z := by
  have hq : 0<q N := by unfold q;positivity
  obtain ⟨t,ht,i,j,hij,hd⟩ := FlowProofs.finite_lifetime_close_proof g hg s N hN Z
    (stop_init_distinct g a M ρ hN Z hZ) hf ((q N)^2) (by positivity)
  have hD : CloseReach g (configPos (liveFlow g s t Z)) := by
    refine ⟨i,j,hij,?_⟩
    change distance g (wrap g (liveLift g s t Z i).1).val (wrap g (liveLift g s t Z j).1).val≤(q N)^2
    rw [GreenProofs.gf_periodic]
    exact hd.le
  have hstop := stop_le_of_event g s a ρ M A Z t ht.1 ht
    (Or.inr (Or.inr (Or.inr (Or.inr hD))))
  exact hstop.trans_lt ((FlowProofs.fb_survives_iff g s Z t ht.1).mp ht)

theorem stop_le_lifetime (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g→ℝ) (M A : ℝ) (N : ℕ) (hN : 2≤N) (Z : Config g N) :
    stopTime g s a ρ M A Z ≤ lifetime g s Z := by
  classical
  by_cases hZ : InitGood g a ρ M Z
  · by_cases hf : lifetime g s Z<⊤
    · exact (stop_lt_lifetime_finite g hg s a ρ M A N hN Z hZ hf).le
    · rw [top_unique (le_of_not_gt hf)]
      exact le_top
  · unfold stopTime
    rw [if_neg hZ]
    exact zero_le

theorem stop_mono (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g→ℝ)
    (A M M' : ℝ) {N : ℕ} (hMM : M≤M') (Z : Config g N) :
    stopTime g s a ρ M A Z≤stopTime g s a ρ M' A Z := by
  classical
  by_cases hZ : InitGood g a ρ M Z
  · have hZ' : InitGood g a ρ M' Z :=
      ⟨hZ.1.trans hMM,hZ.2.1.trans hMM,hZ.2.2⟩
    unfold stopTime
    rw [if_pos hZ,if_pos hZ']
    apply sInf_le_sInf
    rintro r ⟨t,ht,rfl,hs,he⟩
    refine ⟨t,ht,rfl,hs,?_⟩
    rcases he with h|h
    · exact Or.inl ((by unfold Kfun; gcongr : Kfun M A t≤Kfun M' A t).trans h)
    · exact Or.inr h
  · unfold stopTime
    rw [if_neg hZ]
    exact zero_le

end ThermalChaos.StopProofs
