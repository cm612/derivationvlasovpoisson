module
public import ThermalChaos.Stop.Time.Basic
public import ThermalChaos.Infra.Flow.Events

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem stop_attain_of (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g→ℝ)
    (M A : ℝ) {N : ℕ} (Z : Config g N)
    (hZ : InitGood g a ρ M Z) (hf : stopTime g s a ρ M A Z≠⊤)
    (hclosed : ∀ T : ℝ, survives g s T Z →
      IsClosed {t : Icc (0:ℝ) T | StopEvent g s a ρ M A t.val (liveFlow g s t.val Z)}) :
    ∃ t : ℝ, 0≤t ∧ stopTime g s a ρ M A Z=ENNReal.ofReal t ∧ survives g s t Z ∧
      StopEvent g s a ρ M A t (liveFlow g s t Z) := by
  classical
  let S := {r : ℝ≥0∞ | ∃ t : ℝ,0≤t ∧ r=ENNReal.ofReal t ∧ survives g s t Z ∧ StopEvent g s a ρ M A t (liveFlow g s t Z)}
  have he : stopTime g s a ρ M A Z=sInf S := by unfold stopTime;rw [if_pos hZ]
  have hlt : sInf S<⊤ := by rw [←he];exact lt_top_iff_ne_top.mpr hf
  obtain ⟨r,⟨T,hT,rfl,hTS,hTE⟩,hr⟩ := sInf_lt_iff.mp hlt
  let U := Icc (0:ℝ) T
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let K := {t : U | StopEvent g s a ρ M A t.val (liveFlow g s t.val Z)}
  have hK : IsCompact K := (hclosed T hTS).isCompact
  have hKn : K.Nonempty := ⟨⟨T,⟨hT,le_rfl⟩⟩,hTE⟩
  obtain ⟨t,htK,htmin⟩ := hK.exists_isMinOn hKn continuous_subtype_val.continuousOn
  have ht := t.property
  have htS := FlowProofs.fe_survives_mono g s T t.val Z hTS ht
  have hmem : ENNReal.ofReal t.val ∈ S := ⟨t.val,ht.1,rfl,htS,htK⟩
  have hmin : IsLeast S (ENNReal.ofReal t.val) := by
    refine ⟨hmem,?_⟩
    rintro _ ⟨u,hu,rfl,huS,huE⟩
    apply ENNReal.ofReal_le_ofReal
    by_cases huT : u≤T
    · exact htmin (show (⟨u,⟨hu,huT⟩⟩ : U)∈K from huE)
    · exact ht.2.trans (le_of_not_ge huT)
  exact ⟨t.val,ht.1,he.trans (le_antisymm (sInf_le hmem) (le_sInf hmin.2)),htS,htK⟩

theorem stop_init_no_event (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g→ℝ)
    (M A : ℝ) {N : ℕ} (hN : 2≤N) (hM : 0<M) (Z : Config g N) (hZ : InitGood g a ρ M Z) :
    ¬StopEvent g s a ρ M A 0 Z := by
  intro h
  have hq : 0<q N := by unfold q;positivity
  have hq1 : q N≤1 := by unfold q;exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1≤N))
  rcases h with h|h|h|h|h
  · have h' := hZ.2.1
    simp [Kfun] at h
    linarith
  · linarith [hZ.2.2.1]
  · obtain ⟨i,j,k,l,hij,hkl,_,hij',_⟩ := h
    linarith [hZ.2.2.2 i j hij.ne]
  · obtain ⟨i,j,hij,he⟩ := h
    have hd := hZ.2.2.2 i j hij
    have hd0 : 0<pairDist g (configPos Z) i j := by linarith
    have hb : q N / pairDist g (configPos Z) i j < 1/4 := (div_lt_iff₀ hd0).mpr (by linarith)
    cases s <;> simp [relEnergy,Sign.val] at he <;> nlinarith [sq_nonneg ‖(Z i).2-(Z j).2‖,div_nonneg hq.le hd0.le,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hd0.le]
  · obtain ⟨i,j,hij,hd⟩ := h
    have hq2 : (q N)^2≤q N := by nlinarith
    linarith [hZ.2.2.2 i j hij]

theorem stop_pos_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ) (ρ : Position g→ℝ)
    (M A : ℝ) {N : ℕ} (hN : 2≤N) (hM : 0<M) (Z : Config g N)
    (hZ : InitGood g a ρ M Z)
    (hclosed : ∀ T : ℝ, survives g s T Z →
      IsClosed {t : Icc (0:ℝ) T | StopEvent g s a ρ M A t.val (liveFlow g s t.val Z)}) :
    0<stopTime g s a ρ M A Z := by
  by_contra! h
  have h0 : stopTime g s a ρ M A Z=0 := le_antisymm h zero_le
  obtain ⟨t,ht,he,hs,hE⟩ := stop_attain_of g s a ρ M A Z hZ (by rw [h0];simp) hclosed
  have ht0 : t=0 := by
    have hh : ENNReal.ofReal t=0 := he.symm.trans h0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hh) ht
  subst t
  obtain ⟨_,S,hS,γ,hγ⟩ := hs
  have hflow : liveFlow g s 0 Z=Z := by
    change FlowProofs.projectConfig g (liveLift g s 0 Z)=Z
    rw [FlowProofs.liveLift_eq_liftFlow,
      FlowProofs.fb_liftFlow_eq g hg s (FlowProofs.liftConfig g Z) S γ hγ 0 ⟨le_rfl,hS.le⟩ ⟨le_rfl,S,hS,γ,hγ⟩,
      hγ.2.1]
    exact FlowProofs.fd_project_lift g Z
  rw [hflow] at hE
  exact stop_init_no_event g s a ρ M A hN hM Z hZ hE

end ThermalChaos.StopProofs
