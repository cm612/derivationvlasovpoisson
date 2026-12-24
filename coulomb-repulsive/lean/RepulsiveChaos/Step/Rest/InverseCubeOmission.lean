module
public import RepulsiveChaos.Step.Rest.RowOmissionSelect
public import RepulsiveChaos.Step.Rest.ReferenceStepTransfer

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT4 in the chief-approved dependency order: the retained list already
has the size/speed/displacement geometry, but no inverse-cube row bounds.
The event is uniform over all such lists and both reference launches. -/
theorem inverse_cube_row_omission_pregeometry (δ σ T pad Cd cd Cgeom : ℝ) (Kgeom : ℕ)
    (tuning : StepTuning) (htuning : tuning.Valid) (hgeom : 0<Cgeom)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (B : ℝ) (hB : 0<B) (meshPower : ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∃ K N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ steps : Finset (ℝ × ℝ), steps.card≤N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z∈G,∀ ab∈steps,ab.2≤stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
          ∃ R : Finset (Fin N), (R.card:ℝ)≤3*likelihoodScale δ N ∧
            ∀ i∈S, i∉R →
              (∀ back : Bool, IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
                (∫ t in Icc s.a s.b,inverseCubeRow s (refStep s back) t i)≤C*spacingD N*logScale N^K) ∧
              (IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
                (∫ t in Icc s.a s.b,inverseCubeRow s (physical s) t i)≤C*spacingD N*logScale N^K) := by
  let conf := B+4
  have hconf : 0<conf := by dsimp [conf];positivity
  have hσ1 : σ<1 := by linarith
  obtain ⟨Ct,hCt,Kt,Nt,hTest⟩ := inverse_cube_product_test δ T pad Cd cd tuning.c₀ conf
    hδ hδ' htuning.1 htuning.2.1 hconf
  obtain ⟨Cp,hCp,Kp,Np,hPack⟩ := column_packing_pregeometry δ T pad Cd cd Cgeom Kgeom
    hδ hδ' hgeom tuning htuning
  obtain ⟨Cr,cr,hCr,hcr,Nr,hTr⟩ := transferred_tests δ σ T pad Cd cd B conf 0 hδ hδ' hσ hσ1 hB
    (by dsimp [conf];linarith)
  obtain ⟨Nref,hRef⟩ := reference_step_bad_time_transfer δ σ T pad Cd cd B hδ hδ' hσ hσ1 hB tuning htuning meshPower
  obtain ⟨Na,hNa⟩ := stop_grid_absorb δ hδ' 3
  let κ := 1/tuning.c₀^3
  have hκ : 0<κ := by unfold κ;exact one_div_pos.mpr (pow_pos htuning.1 3)
  let C := max (Cr+2) (2*(1+κ*Ct+Ct*Cp+κ))
  let c := min cr 1
  have hc : 0<c := lt_min hcr zero_lt_one
  refine ⟨C,c,by unfold C; exact (show 0<Cr+2 by linarith).trans_le (le_max_left _ _),hc,Kt+Kp,
    max Nt (max Np (max Nr (max Nref Na))),?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNt : Nt≤N := (le_max_left _ _).trans hN
  have hNp : Np≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNr : Nr≤N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNref : Nref≤N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNa' : Na≤N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let d := stepSide tuning N
  let p := likelihoodScale δ N
  let Bad : Set (Config N) := {Z | ¬InverseCubeGood δ d Ct Kt Z}
  let A : Set (ℝ × Config N) := univ ×ˢ Bad
  have hBm : MeasurableSet Bad := (inverseCubeGood_measurable δ d Ct Kt).compl
  have hAm : MeasurableSet A := MeasurableSet.univ.prod hBm
  have hprob (t : ℝ) (ht : t∈Icc 0 T) :
      productLaw f t N Bad≤ENNReal.ofReal (Real.exp (-conf*p)) := hTest f hf N hNt hN2 t ht
  have hprob' (t : ℝ) (ht : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-conf*p)) := by
    have he : {Z : Config N | (t,Z)∈A}=Bad := by ext Z; simp [A]
    rw [he];exact hprob t ht
  obtain ⟨Gphys,hGP,hPhysical⟩ := hTr f hf N hNr hN2 ∅ (by simp) (by simp) A hAm hprob'
  obtain ⟨Gref,hGR,hReference⟩ := hRef f hf φ hφ N hNref hN2 steps hcard hdata Bad hBm hprob
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  have hG : SampleGood δ c C (productLaw f 0 N) (Gphys∩Gref) := by
    refine ⟨hGP.1.inter hGR.1,?_⟩
    rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hGP.2 hGR.2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity : 0≤Cr*Real.exp (-cr*p)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : Real.exp (-cr*p)≤Real.exp (-c*p) := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right (min_le_left cr 1) (by linarith : 0≤p);linarith)
    have h₂ : Real.exp (-1*p)≤Real.exp (-c*p) := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_right (min_le_right cr 1) (by linarith : 0≤p);linarith)
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hCr.le) (mul_le_mul_of_nonneg_left h₂ (by norm_num))).trans
      (by nlinarith [mul_le_mul_of_nonneg_right (le_max_left (Cr+2) (2*(1+κ*Ct+Ct*Cp+κ))) (Real.exp_pos (-c*p)).le])
  refine ⟨(Gphys∩Gref)∩goodInitial δ σ,sampleGood_inter_goodInitial hN1 hσ hσ1 hf hG,inter_subset_right,?_⟩
  intro Z hZ ab hab hstop
  let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  have hs : s.Valid T pad Cd cd := ⟨hN2,hδ,hδ',hσ,hσ',htuning,hf,hφ,hZ.2,ha,hb,hlen⟩
  have hd : 0<d := mul_pos htuning.1 (spacingD_pos (by omega))
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hlen' : s.b-s.a≤spacingD N := hlen.trans (by
    unfold stepLength stepSide
    exact (mul_le_mul_of_nonneg_right htuning.2.2.2.1 (mul_nonneg htuning.1.le hD.le)).trans
      (by simpa using mul_le_mul_of_nonneg_right htuning.2.1 hD.le))
  have hpoly : (N:ℝ)^2*Real.exp (-p)≤spacingD N := by
    have hh := hNa N hNa'
    have h1 : (N:ℝ)^2*Real.exp (-p)≤(N:ℝ)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hn).mpr
      simpa [one_div,mul_assoc,mul_comm,mul_left_comm,pow_succ] using hh
    refine h1.trans ?_
    unfold spacingD
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  have hκeq : charge N/d^3=κ := by
    have hqd : charge N=(spacingD N)^3 := by unfold charge spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
    unfold d stepSide κ
    rw [hqd,mul_pow]
    field_simp [hD.ne',htuning.1.ne']
  change ∀ S : Finset (Fin N),SmallStepPreGeometry s S Cgeom Kgeom → _
  intro S hS
  have hpack := hPack N hNp s hs rfl rfl S hS
  have hphys : volume {t∈Icc s.a s.b | ¬InverseCubeGood δ d Ct Kt (physical s t)}≤ENNReal.ofReal (Real.exp (-p)) := by
    refine (measure_mono (fun t ht => ?_)).trans (hPhysical Z hZ.1.1).2
    exact ⟨⟨ha.1.trans ht.1.1,ht.1.2.trans hstop⟩,mem_univ _,ht.2⟩
  have hRef' (back : Bool) : volume {t∈Icc s.a s.b | ¬InverseCubeGood δ d Ct Kt (refStep s back t)}≤ENNReal.ofReal (Real.exp (-p)) :=
    hReference Z hZ.1.2 ab hab hstop back
  have hSelect (back : Bool) (Y : ℝ → Config N) (hY : Y∈({physical s,refStep s back}:Set (ℝ → Config N)))
      (hcont : ContinuousOn Y (Icc s.a s.b))
      (hbad : volume {t∈Icc s.a s.b | ¬InverseCubeGood δ d Ct Kt (Y t)}≤ENNReal.ofReal (Real.exp (-p))) :=
    row_omission_select s Y hcont hb.1 hlen' hd S Ct Cp κ Kt Kp hCt hCp hκ hκeq
      (fun t ht j => hpack back Y hY j t ht) hbad hN2 hp hpoly
  obtain ⟨Rp,hRp,hP⟩ := hSelect false (physical s) (by simp)
    (particleFlow_cont_all δ σ Z).continuousOn hphys
  obtain ⟨Rf0,hRf0,hF0⟩ := hSelect false (refStep s false) (by simp)
    (continuousOn_pi.mpr fun i => refStep_continuousOn s hf.pad_pos hφ.1 ha hb false i) (hRef' false)
  obtain ⟨Rf1,hRf1,hF1⟩ := hSelect true (refStep s true) (by simp)
    (continuousOn_pi.mpr fun i => refStep_continuousOn s hf.pad_pos hφ.1 ha hb true i) (hRef' true)
  refine ⟨Rp∪Rf0∪Rf1,?_,?_⟩
  · have h := Finset.card_union_le (Rp∪Rf0) Rf1
    have h' := Finset.card_union_le Rp Rf0
    have h₁ : ((Rp∪Rf0∪Rf1).card:ℝ)≤Rp.card+Rf0.card+Rf1.card := by exact_mod_cast h.trans (Nat.add_le_add_right h' _)
    linarith
  · intro i hi hnot
    have hiP : i∉Rp := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hi0 : i∉Rf0 := fun h => hnot (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hi1 : i∉Rf1 := fun h => hnot (Finset.mem_union_right _ h)
    have hC' : 2*(1+κ*Ct+Ct*Cp+κ)≤C := le_max_right _ _
    have hmono : 2*(1+κ*Ct+Ct*Cp+κ)*spacingD N*logScale N^(Kt+Kp)≤C*spacingD N*logScale N^(Kt+Kp) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hD.le) (pow_nonneg (by linarith [step_logScale_one_le hN2]) _)
    refine ⟨?_,(hP i hi hiP).1,(hP i hi hiP).2.trans hmono⟩
    intro back
    cases back
    · exact ⟨(hF0 i hi hi0).1,(hF0 i hi hi0).2.trans hmono⟩
    · exact ⟨(hF1 i hi hi1).1,(hF1 i hi hi1).2.trans hmono⟩

end RepulsiveChaos.StepRest
