module
public import RepulsiveChaos.Step.Rest.ExteriorSquareTransfer
public import RepulsiveChaos.Step.Rest.TotalError
public import RepulsiveChaos.Step.Rest.RingRowPacking
public import RepulsiveChaos.Step.Rest.ComparisonAssembly

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 1200000 in
/-- SC4 exact short-step comparison. The initial geometry constants are
fixed first; SC2/SC3 produce premise bounds from that geometry. Only then
enlarge the geometry constants for the already checked deterministic CP10.
No circular choice of constants and no extra deletion after geometry. -/
theorem short_step_comparison_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K ∧
            ∀ back : Bool,
              (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
                C*logScale N^K*spacingD N ∧
              stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  by_cases hCd : 0<Cdata
  swap
  · exact ⟨⟨1,1,1⟩,by norm_num [StepTuning.Valid],fun B hB mesh => ⟨1,1,by norm_num,by norm_num,0,0,fun f hf => (hCd hf.C_pos).elim⟩⟩
  have hσ1 : σ<1 := by linarith
  obtain ⟨tuning,ht,hGeo⟩ := geometric_step_tests_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨tuning,ht,?_⟩
  intro B hB meshPower
  obtain ⟨Cg,cg,hCg,hcg,Kg,Ng,hG⟩ := hGeo B hB meshPower
  obtain ⟨Ce,ce,hCe,hce,Ke,Ne,hE⟩ := exterior_rows_test δ σ T pad Cdata cdata χ hχ tuning ht hδ hδ' hσ hσ' B hB meshPower
  obtain ⟨Cm,cm,hCm,hcm,Nm,hM⟩ := max_speed_bound δ σ T pad Cdata cdata hδ hδ' hσ hσ' B hB
  let Cbase := max Cg Ce
  let Kbase := max Kg Ke
  have hCbase : 0<Cbase := hCg.trans_le (le_max_left _ _)
  obtain ⟨Ct,hCt,Kt,Nt,hTotal⟩ := total_error_bound_of_geometry δ σ T pad Cdata cdata Cbase Cm Kbase χ hχ
    hδ hδ' hσ hσ' hCbase hCm.le hCd.le
  obtain ⟨Cr,hCr,Kr,Nr,hRing⟩ := ring_row_packing δ σ T pad Cdata cdata Cbase Kbase χ hχ tuning ht
    hδ hδ' hσ hσ' hCbase
  let Cgeom := max Cbase (max Ct Cr)
  let Kgeom := max Kbase (max Kt Kr)
  have hCg' : 0<Cgeom := hCbase.trans_le (le_max_left _ _)
  obtain ⟨Cc,hCc,Kc,Nc,hComp⟩ := comparison_from_prices_assembly δ σ T pad Cdata cdata Cgeom Kgeom χ hχ
    hδ hδ' hσ hσ' hCg' tuning ht
  let C := max (max Cgeom Cc) (Cg+Ce+Cm)
  let K := max Kgeom Kc
  let c := min (min cg ce) cm
  let N₀ := max (max Ng Ne) (max (max Nm Nt) (max Nr Nc))
  have hC : 0<C := hCg'.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hc : 0<c := lt_min (lt_min hcg hce) hcm
  refine ⟨C,c,hC,hc,K,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNg : Ng≤N := by unfold N₀ at hN;omega
  have hNe : Ne≤N := by unfold N₀ at hN;omega
  have hNm : Nm≤N := by unfold N₀ at hN;omega
  have hNt : Nt≤N := by unfold N₀ at hN;omega
  have hNr : Nr≤N := by unfold N₀ at hN;omega
  have hNc : Nc≤N := by unfold N₀ at hN;omega
  obtain ⟨gG,hgG,hgSub,hGeometry⟩ := hG f hf φ hφ N hNg hN2 steps hcard hdata
  obtain ⟨gE,hgE,hgEsub,hExterior⟩ := hE f hf φ hφ N hNe hN2 steps hcard hdata
  obtain ⟨gM,hgM,hgMsub,hSpeed⟩ := hM f hf N hNm hN2
  have hp : 0≤likelihoodScale δ N := by unfold likelihoodScale;positivity
  have hGood := sampleGood_inter_sum δ _ _ _ _ _ _ _ hp (by positivity) hCm.le
    (sampleGood_inter_sum δ _ _ _ _ _ _ _ hp hCg.le hCe.le hgG hgE) hgM
  let G := (gG∩gE)∩gM
  refine ⟨G,⟨hGood.1,hGood.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))⟩,
    fun Z hZ => hgMsub hZ.2,?_⟩
  intro Z hZ ab hab hstop s
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  have hs : s.Valid T pad Cdata cdata := ⟨hN2,hδ,hδ',hσ,hσ',ht,hf,hφ,hgMsub hZ.2,ha,hb,hlen⟩
  obtain ⟨S,hGeom⟩ := hGeometry Z hZ.1.1 ab hab hstop
  have hL : 1≤logScale N := step_logScale_one_le hN2
  have hL0 : 0≤logScale N := by linarith
  have hD : 0<spacingD N := spacingD_pos (by omega)
  have hn : (0:ℝ)≤N := by positivity
  have hBase : GeometricStepOutput s S Cbase Kbase :=
    geometric_output_mono hN2 s S (le_max_left _ _) (le_max_left _ _) hCg.le hGeom
  have hExtBase (back : Bool) (Y : ℝ → Config N) (hY : Y∈({physical s,refStep s back}:Set (ℝ → Config N))) :
      (∫ t in Icc s.a s.b,∑ i,‖exteriorStepRow χ δ σ (stepSide tuning N) f t (Y t) Finset.univ i‖^2)≤
        Cbase*logScale N^Kbase*N*(spacingD N)^3 := by
    refine (hExterior Z hZ.1.2 ab hab hstop back Y hY).trans ?_
    have hC : Ce≤Cbase := le_max_right _ _
    have hK : Ke≤Kbase := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC (pow_le_pow_right₀ hL hK) (by positivity) hCbase.le) hn) (by positivity)
  have hMax (t : ℝ) (ht : t∈Icc s.a s.b) (i : Fin N) :
      ‖(physical s t i).2‖≤Cm*likelihoodScale δ N :=
    hSpeed Z hZ.2 t ⟨ha.1.trans ht.1,ht.2.trans hstop⟩ i
  have hTotal' := hTotal N hNt s hs rfl rfl S hBase hMax (hExtBase false (physical s) (by simp))
  have hRing' := hRing N hNr s hs rfl rfl rfl S hBase
  have hGeom' : GeometricStepOutput s S Cgeom Kgeom :=
    geometric_output_mono hN2 s S (le_max_left _ _) (le_max_left _ _) hCbase.le hBase
  have hExt' (back : Bool) (Y : ℝ → Config N) (hY : Y∈({physical s,refStep s back}:Set (ℝ → Config N))) :
      (∫ t in Icc s.a s.b,∑ i,‖exteriorStepRow χ δ σ (stepSide tuning N) f t (Y t) Finset.univ i‖^2)≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3 := by
    refine (hExtBase back Y hY).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hL (le_max_left _ _)) (by positivity) hCg'.le) hn) (by positivity)
  have hTotal'' (back : Bool) : (∑ i,maxStepError s back i)≤Cgeom*logScale N^Kgeom/spacingD N := by
    refine (hTotal' back).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul ((le_max_left Ct Cr).trans (le_max_right _ _))
      (pow_le_pow_right₀ hL ((le_max_left Kt Kr).trans (le_max_right _ _))) (by positivity) hCg'.le) hD.le
  have hRing'' (back : Bool) (t : ℝ) (ht : t∈Icc s.a s.b) (i : Fin N) (hi : i∈S) :
      (∑ j∈S.filter (fun j=>j≠i),charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
        ((refStep s back t i).1-(refStep s back t j).1)-
        radialForce χ (coreForce (coreRadius δ N) σ) (stepSide tuning N/4)
        ((refStep s back t i).1-(refStep s back t j).1)‖)≤Cgeom*logScale N^Kgeom*radiusR δ N := by
    refine (hRing' back t ht i hi).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right Ct Cr).trans (le_max_right _ _))
      (pow_le_pow_right₀ hL ((le_max_right Kt Kr).trans (le_max_right _ _))) (by positivity) hCg'.le) (by unfold radiusR;positivity)
  have hfinal := hComp N hNc s hs rfl rfl rfl S hGeom' hExt' hTotal'' hRing''
  have hCgeom : Cgeom≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hCc' : Cc≤C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨S,geometric_output_mono hN2 s S hCgeom (le_max_left _ _) hCg'.le hGeom',?_⟩
  intro back
  obtain ⟨h₁,h₂⟩ := hfinal back
  have hcoef := mul_le_mul hCc' (pow_le_pow_right₀ hL (le_max_right Kgeom Kc)) (by positivity) hC.le
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hcoef hD.le),
    h₂.trans (mul_le_mul_of_nonneg_right hcoef (by unfold radiusR;positivity))⟩

end RepulsiveChaos.StepRest
