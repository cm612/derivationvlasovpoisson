module
public import RepulsiveChaos.Step.Rest.InitialSelection
public import RepulsiveChaos.Step.Rest.PreGeometryRemoval
public import RepulsiveChaos.Step.Rest.PriceCoverage
public import RepulsiveChaos.Step.Rest.Monotonicity

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

set_option maxHeartbeats 800000 in
/-- Deterministic GT9 assembly. Every probabilistic input is supplied by a
separate checked test. Constants do not depend on the selected configuration. -/
theorem geometry_selection {N : ℕ} (s : PhysicalStep N) (hN : 2≤N)
    (ht : s.tuning.Valid) (hδ : 0<s.δ) (hδ' : s.δ≤1/100)
    (CL CS C₃ Cgeom Csmall Cdel Cprice Cvir : ℝ) (Kgeom Krow Ksmall Kprice : ℕ)
    (hCL : 0≤CL) (hCS : 0≤CS) (h₃ : 1≤C₃) (hCg : 0<Cgeom) (hCsmall : 0<Csmall)
    (hCdel : 0<Cdel) (hCprice : 0<Cprice) (hCvir : 0<Cvir)
    (hLarge : ((largeLabels s.tuning (physical s) s.a s.b).card:ℝ)≤CL*likelihoodScale s.δ N)
    (hTail : speedTail (C₃*logScale N) (physical s s.a)+speedTail (C₃*logScale N) (physical s s.b)≤CS*likelihoodScale s.δ N)
    (hPre : ∀ S : Finset (Fin N), WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S →
        Disjoint S (largeLabels s.tuning (physical s) s.a s.b) →
        (∀ i∈S,‖(physical s s.a i).2‖≤C₃*logScale N) → SmallStepPreGeometry s S Cgeom Kgeom)
    (Cr : ℝ) (hCr : 0<Cr)
    (hRow : ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
      ∃ R : Finset (Fin N), (R.card:ℝ)≤3*likelihoodScale s.δ N ∧
        ∀ i∈S, i∉R →
          (∀ back : Bool, IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
            (∫ t in Icc s.a s.b,inverseCubeRow s (refStep s back) t i)≤Cr*spacingD N*logScale N^Krow) ∧
          (IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
            (∫ t in Icc s.a s.b,inverseCubeRow s (physical s) t i)≤Cr*spacingD N*logScale N^Krow))
    (hSmall : ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
      (∀ back : Bool,∀ i∈S, IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
        (∫ t in Icc s.a s.b,inverseCubeRow s (refStep s back) t i)≤Cr*spacingD N*logScale N^Krow) →
      (∀ i∈S, IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
        (∫ t in Icc s.a s.b,inverseCubeRow s (physical s) t i)≤Cr*spacingD N*logScale N^Krow) →
        SmallStepGeometry s S Csmall Ksmall)
    (hContact : ∀ S R : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
      (∀ j,j∉S → j∈R) → ∃ S' : Finset (Fin N), S'⊆S ∧
        WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
        (∀ back : Bool,∀ i∈S',∀ j,j≠i → (∃ t∈Icc s.a s.b,pairDist (refStep s back t) i j<stepSide s.tuning N/2) →
          sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) ∧
        ((S.card-S'.card:ℕ):ℝ)≤Cdel*logScale N^5*((R.card:ℝ)+∑ j∈R,(‖(physical s s.a j).2‖+‖(physical s s.b j).2‖)))
    (hPrice : ∀ S : Finset (Fin N), SmallStepPreGeometry s S Cgeom Kgeom →
      ∃ S' : Finset (Fin N), S'⊆S ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
        ((S.card-S'.card:ℕ):ℝ)≤Cprice*logScale N^Kprice*likelihoodScale s.δ N ∧ ∀ back : Bool,EdgePrices s S' back Cprice Kprice)
    (hVir : ∀ i,i∉largeLabels s.tuning (physical s) s.a s.b →
      let J := componentLabels (physical s) s.a s.b (stepSide s.tuning N) i
      (∫ t in Icc s.a s.b,∑ j∈J,∑ k∈J.filter (fun k => j<k),
        physicalPairForce s.δ s.σ (physical s t) j k*(scatterS s.δ N+pairSpeed (physical s t) j k))≤
        Cvir*logScale N^3*((scatterS s.δ N)^2+scatterS s.δ N*spacingD N)) :
    let C₀ := CL+s.tuning.sizeC*CS+3*Cgeom
    let Ccount := C₀+Cdel*(C₀+2*C₃*C₀+CS)+Cprice
    let C := 1+CL+Csmall+Cprice+Cvir+Ccount
    let K := max 7 (max Ksmall Kprice)
    ∃ S : Finset (Fin N), GeometricStepOutput s S C K := by
  intro C₀ Ccount C K
  let L := logScale N
  let p := likelihoodScale s.δ N
  have hL : 1≤L := step_logScale_one_le hN
  have hL0 : 0≤L := by linarith
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hP : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hsize := ht.2.2.2.2
  have h₃0 : 0≤C₃ := by linarith
  have hC₀ : 0≤C₀ := by unfold C₀;positivity
  have hCcount : 0≤Ccount := by unfold Ccount;positivity
  have hCsmall' : Csmall≤C := by unfold C;linarith
  have hCprice' : Cprice≤C := by unfold C;linarith
  have hCvir' : Cvir≤C := by unfold C;linarith
  have hCL' : CL≤C := by unfold C;linarith
  have hCcount' : Ccount≤C := by unfold C;linarith
  obtain ⟨S₁,hwhole₁,hdis₁,hcount₁,hspeed₁⟩ := small_slow_selection s hN ht CL CS C₃ hCL hCS h₃ hLarge hTail
  have hpre₁ := hPre S₁ hwhole₁ hdis₁ (fun i hi => (hspeed₁ i hi).1)
  obtain ⟨Rbad,hRbad,hrow⟩ := hRow S₁ hpre₁
  obtain ⟨S₂,hsub₂,hdis₂,hwhole₂,hcount₂⟩ := remove_components_pregeometry s S₁ Rbad Cgeom Kgeom hpre₁ (by positivity)
  have hpre₂ := pregeometry_restrict s S₁ S₂ Cgeom Kgeom hsub₂ hwhole₂ hpre₁
  have hsmall := hSmall S₂ hpre₂
    (fun back i hi => (hrow i (hsub₂ hi) (fun hr => Finset.disjoint_left.mp hdis₂ hi hr)).1 back)
    (fun i hi => (hrow i (hsub₂ hi) (fun hr => Finset.disjoint_left.mp hdis₂ hi hr)).2)
  let R := Finset.univ\S₂
  have hR' : R.card=N-S₂.card := by unfold R;rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hc₁ : S₁.card≤N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hc₂ := Finset.card_le_card hsub₂
  have hdiff₂ : N-S₂.card=(N-S₁.card)+(S₁.card-S₂.card) := by omega
  have hR : (R.card:ℝ)≤C₀*L*p := by
    rw [hR',hdiff₂,Nat.cast_add]
    exact (add_le_add hcount₁ (hcount₂.trans (mul_le_mul_of_nonneg_left hRbad (by positivity)))).trans_eq (by unfold C₀ L p;ring)
  have hSpeedSum : (∑ j∈R,(‖(physical s s.a j).2‖+‖(physical s s.b j).2‖))≤(2*C₃*C₀+CS)*L^2*p := by
    rw [Finset.sum_add_distrib]
    have h₁ := omitted_speed_sum R (physical s s.a) (C₃*L) (by positivity)
    have h₂ := omitted_speed_sum R (physical s s.b) (C₃*L) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hR (show 0≤2*C₃*L by positivity),
      mul_le_mul_of_nonneg_left (show 1≤L^2 by nlinarith) (show 0≤CS*p by positivity)]
  obtain ⟨S₃,hsub₃,hwhole₃,hcontact,hcount₃⟩ := hContact S₂ R hpre₂ (fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩)
  have hpre₃ := pregeometry_restrict s S₂ S₃ Cgeom Kgeom hsub₃ hwhole₃ hpre₂
  obtain ⟨S₄,hsub₄,hwhole₄,hcount₄,hprice⟩ := hPrice S₃ hpre₃
  have hsmall₄ := small_geometry_restrict s S₂ S₄ Csmall Ksmall (hsub₄.trans hsub₃) hwhole₄ hsmall
  have hKsmall : Ksmall≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKprice : Kprice≤K := (le_max_right _ _).trans (le_max_right _ _)
  have hK7 : 7≤K := le_max_left _ _
  have hK3 : 3≤K := by omega
  have hL2 : L≤L^2 := by nlinarith
  have hdel₃ : ((S₂.card-S₃.card:ℕ):ℝ)≤Cdel*(C₀+2*C₃*C₀+CS)*L^7*p := by
    refine hcount₃.trans ?_
    have hh : (R.card:ℝ)+(∑ j∈R,(‖(physical s s.a j).2‖+‖(physical s s.b j).2‖))≤
        (C₀+2*C₃*C₀+CS)*L^2*p := by
      nlinarith [mul_le_mul_of_nonneg_right hL2 (show 0≤C₀*p by positivity)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0≤Cdel*L^5)).trans_eq (by ring)
  have hc₃ := Finset.card_le_card hsub₃
  have hc₄ := Finset.card_le_card hsub₄
  have hcount : ((N-S₄.card:ℕ):ℝ)≤Ccount*L^K*p := by
    have he : N-S₄.card=(N-S₂.card)+(S₂.card-S₃.card)+(S₃.card-S₄.card) := by omega
    rw [he,Nat.cast_add,Nat.cast_add,← hR']
    refine (add_le_add (add_le_add hR hdel₃) hcount₄).trans ?_
    have hL1K : L≤L^K := by simpa using pow_le_pow_right₀ hL (show 1≤K by omega)
    have hL7K := pow_le_pow_right₀ hL hK7
    have hLpK := pow_le_pow_right₀ hL hKprice
    unfold Ccount
    nlinarith [mul_le_mul_of_nonneg_right hL1K (show 0≤C₀*p by positivity),
      mul_le_mul_of_nonneg_right hL7K (show 0≤Cdel*(C₀+2*C₃*C₀+CS)*p by positivity),
      mul_le_mul_of_nonneg_right hLpK (show 0≤Cprice*p by positivity)]
  refine ⟨S₄,?_,?_,small_geometry_mono s S₄ hL hCsmall' hKsmall hCsmall.le hsmall₄,
    (fun back => edge_prices_mono s S₄ back hL hCprice' hKprice hCprice.le (hprice back)),
    (fun back i hi j hne hvisit => hcontact back i (hsub₄ hi) j hne hvisit),?_⟩
  · exact hLarge.trans (mul_le_mul_of_nonneg_right hCL' hp)
  · exact hcount.trans (by gcongr)
  · intro i hi
    refine (hVir i hi).trans ?_
    have hcoef := mul_le_mul hCvir' (pow_le_pow_right₀ hL hK3) (by positivity) (hCvir.le.trans hCvir')
    exact mul_le_mul_of_nonneg_right hcoef (by unfold scatterS spacingD;positivity)

end RepulsiveChaos.StepRest
