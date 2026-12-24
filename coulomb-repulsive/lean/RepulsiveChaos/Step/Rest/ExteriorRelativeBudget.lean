module
public import RepulsiveChaos.Step.Rest.PreGeometry
public import RepulsiveChaos.Step.Rest.IntegratedRowSelection
public import RepulsiveChaos.Step.Rest.ExteriorSecant
public import RepulsiveChaos.Step.Rest.Rows

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Within a physical component the two exterior source lists coincide.
The uniform exterior secant bound controls their difference by the two
inverse-cube rows, times the component diameter. -/
theorem exterior_relative_pointwise {N : ℕ} (s : PhysicalStep N) (hN : 1≤N)
    (hσ : 0<s.σ) (hσ' : s.σ<1) (hd : 0<stepSide s.tuning N)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cs : ℝ) (hCs : 0≤Cs)
    (hsec : ∀ x y : Pos,
      ‖smallExteriorKernel χ (coreRadius s.δ N) s.σ (stepSide s.tuning N) x-
        smallExteriorKernel χ (coreRadius s.δ N) s.σ (stepSide s.tuning N) y‖≤
      Cs*‖x-y‖*((max (stepSide s.tuning N) ‖x‖)^(-3:ℝ)+(max (stepSide s.tuning N) ‖y‖)^(-3:ℝ)))
    (i j : Fin N) (hij : sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j)
    (t : ℝ) (ht : t∈Icc s.a s.b) :
    ‖exteriorAcceleration s t i-exteriorAcceleration s t j‖≤
      Cs*‖(physical s t i).1-(physical s t j).1‖*
        (inverseCubeRow s (physical s) t i+inverseCubeRow s (physical s) t j) := by
  let d := stepSide s.tuning N
  let K := fun x => coreForce (coreRadius s.δ N) s.σ x
  let F := Finset.univ.filter (fun k => ¬sameComponent (physical s) s.a s.b d i k)
  have hEq : Finset.univ.filter (fun k => ¬sameComponent (physical s) s.a s.b d j k) = F := by
    ext k
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    have he := sameComponent_equiv (physical s) s.a s.b d
    exact not_congr ⟨fun h => he.trans hij h,fun h => he.trans (he.symm hij) h⟩
  have hq : 0≤charge N := by unfold charge;positivity
  have hterm (k : Fin N) (hk : k∈F) :
      ‖charge N • (K ((physical s t i).1-(physical s t k).1)-
        K ((physical s t j).1-(physical s t k).1))‖≤
      Cs*‖(physical s t i).1-(physical s t j).1‖*
        (charge N/(max d (pairDist (physical s t) i k))^3+
         charge N/(max d (pairDist (physical s t) j k))^3) := by
    have hne := (Finset.mem_filter.mp hk).2
    have hnej : ¬sameComponent (physical s) s.a s.b d j k := fun h => hne (Relation.ReflTransGen.trans hij h)
    have hi := separation_of_not_same (physical s) s.a s.b d hd i k hne t ht
    have hj := separation_of_not_same (physical s) s.a s.b d hd j k hnej t ht
    let x := (physical s t i).1-(physical s t k).1
    let y := (physical s t j).1-(physical s t k).1
    have hx : smallExteriorKernel χ (coreRadius s.δ N) s.σ d x=K x := by
      unfold smallExteriorKernel K
      rw [small_radial_zero χ hχ s.δ s.σ d hd x (by linarith),sub_zero]
    have hy : smallExteriorKernel χ (coreRadius s.δ N) s.σ d y=K y := by
      unfold smallExteriorKernel K
      rw [small_radial_zero χ hχ s.δ s.σ d hd y (by linarith),sub_zero]
    have h := hsec x y
    rw [hx,hy] at h
    have he : x-y=(physical s t i).1-(physical s t j).1 := by unfold x y;abel
    rw [he,Real.rpow_neg (le_max_left d ‖x‖ |>.trans' hd.le),Real.rpow_neg (le_max_left d ‖y‖ |>.trans' hd.le),
      Real.rpow_ofNat,Real.rpow_ofNat] at h
    rw [norm_smul,Real.norm_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left h hq).trans_eq (by unfold x y pairDist;ring)
  unfold exteriorAcceleration
  rw [hEq,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · unfold inverseCubeRow
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_filter.mp hk).2 (h.symm ▸ (sameComponent_equiv _ _ _ _).refl i)⟩
    · intro k _ _;positivity
  · unfold inverseCubeRow
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_filter.mp hk).2 (h.symm ▸ hij)⟩
    · intro k _ _;positivity

/-- Complete the eighth SmallStepGeometry clause from the first seven. -/
theorem small_geometry_from_rows (Cgeom Cr : ℝ) (Kgeom Kr : ℕ) (hCgeom : 0<Cgeom) (hCr : 0<Cr) :
    ∃ C : ℝ, ∃ K : ℕ, 0<C ∧ ∀ N : ℕ, ∀ s : PhysicalStep N, ∀ S : Finset (Fin N),
    (hN : 2≤N) → (hσ : 0<s.σ) → (hσ' : s.σ<1) → (ht : s.tuning.Valid) → (hab : s.a≤s.b) →
    SmallStepPreGeometry s S Cgeom Kgeom →
    (∀ back : Bool,∀ i∈S, IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b,inverseCubeRow s (refStep s back) t i)≤Cr*spacingD N*logScale N^Kr) →
    (∀ i∈S, IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b,inverseCubeRow s (physical s) t i)≤Cr*spacingD N*logScale N^Kr) →
    SmallStepGeometry s S C K := by
  obtain ⟨χ,hχ⟩ := radialCutoff_exists
  obtain ⟨Cs,hCs,hsec⟩ := smallExterior_secant_uniform χ hχ
  let C := max (max Cgeom Cr) (8*Cs*Cgeom*Cr)
  let K := max Kgeom (Kr+1)
  have hC : 0<C := hCgeom.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C,K,hC,?_⟩
  intro N s S hN hσ hσ' ht hab hpre hRef hPhys
  let D := spacingD N
  let d := stepSide s.tuning N
  let L := logScale N
  have hD : 0<D := spacingD_pos (by omega)
  have hd : 0<d := mul_pos ht.1 hD
  have hdD : d≤D := by unfold d stepSide;exact mul_le_of_le_one_left hD.le ht.2.1
  have hL : 1≤L := step_logScale_one_le hN
  have hSc : 0≤scatterS s.δ N := by unfold scatterS;positivity
  have hcg : Cgeom≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hcr : Cr≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hLgeom : L^Kgeom≤L^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hLr : L^Kr≤L^K := pow_le_pow_right₀ hL (by unfold K;omega)
  obtain ⟨hwhole,hdis,hsize,hspeed,hdisp⟩ := hpre
  have hgeo := component_geometry (physical s) s.a s.b d hab hd (particleFlow_cont_all _ _ _).continuousOn
  refine ⟨hwhole,hdis,?_,?_,?_,?_,?_,?_⟩
  · intro i hi; exact (hsize i hi).trans (mul_le_mul_of_nonneg_right hcg (by linarith))
  · intro i hi t ht; exact (hspeed i hi t ht).trans (mul_le_mul_of_nonneg_right hcg (by linarith))
  · intro back i hi t ht
    exact (hdisp back i hi t ht).trans (by gcongr)
  · intro back i hi
    exact ⟨(hRef back i hi).1,(hRef back i hi).2.trans (by gcongr)⟩
  · intro i hi
    exact ⟨(hPhys i hi).1,(hPhys i hi).2.trans (by gcongr)⟩
  · intro i hi j hj hij
    have hγ := particleFlow_cont_all s.δ s.σ s.initial
    have hF (k : Fin N) : Continuous (fun t => exteriorAcceleration s t k) := by
      unfold exteriorAcceleration
      exact continuous_finsetSum _ fun r _ =>
        ((coreForce_bound (coreRadius_pos (by omega) s.δ) hσ hσ').1.comp
          ((continuous_fst.comp ((continuous_apply k).comp hγ)).sub
            (continuous_fst.comp ((continuous_apply r).comp hγ)))).const_smul (charge N)
    have hInt := ((hF i).sub (hF j)).norm.continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=s.a) (b:=s.b))
    refine ⟨hInt,?_⟩
    have hpoint (t : ℝ) (ht : t∈Icc s.a s.b) :
        ‖exteriorAcceleration s t i-exteriorAcceleration s t j‖≤
          (4*Cs*d*Cgeom*L)*(inverseCubeRow s (physical s) t i+inverseCubeRow s (physical s) t j) := by
      have h := exterior_relative_pointwise s (by omega) hσ hσ' hd χ hχ Cs hCs.le
        (hsec _ _ _ (coreRadius_pos (by omega) _) hσ hσ' hd) i j hij t ht
      have hdiam : ‖(physical s t i).1-(physical s t j).1‖≤4*d*Cgeom*L :=
        (hgeo.2.2.2.2 i j hij t t ht ht).trans (by nlinarith [mul_le_mul_of_nonneg_left (hsize i hi) (show 0≤4*d by positivity)])
      exact h.trans (by
        have h0 := (inverseCubeRow_cap s (physical s) t hd i).1
        have h1 := (inverseCubeRow_cap s (physical s) t hd j).1
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam hCs.le) (add_nonneg h0 h1)
        nlinarith)
    have hI := ((hPhys i hi).1.add (hPhys j hj).1).const_mul (4*Cs*d*Cgeom*L)
    have h := setIntegral_mono_on hInt hI isClosed_Icc.measurableSet hpoint
    change (∫ t in Icc s.a s.b,‖exteriorAcceleration s t i-exteriorAcceleration s t j‖)≤∫ t in Icc s.a s.b,(4*Cs*d*Cgeom*L)*(inverseCubeRow s (physical s) t i+inverseCubeRow s (physical s) t j) at h
    rw [integral_const_mul,integral_add (hPhys i hi).1 (hPhys j hj).1] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hPhys i hi).2 (hPhys j hj).2) (by positivity)).trans ?_)
    have hc : 8*Cs*Cgeom*Cr≤C := le_max_right _ _
    have hp : L^(Kr+1)≤L^K := pow_le_pow_right₀ hL (le_max_right _ _)
    calc
      _ ≤ 8*Cs*Cgeom*Cr*L^(Kr+1)*D^2 := by
        change 4*Cs*d*Cgeom*L*(Cr*D*L^Kr+Cr*D*L^Kr)≤8*Cs*Cgeom*Cr*L^(Kr+1)*D^2
        calc
          _ = d*(8*Cs*Cgeom*Cr*L^(Kr+1)*D) := by rw [pow_succ];ring
          _ ≤ D*(8*Cs*Cgeom*Cr*L^(Kr+1)*D) := mul_le_mul_of_nonneg_right hdD (by positivity)
          _ = _ := by ring
      _ ≤ _ := by gcongr

end RepulsiveChaos.StepRest
