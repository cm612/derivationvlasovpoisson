module
public import RepulsiveChaos.Step.Rest.PreGeometryPath

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem scatter_ge_spacing (δ : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100) {N : ℕ} (hN : 1≤N) :
    spacingD N≤scatterS δ N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold scatterS spacingD charge coreRadius
  rw [← Real.rpow_neg_one,← Real.rpow_sub hn,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  nlinarith

/-- The pregeometry bound needed by packing and price tests: size and speeds
O(L), displacement O(L³ D s). The initial speed bound only concerns the
already retained labels, before any integrated-row deletion. -/
theorem small_step_pregeometry (δ T pad Cd cd Cext Cvir C₃ : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hCd : 0<Cd) (hExt : 0<Cext) (hVir : 0<Cvir) (h₃ : 0<C₃)
    (tuning : StepTuning) (htuning : tuning.Valid) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
      ∀ s : PhysicalStep N, s.Valid T pad Cd cd → s.δ=δ → s.tuning=tuning →
      ∀ S : Finset (Fin N), WholeComponents (physical s) s.a s.b (stepSide tuning N) S →
      Disjoint S (largeLabels tuning (physical s) s.a s.b) →
      (∀ i∈S, ‖(physical s s.a i).2‖≤C₃*logScale N) →
      (∀ i∈S, let J := componentLabels (physical s) s.a s.b (stepSide tuning N) i
        physicalExterior s.δ s.σ (physical s) (fun _ => J) s.a s.b≤Cext*(J.card:ℝ)*spacingD N) →
      (∀ i∈S, let J := componentLabels (physical s) s.a s.b (stepSide tuning N) i
        (∫ t in Icc s.a s.b,∑ j∈J,∑ k∈J.filter (fun k => j < k),
          physicalPairForce s.δ s.σ (physical s t) j k*
            (scatterS δ N+pairSpeed (physical s t) j k)) ≤ Cvir*logScale N^3*((scatterS δ N)^2+scatterS δ N*spacingD N)) →
      SmallStepPreGeometry s S C 3 := by
  let Cacc := 4*Cvir+Cext*tuning.sizeC
  let C := max tuning.sizeC (C₃+Cacc+Cd+1)
  have hsizeC := htuning.2.2.2.2
  have hCacc : 0<Cacc := by unfold Cacc; positivity
  have hC : 0<C := hsizeC.trans_le (le_max_left _ _)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (logPow_rpow_small 1 (1/6+δ/2) 1 3 (by linarith) (by norm_num))
  refine ⟨C,hC,N₀,?_⟩
  intro N hN s hs hδs hts S hWhole hDis hSpeed hE hW
  have hN2 := hs.1
  have hN1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let L := logScale N
  let D := spacingD N
  let S₀ := scatterS δ N
  have hL := step_logScale_one_le hN2
  have hD : 0<D := spacingD_pos (by omega)
  have hS₀ : 0<S₀ := hD.trans_le (scatter_ge_spacing δ hδ hδ' hN1)
  have hDS : D≤S₀ := scatter_ge_spacing δ hδ hδ' hN1
  have hL3 : L≤L^3 := by nlinarith [pow_le_pow_right₀ hL (show 1≤3 by norm_num)]
  have hSscale : L^3*S₀≤1 := by
    have h := hN₀ N hN
    have he : S₀=(N:ℝ)^(-(1/6+δ/2)) := by
      unfold S₀ scatterS charge coreRadius
      rw [← Real.rpow_neg_one,← Real.rpow_sub hn,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le]
      congr 1;ring
    rw [he]; simpa using h
  have hlen : s.b-s.a≤D := by
    refine hs.2.2.2.2.2.2.2.2.2.2.2.trans ?_
    rw [hts]
    unfold stepLength stepSide
    exact (mul_le_mul_of_nonneg_right htuning.2.2.2.1 (mul_nonneg htuning.1.le hD.le)).trans
      (by simpa using mul_le_mul_of_nonneg_right htuning.2.1 hD.le)
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  have hsize (i : Fin N) (hi : i∈S) :
      (componentSize (physical s) s.a s.b (stepSide tuning N) i:ℝ)≤tuning.sizeC*L := by
    by_contra! h
    exact Finset.disjoint_left.mp hDis hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hacc (i : Fin N) (hi : i∈S) : (∫ t in Icc s.a s.b,‖force s.δ s.σ (physical s t) i‖)≤Cacc*L^3*S₀ := by
    let J := componentLabels (physical s) s.a s.b (stepSide tuning N) i
    have hiJ : i∈J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv _ _ _ _).refl _⟩
    have hJ : (J.card:ℝ)≤tuning.sizeC*L := (by
      exact_mod_cast Nat.le_add_right J.card ((componentCubes (physical s) s.a s.b (stepSide tuning N) i).ncard)
      : (J.card:ℝ)≤(componentSize (physical s) s.a s.b (stepSide tuning N) i:ℝ)).trans (hsize i hi)
    have hσ := hs.2.2.2.1
    have hσ1 : s.σ<1 := by linarith [hs.2.2.1,hs.2.2.2.2.1]
    have h := component_accel_integral hN1 s.δ s.σ s.a s.b S₀ hS₀ hσ hσ1 (physical s)
      (particleFlow_cont_all s.δ s.σ s.initial) J i hiJ
    have hB := (hE i hi)
    change physicalExterior s.δ s.σ (physical s) (fun _ => J) s.a s.b≤Cext*(J.card:ℝ)*D at hB
    have hA := hW i hi
    change (∫ t in Icc s.a s.b,∑ j∈J,∑ k∈J.filter (fun k => j < k),
      physicalPairForce s.δ s.σ (physical s t) j k*(S₀+pairSpeed (physical s t) j k))≤Cvir*L^3*(S₀^2+S₀*D) at hA
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hB).trans ?_)
    have he : (2/S₀)*(Cvir*L^3*(S₀^2+S₀*D))=2*Cvir*L^3*(S₀+D) := by field_simp
    rw [he]
    unfold Cacc
    have hJ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hExt.le) hD.le
    have hLS : L*D≤L^3*S₀ := mul_le_mul hL3 hDS hD.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hDS (show 0≤2*Cvir*L^3 by positivity),
      mul_le_mul_of_nonneg_left hLS (show 0≤Cext*tuning.sizeC by positivity)]
  have hpaths (i : Fin N) (hi : i∈S) := pregeometry_path_bounds T pad Cd cd s hs i _ (hacc i hi)
  refine ⟨by simpa [hts] using hWhole,by simpa [hts] using hDis,?_,?_,?_⟩
  · intro i hi
    rw [hts]
    exact (hsize i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro i hi t ht
    have hh := ((hpaths i hi).1 t ht).trans (add_le_add_left (hSpeed i hi) _)
    have h1 := mul_le_mul_of_nonneg_left hSscale hCacc.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right tuning.sizeC (C₃+Cacc+Cd+1)) (show 0≤L by positivity)
    nlinarith
  · intro back i hi t ht
    have hh := (hpaths i hi).2 back t ht
    rw [hδs]
    refine hh.trans ?_
    have hinner : Cacc*L^3*S₀+Cd*(s.b-s.a)≤(Cacc+Cd)*L^3*S₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hlen hCd.le,mul_le_mul_of_nonneg_left hDS hCd.le,
        mul_le_mul_of_nonneg_right (show 1≤L^3 from one_le_pow₀ hL) (show 0≤Cd*S₀ by positivity)]
    have hm := mul_le_mul hlen hinner (show 0≤Cacc*L^3*S₀+Cd*(s.b-s.a) by positivity) hD.le
    have hC' : Cacc+Cd≤C := by unfold C; linarith [le_max_right tuning.sizeC (C₃+Cacc+Cd+1)]
    nlinarith [mul_le_mul_of_nonneg_right hC' (show 0≤L^3*D*S₀ by positivity)]

end RepulsiveChaos.StepRest
