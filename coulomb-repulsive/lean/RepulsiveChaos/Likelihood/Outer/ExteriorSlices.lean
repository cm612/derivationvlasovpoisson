module
public import RepulsiveChaos.Likelihood.Outer.ExteriorTransfer
public import RepulsiveChaos.Likelihood.Outer.ExteriorScore

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Fixed-time finite likelihood slicing. -/
theorem outer_fixed_slice_bound {δ σ T pad Cdata cdata B C p : ℝ}
    {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ} {scoreFn : Config N → ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hf : RepulsiveData T pad Cdata cdata f)
    (hN : 1 ≤ N) (ht : t ∈ Icc 0 T) (hC : 0 < C) (hB : 0 < B) (hp : 0 < p)
    (hSm : Measurable scoreFn)
    (D : Set (Config N))
    (hΛ : ∀ Z ∈ D, likelihood δ σ f t Z ≤ B*p)
    (hbad : ∀ Z ∈ D, 4*C*(p+max 0 (likelihood δ σ f t Z)) < |scoreFn (particleFlow δ σ t Z)|)
    (hprob : ∀ l ∈ Finset.range (⌈B⌉₊+1), productLaw f t N
      {Y | C*((l:ℝ)+4)*p < |scoreFn Y|} ≤ ENNReal.ofReal (Real.exp (-((l:ℝ)+4)*p)))
    (hcount : ((⌈B⌉₊+1:ℕ):ℝ)*Real.exp (-p) ≤ 1) :
    productLaw f 0 N D ≤ ENNReal.ofReal (Real.exp (-2*p)) := by
  let m := ⌈B⌉₊+1
  let μ := productLaw f 0 N
  let E : ℕ → Set (Config N) := fun l => {Z | likelihood δ σ f t Z ≤ ((l:ℝ)+1)*p ∧
    particleFlow δ σ t Z ∈ {Y | C*((l:ℝ)+4)*p < |scoreFn Y|}}
  have hsub : D ⊆ ⋃ l ∈ Finset.range m, E l := by
    intro Z hZ
    let r := max 0 (likelihood δ σ f t Z)/p
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hrB : r ≤ B := (div_le_iff₀ hp).mpr (max_le (by positivity) (hΛ Z hZ))
    let l := ⌊r⌋₊
    have hl1 : (l:ℝ) ≤ r := Nat.floor_le hr
    have hl2 : r < (l:ℝ)+1 := Nat.lt_floor_add_one r
    have hlm : l ∈ Finset.range m := by
      apply Finset.mem_range.mpr
      have hl : l ≤ ⌈B⌉₊ := by exact_mod_cast hl1.trans (hrB.trans (Nat.le_ceil B))
      dsimp [m]; omega
    refine mem_iUnion₂.mpr ⟨l,hlm,?_⟩
    have hb1 : likelihood δ σ f t Z ≤ ((l:ℝ)+1)*p :=
      (le_max_right _ _).trans ((div_lt_iff₀ hp).mp hl2).le
    have hb2 : C*((l:ℝ)+4)*p ≤ 4*C*(p+max 0 (likelihood δ σ f t Z)) := by
      have hh := (le_div_iff₀ hp).mp hl1
      have hmax : 0 ≤ max 0 (likelihood δ σ f t Z) := le_max_left _ _
      calc _ = C*(4*p+(l:ℝ)*p) := by ring
        _ ≤ C*(4*p+max 0 (likelihood δ σ f t Z)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hC.le
        _ ≤ _ := by nlinarith [mul_nonneg hC.le hmax]
    exact ⟨hb1,hb2.trans_lt (hbad Z hZ)⟩
  have hE (l : ℕ) (hl : l ∈ Finset.range m) : μ (E l) ≤ ENNReal.ofReal (Real.exp (-3*p)) := by
    let A : Set (Config N) := {Y | C*((l:ℝ)+4)*p < |scoreFn Y|}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const hSm.abs
    have htr := outer_likelihood_slice_transfer (δ:=δ) hσ hσ1 hf hN ht A hAm
      (H := ((l:ℝ)+1)*p)
    calc _ ≤ ENNReal.ofReal (Real.exp (((l:ℝ)+1)*p))*productLaw f t N A := htr
      _ ≤ ENNReal.ofReal (Real.exp (((l:ℝ)+1)*p))*ENNReal.ofReal (Real.exp (-((l:ℝ)+4)*p)) :=
        by gcongr; exact hprob l hl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        congr 2; ring
  calc _ ≤ μ (⋃ l ∈ Finset.range m, E l) := measure_mono hsub
    _ ≤ ∑ l ∈ Finset.range m, μ (E l) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Finset.range m, ENNReal.ofReal (Real.exp (-3*p)) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal ((m:ℝ)*Real.exp (-3*p)) := by
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ m)]
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [show -3*p = -p + -2*p by ring,Real.exp_add,← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hcount)

set_option maxHeartbeats 500000 in
/-- Lift the finite slice test to a pathwise small exceptional length. -/
theorem outer_sliced_length_of {δ σ T pad Cdata cdata B C : ℝ}
    {f : ℝ → Phase → ℝ} {N : ℕ} (hf : RepulsiveData T pad Cdata cdata f)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hN1 : 1 ≤ N) (hC : 0 < C) (hB : 0 < B)
    (S : ℝ × Config N → ℝ) (hSm : Measurable S)
    (hprob : ∀ l ∈ Finset.range (⌈B⌉₊+1), ∀ t ∈ Icc 0 T,
      productLaw f t N {Y | C*((l:ℝ)+4)*likelihoodScale δ N < |S (t,Y)|} ≤
        ENNReal.ofReal (Real.exp (-((l:ℝ)+4)*likelihoodScale δ N)))
    (hcount : ((⌈B⌉₊+1:ℕ):ℝ)*Real.exp (-likelihoodScale δ N) ≤ 1) :
    ∃ G : Set (Config N), SampleGood δ 1 (1+T) (productLaw f 0 N) G ∧
        ∀ Z ∈ G, ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 (stopTime δ σ T B f Z) ∧
          volume A ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) ∧
          ∀ t ∈ Icc 0 (stopTime δ σ T B f Z), t ∉ A →
            |S (t,particleFlow δ σ t Z)| ≤
              4*C*(likelihoodScale δ N+max 0 (likelihood δ σ f t Z)) := by
  let p := likelihoodScale δ N
  have hp : 0 < p := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  let μ := productLaw f 0 N
  haveI : IsProbabilityMeasure (markLaw f 0) := (markLaw_facts hf 0 (stop_padded hf ⟨le_rfl,hf.T_pos.le⟩)).1
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => markLaw f 0))
    infer_instance
  have hF := particleFlow_facts (δ:=δ) hN1 hσ hσ1
  have hstop := stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB hf N hN1
  obtain ⟨L,hLm,hLe⟩ := (stop_likelihood_regular hf hN1 hσ hσ1 (δ:=δ)).2.2
  let V : ℝ × Config N → ℝ := fun q => S (q.1,particleFlow δ σ q.1 q.2)
  have hVm : Measurable V := hSm.comp (measurable_fst.prodMk hF.1)
  let D : Set (ℝ × Config N) := {q | q.1 ∈ Icc 0 T ∧ q.1 ≤ stopTime δ σ T B f q.2 ∧
    4*C*(p+max 0 (L q)) < |V q|}
  have hDm : MeasurableSet D := (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le measurable_fst (hstop.1.comp measurable_snd)).inter
      (measurableSet_lt (measurable_const.mul (measurable_const.add (measurable_const.max hLm))) hVm.abs))
  have hDsub : D ⊆ Icc 0 T ×ˢ (Set.univ : Set (Config N)) := fun q hq => ⟨hq.1,mem_univ _⟩
  have hslice (t : ℝ) (ht : t ∈ Icc 0 T) : μ (Prod.mk t ⁻¹' D) ≤ ENNReal.ofReal (Real.exp (-2*p)) := by
    have hSm' : Measurable (fun Y : Config N => S (t,Y)) := hSm.comp (measurable_const.prodMk measurable_id)
    have hΛ (Z : Config N) (hz : Z ∈ Prod.mk t ⁻¹' D) : likelihood δ σ f t Z ≤ B*p :=
      hstop.2.2.1 Z t ⟨ht.1,hz.2.1⟩
    have hbad (Z : Config N) (hz : Z ∈ Prod.mk t ⁻¹' D) :
        4*C*(p+max 0 (likelihood δ σ f t Z)) < |S (t,particleFlow δ σ t Z)| := by
      have hh := hz.2.2
      change 4*C*(p+max 0 (L (t,Z))) < |V (t,Z)| at hh
      simpa only [V,hLe t ht Z] using hh
    exact outer_fixed_slice_bound hσ hσ1 hf hN1 ht hC hB hp hSm'
      (Prod.mk t ⁻¹' D) hΛ hbad (fun l hl => hprob l hl t ht) hcount
  obtain ⟨G,hG,hGprob,hGlen⟩ := outer_exception_length μ hf.T_pos.le D hDm hDsub hslice
  refine ⟨G,⟨hG,hGprob.trans ?_⟩,?_⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [show -(1:ℝ)*likelihoodScale δ N = -p by simp [p]]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  intro Z hZ
  let A : Set ℝ := (fun t => (t,Z)) ⁻¹' D
  refine ⟨A,measurable_prodMk_right hDm,fun t ht => ⟨ht.1.1,ht.2.1⟩,hGlen Z hZ,?_⟩
  intro t ht htA
  have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans (hstop.2.1 Z).2⟩
  have hh : |V (t,Z)| ≤ 4*C*(p+max 0 (L (t,Z))) :=
    le_of_not_gt fun h => htA ⟨htT,ht.2,h⟩
  simpa only [V,hLe t htT Z] using hh

/-- A08 outermost component: the leading envelope coefficient is independent
of the stopping barrier. -/
theorem outer_slice_length (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ 1 (1+T) (productLaw f 0 N) G ∧
        ∀ Z ∈ G, ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 (stopTime δ σ T B f Z) ∧
          volume A ≤ ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) ∧
          ∀ t ∈ Icc 0 (stopTime δ σ T B f Z), t ∉ A →
            |scoreSum f (outerForce χ δ σ N) t (particleFlow δ σ t Z)| ≤
              C*(likelihoodScale δ N+max 0 (likelihood δ σ f t Z)) := by
  obtain ⟨C,hC,hout⟩ := outermost_test_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨4*C,by positivity,?_⟩
  intro B hB
  let m := ⌈B⌉₊+1
  have hconf (l : ℕ) : 1 ≤ (l:ℝ)+4 := by
    have h : 0 ≤ (l:ℝ) := by positivity
    linarith
  have hchoose (l : ℕ) := hout ((l:ℝ)+4) (hconf l)
  choose n hn using hchoose
  obtain ⟨n₁,hn₁⟩ := stop_grid_absorb δ hδ' 1
  refine ⟨max (Finset.range m |>.sup n) (max m n₁),?_⟩
  intro f hf N hN hN2
  have hN1 : 1 ≤ N := by omega
  have hσ1 : σ < 1 := by linarith
  let K := outerForce χ δ σ N
  have hK := outer_kernel_bounds (δ:=δ) hχ hN1 hσ hσ1
  let S : ℝ × Config N → ℝ := fun q => scoreSum f K (tpClamp T q.1) q.2
  have hS : Continuous S := outer_score_joint (K:=K) hf hK.1 hK.2.1
    (by positivity : 0 ≤ (avgTau δ N)⁻¹^2) hK.2.2.2.1 N
  have hcount : (m:ℝ)*Real.exp (-likelihoodScale δ N) ≤ 1 := by
    have hnn : n₁ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hmN : m ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    calc _ ≤ (N:ℝ)*Real.exp (-likelihoodScale δ N) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) (Real.exp_pos _).le
      _ ≤ 1 := by simpa using hn₁ N hnn
  have hsprob (l : ℕ) (hl : l ∈ Finset.range m) (t : ℝ) (ht : t ∈ Icc 0 T) :
      productLaw f t N {Y | C*((l:ℝ)+4)*likelihoodScale δ N < |S (t,Y)|} ≤
        ENNReal.ofReal (Real.exp (-((l:ℝ)+4)*likelihoodScale δ N)) := by
    have hh := hn l f hf N ((Finset.le_sup (f:=n) hl).trans ((le_max_left _ _).trans hN)) hN2 t ht
    simpa only [S,tpClamp_of_mem ht,K] using hh
  obtain ⟨G,hG,hG'⟩ := outer_sliced_length_of hf hδ hδ' hσ hσ1 hN1 hC hB S hS.measurable hsprob hcount
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨A,hA,hAs,hAv,hAg⟩ := hG' Z hZ
  refine ⟨A,hA,hAs,hAv,?_⟩
  intro t ht htA
  have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans ((stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB hf N hN1).2.1 Z).2⟩
  simpa only [S,tpClamp_of_mem htT,K] using hAg t ht htA

end RepulsiveChaos
