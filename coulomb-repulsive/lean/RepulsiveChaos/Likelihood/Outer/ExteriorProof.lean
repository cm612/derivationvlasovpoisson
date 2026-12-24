module
public import RepulsiveChaos.Likelihood.Outer.ExteriorMiddleProof
public import RepulsiveChaos.Likelihood.Outer.ExteriorOuterIntegral

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Intersection preserves sample-goodness with the smaller exponent and
sum of prefactors. -/
theorem outer_sampleGood_inter {N : ℕ} {δ a b C D : ℝ} {μ : Measure (Config N)}
    {G H : Set (Config N)} (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 ≤ likelihoodScale δ N)
    (hG : SampleGood δ a C μ G) (hH : SampleGood δ b D μ H) :
    SampleGood δ (min a b) (C+D) μ (G ∩ H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  have he1 : Real.exp (-a*likelihoodScale δ N) ≤ Real.exp (-(min a b)*likelihoodScale δ N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hp)
  have he2 : Real.exp (-b*likelihoodScale δ N) ≤ Real.exp (-(min a b)*likelihoodScale δ N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hp)
  rw [compl_inter]
  calc _ ≤ μ Gᶜ+μ Hᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C*Real.exp (-a*likelihoodScale δ N)) +
        ENNReal.ofReal (D*Real.exp (-b*likelihoodScale δ N)) := add_le_add hG.2 hH.2
    _ ≤ ENNReal.ofReal (C*Real.exp (-(min a b)*likelihoodScale δ N)) +
        ENNReal.ofReal (D*Real.exp (-(min a b)*likelihoodScale δ N)) :=
      add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he1 hC))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he2 hD))
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]

set_option maxHeartbeats 600000 in
/-- Exact exterior kernel split; no signed contribution is dropped. -/
theorem outer_score_split {δ σ T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cdata cdata f) {N : ℕ} (hN : 1 ≤ N)
    (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {u : ℝ} (hu : u ∈ Icc 0 T) (Y : Config N) :
    scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) u Y =
      scoreSum f (middleForce χ δ σ N) u Y + scoreSum f (outerForce χ δ σ N) u Y := by
  let K := middleForce χ δ σ N
  let L := outerForce χ δ σ N
  have hK := outer_exterior_kernels hχ hN hδ hσ hσ' K (by simp [K])
  have hL := outer_exterior_kernels hχ hN hδ hσ hσ' L (by simp [L])
  have he : (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) =
      (fun x => middleForce χ δ σ N x+outerForce χ δ σ N x) := by
    funext x; unfold middleForce outerForce; abel
  have he' : (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x) =
      (fun x => K x+L x) := he
  rw [he']
  exact outer_score_sum_add (K:=K) (L:=L)
    (M:=2*(N:ℝ)^2) (P:=2*(N:ℝ)^2) hf hK.1 hL.1 hK.2.1 hL.2.1 (by positivity) (by positivity)
    hK.2.2 hL.2.2 (stop_padded hf hu) Y

set_option maxHeartbeats 1000000 in
/-- A08, with the leading envelope coefficient independent of the stopping
barrier. The helper uses the displayed envelope rather than its abbreviation. -/
theorem exterior_integral_proof (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B →
      ∃ C_B c_B γ : ℝ, 0 < C_B ∧ 0 < c_B ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∃ G : Set (Config N), SampleGood δ c_B C_B (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          IntegrableOn (fun u =>
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |∫ u in Icc 0 t,
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)| ≤
            C_B*likelihoodScale δ N*(N:ℝ)^(-γ) +
              C*(∫ u in Icc 0 t, likelihoodScale δ N + max 0 (likelihood δ σ f u Z)) := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨C,hC,houter⟩ := outer_slice_length δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨C,hC,?_⟩
  intro B hB
  by_cases hT : 0 < T
  swap
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,0,fun f hf => False.elim (hT hf.T_pos)⟩
  by_cases hCd : 0 < Cdata
  swap
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,0,fun f hf => False.elim (hCd hf.C_pos)⟩
  obtain ⟨n₁,ho⟩ := houter B hB
  obtain ⟨C₂,c₂,γ,hC₂,hc₂,hγ,hγ1,n₂,hm⟩ :=
    outer_middle_integral δ σ T pad Cdata cdata B χ hχ hδ hδ' hσ hσ' hB
  obtain ⟨C₃,c₃,hC₃,hc₃,n₃,hi⟩ := preStop_path_caps δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB
  obtain ⟨n₄,he⟩ := outer_exp_absorbs δ hδ' 6
  let C_B := (1+T)+C₂+C₃+16*Cdata
  let c_B := min (min 1 c₂) c₃
  refine ⟨C_B,c_B,γ,by dsimp [C_B]; positivity,by dsimp [c_B]; positivity,hγ,
    max n₁ (max n₂ (max n₃ n₄)),?_⟩
  intro f hf N hN hN2
  have hn1 : 1 ≤ N := by omega
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn1
  have hn : (0:ℝ) < N := zero_lt_one.trans_le hnR
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := (outer_a06_scales δ hδ hδ' hN2).1
  have hp := zero_le_one.trans hp1
  obtain ⟨G₁,hG₁,hg₁⟩ := ho f hf N (by omega) hN2
  obtain ⟨G₂,hG₂,hg₂⟩ := hm f hf N (by omega) hN2
  obtain ⟨G₃,hG₃,hgi,_⟩ := hi f hf N (by omega) hN2
  let G := (G₁ ∩ G₂) ∩ G₃
  have hG12 := outer_sampleGood_inter (G:=G₁) (H:=G₂) (by positivity : 0 ≤ 1+T) hC₂.le hp hG₁ hG₂
  have hG := outer_sampleGood_inter (G:=G₁ ∩ G₂) (H:=G₃) (by positivity : 0 ≤ (1+T)+C₂) hC₃.le hp hG12 hG₃
  refine ⟨G,⟨hG.1,hG.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by dsimp [C_B]; linarith) (Real.exp_pos _).le))⟩,
    fun Z hZ => hgi hZ.2,?_⟩
  intro Z hZ t ht
  obtain ⟨A,hA,hAs,hAv,hgood⟩ := hg₁ Z hZ.1.1
  obtain ⟨hOI,hOB⟩ := outer_outer_path_integral hf hN2 hδ hσ hσ1 hχ hB hδ' hC.le
    (he N (by omega)) Z A hA hAv hgood t ht
  obtain ⟨hMI,hMB⟩ := hg₂ Z hZ.1.2 (hgi hZ.2) t ht
  let F := fun u => scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
    u (particleFlow δ σ u Z)
  let F₁ := fun u => scoreSum f (middleForce χ δ σ N) u (particleFlow δ σ u Z)
  let F₂ := fun u => scoreSum f (outerForce χ δ σ N) u (particleFlow δ σ u Z)
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB hf N hn1).2.1 Z
  have hsplit (u : ℝ) (hu : u ∈ Icc 0 t) : F u = F₁ u+F₂ u :=
    outer_score_split hf hn1 hδ hσ hσ1 hχ ⟨hu.1,hu.2.trans (ht.2.trans hstop.2)⟩ _
  have hInt : IntegrableOn F (Icc 0 t) volume := by
    have hI : IntegrableOn (fun u => F₁ u+F₂ u) (Icc 0 t) volume := by convert hMI.add hOI using 1
    exact hI.congr (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      exact (hsplit u hu).symm)
  have hsum : (∫ u in Icc 0 t, F u) = (∫ u in Icc 0 t, F₁ u)+(∫ u in Icc 0 t, F₂ u) := by
    rw [setIntegral_congr_fun measurableSet_Icc hsplit]
    exact integral_add hMI hOI
  refine ⟨hInt,?_⟩
  change |∫ u in Icc 0 t,F u| ≤ _
  rw [hsum]
  have hpow : (N:ℝ)⁻¹ ≤ (N:ℝ)^(-γ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hpb : (N:ℝ)^(-γ) ≤ p*(N:ℝ)^(-γ) := le_mul_of_one_le_left (Real.rpow_nonneg hn.le _) hp1
  have hsmall : 16*Cdata*(N:ℝ)⁻¹ ≤ 16*Cdata*p*(N:ℝ)^(-γ) := by
    calc _ ≤ (16*Cdata)*(p*(N:ℝ)^(-γ)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hpb) (by positivity : 0 ≤ 16*Cdata)
      _ = _ := by ring
  have hcoeff : C₂+16*Cdata ≤ C_B := by dsimp [C_B]; linarith
  have hcoeff' : (C₂+16*Cdata)*p*(N:ℝ)^(-γ) ≤ C_B*p*(N:ℝ)^(-γ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hp) (Real.rpow_nonneg hn.le _)
  have h1 := (abs_add_le (∫ u in Icc 0 t,F₁ u) (∫ u in Icc 0 t,F₂ u)).trans (add_le_add hMB hOB)
  refine h1.trans ?_
  let J := C*(∫ u in Icc 0 t, p+max 0 (likelihood δ σ f u Z))
  change C₂*p*(N:ℝ)^(-γ)+(16*Cdata*(N:ℝ)⁻¹+J) ≤ C_B*p*(N:ℝ)^(-γ)+J
  calc _ ≤ C₂*p*(N:ℝ)^(-γ)+(16*Cdata*p*(N:ℝ)^(-γ)+J) :=
      add_le_add le_rfl (add_le_add hsmall le_rfl)
    _ = (C₂+16*Cdata)*p*(N:ℝ)^(-γ)+J := by ring
    _ ≤ _ := add_le_add hcoeff' le_rfl

end RepulsiveChaos
