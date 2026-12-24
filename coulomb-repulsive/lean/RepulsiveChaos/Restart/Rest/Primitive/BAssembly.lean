module
public import RepulsiveChaos.Restart.Rest.Primitive.BIntegral
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- IP4 with a prescribed arbitrary polylog deletion budget. The
probability constant precedes that budget, which also gives the exact
frozen special case with deletion coefficient C and exponent one. -/
theorem B_integral_small_for_deletions (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ (Cdel : ℝ) (Kdel : ℕ),0<Cdel →
    ∃ γ : ℝ,0<γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
          |∫ u in ab.1..ab.2, pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u)
            (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))| ≤
              spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  let a' := B+5+meshPower
  have ha' : 0<a' := by unfold a';positivity
  obtain ⟨C,c,hC,hc,hTr⟩ := steps_bad_time_transfer_uniform δ σ T pad Cdata cdata B a' meshPower χ hχ tuning ht hδ hδ' hσ hσ' hB (by unfold a';linarith)
  refine ⟨C,c,hC,hc,?_⟩
  intro Cdel Kdel hCdel
  obtain ⟨γv,hγv,Nv,hProb⟩ := shifted_bad_prob δ σ T pad Cdata cdata a' Cdel Kdel χ hχ hδ hδ' hσ hσ' ha' hCdel
  obtain ⟨Nt,hTr⟩ := hTr Cdel γv Kdel
  obtain ⟨Ni,hInt⟩ := step_B_integral δ σ T pad Cdata cdata γv Cdel Kdel χ hχ hδ hδ' hσ hσ'
  obtain ⟨Ne,hExp⟩ := stop_grid_absorb δ hδ' 6
  let g := min γv 1
  have hg : 0<g := lt_min hγv one_pos
  obtain ⟨Na,hNa⟩ := polylog_le_rpow (g/2) 2 (by positivity) 0 (by norm_num)
  refine ⟨g/2,by positivity,Nv+Nt+Ni+Ne+Na,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard htimes
  let D := spacingD N
  let p := likelihoodScale δ N
  let ℓ := stepLength tuning N
  have hp : 1≤p := by unfold p likelihoodScale;exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hD : 0≤D := by unfold D spacingD;positivity
  have hℓ : 0≤ℓ := by unfold ℓ stepLength stepSide;have := ht.1; have := ht.2.2.1;positivity
  have hℓD : ℓ≤D := (mul_le_of_le_one_left (mul_nonneg ht.1.le hD) ht.2.2.2.1).trans (mul_le_of_le_one_left hD ht.2.1)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨G,hG,hG0,hOut⟩ := hTr f hf φ hφ N (by omega) hN2 steps hcard htimes (hProb f hf φ hφ N (by omega) hN2)
  refine ⟨G,hG,hG0,?_⟩
  intro Z hZ ab hab hstop S hS
  obtain ⟨ha,hb,hlen⟩ := htimes ab hab
  have hI := hInt f hf φ hφ N (by omega) hN2 ℓ hℓ Z (hG0 hZ) ab ha hb hlen (hOut Z hZ ab hab hstop) S hS
  have he : Real.exp (-p)*(N:ℝ)^5≤(N:ℝ)^(-1:ℝ) := by
    have hh := hExp N (by omega)
    change (N:ℝ)^6*Real.exp (-p)≤1 at hh
    rw [Real.rpow_neg_one, ← one_div]
    apply (le_div_iff₀ hn).mpr
    rw [show Real.exp (-p)*(N:ℝ)^5*(N:ℝ)=(N:ℝ)^6*Real.exp (-p) by ring]
    exact hh
  have hgv : (N:ℝ)^(-γv)≤(N:ℝ)^(-g) := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
  have hg1 : (N:ℝ)^(-1:ℝ)≤(N:ℝ)^(-g) := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
  have hsum : p*(N:ℝ)^(-γv)+Real.exp (-p)*(N:ℝ)^5≤2*p*(N:ℝ)^(-g) := by
    nlinarith only [mul_le_mul_of_nonneg_left hgv (by linarith : 0≤p),he,hg1,
      mul_le_mul_of_nonneg_right hp (show 0≤(N:ℝ)^(-g) by positivity)]
  refine hI.trans ?_
  refine (mul_le_mul hℓD hsum (by positivity) hD).trans ?_
  have hh := hNa N (by omega)
  simp only [pow_zero,mul_one] at hh
  have hlast := mul_le_mul_of_nonneg_right hh (show 0≤D*p*(N:ℝ)^(-g) by positivity)
  rw [show (N:ℝ)^(g/2)*(D*p*(N:ℝ)^(-g))=D*p*((N:ℝ)^(g/2)*(N:ℝ)^(-g)) by ring,
    ← Real.rpow_add hn,show g/2+-g= -(g/2) by ring] at hlast
  change D*(2*p*(N:ℝ)^(-g))≤D*p*(N:ℝ)^(-(g/2))
  convert hlast using 1 <;> ring

theorem B_integral_small (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ C*logScale N^1*likelihoodScale δ N →
          |∫ u in ab.1..ab.2, pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u)
            (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))| ≤
              spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  obtain ⟨C,c,hC,hc,h⟩ := B_integral_small_for_deletions δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' tuning ht B hB meshPower
  obtain ⟨γ,hγ,N₀,h⟩ := h C 1 hC
  exact ⟨C,c,γ,hC,hc,hγ,N₀,h⟩

end RepulsiveChaos.RestartRest
