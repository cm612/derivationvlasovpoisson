module
public import RepulsiveChaos.Restart.Rest.Canonical.Removal
public import RepulsiveChaos.Restart.Rest.Canonical.Rows
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Restart.Rest.Canonical.Confidence

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- CP8: reference-only canonical lists, and the arbitrary-small-deletion
B bound. Both weighted sums use the same all-centre absolute row event. -/
theorem canonical_primitive_test_assembly (δ σ T pad Cdata cdata a Cdel : ℝ) (Kdel : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hCdel : 0 < Cdel) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ canon : ℝ → Config N → Finset (Fin N),
        (∀ t, ∀ i, MeasurableSet {Z | i ∈ canon t Z}) ∧
        ∀ t ∈ Icc 0 T,
          ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
          ∀ Z ∈ G,
            ((N-(canon t Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
            CanonicalRows δ σ χ f φ t Z (canon t Z) γ ∧
            (∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
              |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
                likelihoodScale δ N*(N:ℝ)^(-γ)) := by
  obtain ⟨Cr,γr,hCr,hγr,Kr,Nr,hRows⟩ := canonical_rows δ σ T pad Cdata cdata (a+1) χ hχ hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Cc,hCc,Nc,hCrude⟩ := near_primitive_crude δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨γp,hγp,Np,hProd⟩ := primitive_product_test δ σ T pad Cdata cdata (a+1) χ hχ hδ hδ' hσ hσ' (by linarith)
  let C := Cr+Cc+Cdel+1
  let K := max Kr Kdel
  let γ := min (min γr (δ/20)) (γp/2)
  have hC : 0<C := by unfold C;positivity
  have hγ : 0<γ := lt_min (lt_min hγr (by positivity)) (by positivity)
  have hγr' : γ≤γr := (min_le_left _ _).trans (min_le_left _ _)
  have hγd : γ≤δ/20 := (min_le_left _ _).trans (min_le_right _ _)
  have hγp' : γ≤γp/2 := min_le_right _ _
  obtain ⟨Na,hArith⟩ := canonical_removal_arith δ C K hδ hδ' hC
  obtain ⟨Ng,hGain⟩ := rpow_threshold_nat (γp/2) 2 (by positivity)
  refine ⟨C,γ,hC,hγ,K,max Nr (max Nc (max Np (max Na Ng))),?_⟩
  intro f hf φ hφ N hN hN2
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤logScale N := outer_logScale_one_le hN2
  have hτ : 0<avgTau δ N := by unfold avgTau;positivity
  have hτ1 : avgTau δ N≤1 := by unfold avgTau;exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hD : 0<spacingD N := by unfold spacingD;positivity
  have hp : 0≤likelihoodScale δ N := by unfold likelihoodScale;positivity
  have hCr' : Cr≤C := by unfold C;linarith
  have hCc' : Cc≤C := by unfold C;linarith
  have hpowr : logScale N^Kr≤logScale N^K := pow_le_pow_right₀ hL (le_max_left _ _)
  have hpowd : logScale N^Kdel≤logScale N^K := pow_le_pow_right₀ hL (le_max_right _ _)
  choose removed hm G hG hrow using hRows N (by omega) hN2 f hf φ hφ
  let canon := fun t Z => if ht : t∈Icc (0:ℝ) T then Finset.univ\removed t ht Z else ∅
  refine ⟨canon,?_ ,?_⟩
  · intro t i
    by_cases ht : t∈Icc (0:ℝ) T
    · have he : {Z | i∈canon t Z} = {Z | i∈removed t ht Z}ᶜ := by ext Z;simp only [canon,dif_pos ht,Finset.mem_sdiff,Finset.mem_univ,true_and,Set.mem_setOf_eq,Set.mem_compl_iff]
      rw [he];exact (hm t ht i).compl
    · have he : {Z | i∈canon t Z} = ∅ := by ext Z;simp only [canon,dif_neg ht,Finset.notMem_empty,Set.mem_setOf_eq,Set.notMem_empty]
      rw [he];exact MeasurableSet.empty
  intro t ht
  obtain ⟨hwin,H,hH,hTests⟩ := hProd f hf φ hφ N (by omega) hN2 t ht
  refine ⟨G t ht∩H,sampleGood_two_confidence δ a hδ' hN2 _ _ _ (hG t ht) hH,?_⟩
  intro Z hZ
  let R₀ := removed t ht Z
  let P := primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t
  let B := primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t
  let D := spacingD N
  let p := likelihoodScale δ N
  let L := logScale N
  let τ := avgTau δ N
  let M := C*L*charge N/coreRadius δ N
  let A := C*L^K*p
  let S₀ := canon t Z
  have hS₀ : S₀=Finset.univ\R₀ := by simp only [S₀,canon,dif_pos ht,R₀]
  have hRc : (R₀.card:ℝ)≤Cr*L^Kr*p := (hrow t ht Z hZ.1).1
  have hR0 : ((N-S₀.card:ℕ):ℝ)=(R₀.card:ℝ) := by
    rw [hS₀,Finset.card_sdiff_of_subset (Finset.subset_univ R₀),Finset.card_univ,Fintype.card_fin,
      Nat.sub_sub_self (by simpa using Finset.card_le_card (Finset.subset_univ R₀))]
  have hRows' (i : Fin N) : (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),(|P (Z i) (Z j)|+τ*|B (Z i) (Z j)|))≤D*(N:ℝ)^(-γr) :=
    (hrow t ht Z hZ.1).2 i
  have hCrude' (z z' : Phase) : |P z z'|+τ*|B z z'|≤M := by
    refine (hCrude N (by omega) hN2 f hf φ hφ t ht z z').trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc' (by positivity : 0≤L))
      (by unfold charge;positivity)) (by unfold coreRadius;positivity)
  obtain ⟨hkc,hko,hkb⟩ := nearForce_properties δ σ χ hχ N (by omega) hδ hσ (by linarith)
  have hPrim := (primitive_transport hf hφ _ hkc hko hkb N τ t hwin).1
  have hPsym := (hPrim P (by change P∈({P,B}:Set (Phase→Phase→ℝ));simp)).2.1
  have hBsym := (hPrim B (by change B∈({P,B}:Set (Phase→Phase→ℝ));simp)).2.1
  obtain ⟨hPall,hBall⟩ := hTests Z hZ.2 (nearForce χ δ σ N) (by simp)
  have hGain' : (N:ℝ)^(-γp)≤(N:ℝ)^(-γ)/2 := by
    have hpow := hGain N (by omega)
    have hh : 2*(N:ℝ)^(-γp)≤(N:ℝ)^(-γp/2) := by
      have := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn.le (-γp))
      rw [← Real.rpow_add hn,show γp/2+(-γp)= -γp/2 by ring] at this
      exact this
    have hm := Real.rpow_le_rpow_of_exponent_le hn1 (show -γp/2≤-γ by linarith)
    linarith only [hh,hm]
  have hAr : 2*(A*D+A^2*M)/τ≤p*(N:ℝ)^(-γ)/2 := (hArith N (by omega)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hp) (by norm_num))
  have hA0 : 0≤A := by unfold A;positivity
  have hM0 : 0≤M := by unfold M charge coreRadius;positivity
  have hrowP (i : Fin N) : (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),|P (Z i) (Z j)|)≤D :=
    ((Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (mul_nonneg hτ.le (abs_nonneg _))).trans (hRows' i)).trans
      (mul_le_of_le_one_right hD.le (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)))
  have hrowB (i : Fin N) : (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),|τ*B (Z i) (Z j)|)≤D := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans ((hRows' i).trans
      (mul_le_of_le_one_right hD.le (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))))
    rw [abs_mul,abs_of_pos hτ]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hcard (S : Finset (Fin N)) (hSc : ((N-S.card:ℕ):ℝ)≤Cdel*L^Kdel*p) :
      ((R₀∪(Finset.univ\S)).card:ℝ)≤A := by
    have hc' : ((R₀∪(Finset.univ\S)).card:ℝ)≤(R₀.card:ℝ)+((Finset.univ\S).card:ℝ) := by
      exact_mod_cast Finset.card_union_le R₀ (Finset.univ\S)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin] at hc'
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowr hCr.le) hp
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowd hCdel.le) hp
    unfold A C
    nlinarith only [hc',hRc,hSc,h1,h2,show 0≤Cc*L^K*p by positivity,show 0≤L^K*p by positivity]
  have hcard0 : ((R₀∪(Finset.univ\S₀)).card:ℝ)≤A := by
    have he : Finset.univ\S₀=R₀ := by rw [hS₀];ext i;simp
    rw [he,Finset.union_self]
    exact hRc.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCr' hpowr (by positivity) hC.le) hp)
  have hRestrP := pairSum_restrict_from_rows P hPsym Z R₀ S₀ M D A (fun z z' => (le_add_of_nonneg_right (mul_nonneg hτ.le (abs_nonneg _))).trans (hCrude' z z'))
    hM0 hD.le hA0 hcard0 hrowP
  have hPbound : |pairSum S₀ P Z|≤p*(N:ℝ)^(-γ) := by
    have hA' := (div_le_iff₀ hτ).1 hAr
    have hP' := mul_le_mul_of_nonneg_left hGain' (mul_nonneg hp hτ.le)
    have hpos : 0≤p*(N:ℝ)^(-γ) := by positivity
    exact hRestrP.trans (by nlinarith only [hPall,hP',hA',mul_le_mul_of_nonneg_right hτ1 hpos])
  refine ⟨hR0.le.trans (hRc.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCr' hpowr (by positivity) hC.le) hp)),⟨hPbound,?_⟩,?_⟩
  · intro i
    have he : S₀.filter (fun j=>j≠i)=Finset.univ.filter (fun j=>j≠i ∧ j∉R₀) := by rw [hS₀];ext j;simp [and_comm]
    rw [he]
    exact (hRows' i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hD.le)
  · intro S hSc
    have hRestrB := pairSum_restrict_from_rows (fun z z' => τ*B z z') (fun z z' => by rw [hBsym z z']) Z R₀ S M D A
      (fun z z' => by rw [abs_mul,abs_of_pos hτ];exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hCrude' z z'))
      hM0 hD.le hA0 (hcard S hSc) hrowB
    rw [pairSum_scale,pairSum_scale,abs_mul,abs_mul,abs_of_pos hτ] at hRestrB
    have hA' := (div_le_iff₀ hτ).1 hAr
    have hB' := mul_le_mul_of_nonneg_left hGain' hp
    have h := mul_le_mul_of_nonneg_left (hBall.trans hB') hτ.le
    apply le_of_mul_le_mul_left _ hτ
    nlinarith only [hRestrB,h,hA']

end RepulsiveChaos.RestartRest
