module
public import ChaosF.Section6.Proofs.CurrentProbabilityCore
public import ChaosF.Section6.Proofs.CurrentPointAssembly
public import ChaosF.Section6.Proofs.CurrentOffGoodProduct
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Exact annulus-omission input, including the weighted sum of missing
source velocities. -/
def CurrentAnnulusInput : Prop :=
  ∀ (T pad Cf cf a : ℝ) (ha : 0 < a),
    ∃ C : ℝ,0 < C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Scales→I.InTime T→∀ back,
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z∈G,∀ D : Finset (Fin N),
        ((Dᶜ.filter fun i=>∃ k∈D,∃ u∈Icc I.a I.b,
          ‖(I.path E back u (Z i)).1-(I.path E back u (Z k)).1‖ < dPlus I.h N).card:ℝ)≤
        C*logScale N^m*(likelihoodScale N+∑ k∈D,(1+‖(Z k).2‖))

set_option maxHeartbeats 700000 in
/-- Combine the offset tests on the same coarse marks, then the slow
and annulus tests on the physical marks. This is a fixed-step test,
before the run or its physical lists are chosen. -/
theorem current_fixed_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20≤A) (a : ℝ) (ha : 0 < a)
    (Cl : ℝ) (ml : ℕ)
    (hShift : CurrentShiftInput) (hSigned : CurrentProtectedSignedInput)
    (hSlow : CurrentSlowInput) (hAnn : CurrentAnnulusInput) :
    ∃ m₀ : ℕ,∀ mc≥m₀,∃ C c : ℝ,0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→2≤N→F.Setup L.I.a P Bs T pad Cf cf N→
        L.Ok F (Cl*logScale N^ml)→L.InnerL→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f L.I.a N) G ∧ ∀ Z∈G,
        CurrentPointData F L χ Z A mc (Cl*logScale N^ml)
          (C*logScale N^m) (C*logScale N^m) (C*logScale N^m) (C*logScale N^m)
          (tiny L c) (tiny L c) (tiny L c) := by
  obtain ⟨Csh,csh,hCsh,hcsh,msh,nsh,hsh⟩ := hShift P Bs T pad Cf cf hP χ hχ (a+5) (by linarith) Cl ml
  obtain ⟨m₀,hm₀⟩ := hSigned P Bs T pad Cf cf hP χ hχ A hA (a+5) (by linarith) Cl ml
  obtain ⟨Cs,cs,hCs,hcs,ms,ns,hsl⟩ := hSlow P Bs T pad Cf cf hP (a+2) (by linarith) Cl ml
  obtain ⟨Ca,hCa,ma,na,han⟩ := hAnn T pad Cf cf (a+2) (by linarith)
  obtain ⟨no,hoff⟩ := current_offgood_product P hP Bs T pad Cf cf
  refine ⟨m₀,?_⟩
  intro mc hmc
  obtain ⟨Csi,csi,hCsi,hcsi,msi,nsi,hsi⟩ := hm₀ mc hmc
  let C := Csh+Csi+Cs+Ca+1
  let c := min csh (min csi cs)
  let m := msh+msi+ms+ma
  have hc : 0 < c := lt_min hcsh (lt_min hcsi hcs)
  refine ⟨C,c,by dsimp [C]; positivity,hc,m,nsh+nsi+ns+na+no,?_⟩
  intro F N L hn h2 hF hL hInner
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hlog := mid_logScale_one_le N h2
  have hlog₀ : 0≤logScale N := by linarith
  have hH : 0 < L.I.h := by rw [hInner.1]; unfold scH powScale; positivity
  have hOff₁ := hsh F N L (by omega) hF hL hInner
  have hOff₂ := hsi F N L (by omega) hF hL hInner
  have hOff := current_offgood_and (a:=a+4) hp
    (by simpa only [show a+4+1=a+5 from by ring] using hOff₁)
    (by simpa only [show a+4+1=a+5 from by ring] using hOff₂)
  obtain ⟨ξ,hξ,Goff,hGoff,hgood⟩ := hoff F N L.I.a (by omega) hF (a+4) _ hOff
  have hGoff' : SampleGood (a+2) 1 (productLaw F.E.f L.I.a N) Goff :=
    ⟨hGoff.1,by rw [one_mul]; exact hGoff.2.trans (by simpa only [show a+2+2=a+4 from by ring] using current_four_exp (a:=a+2) hp)⟩
  obtain ⟨Gs,hGs,hsGood⟩ := hsl F N L (by omega) hF hL hInner
  have hTime : L.I.InTime T :=
    ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans (hF.ok.stop.trans_eq hF.time)),hL.len⟩
  have hSc : L.I.Scales := Or.inl ⟨hInner.1,hInner.2.1⟩
  obtain ⟨Ga,hGa,haGood⟩ := han F.E hF.env hF.time N (by omega) h2 L.I hSc hTime false
  have hGa' : SampleGood (a+2) 1 (productLaw F.E.f L.I.a N) Ga := by simpa [Step.from'] using hGa
  let G := (Goff∩Gs)∩(Ga∩Ga)
  have hG : SampleGood a 1 (productLaw F.E.f L.I.a N) G :=
    current_sample_inter a hp
      (current_sample_inter (a+1) hp (by simpa only [show a+1+1=a+2 from by ring] using hGoff') (by simpa only [show a+1+1=a+2 from by ring] using hGs))
      (current_sample_inter (a+1) hp (by simpa only [show a+1+1=a+2 from by ring] using hGa') (by simpa only [show a+1+1=a+2 from by ring] using hGa'))
  refine ⟨G,hG,?_⟩
  intro Z hZ
  have hdom (D : ℝ) (hD : 0≤D) (hDC : D≤C) (k : ℕ) (hk : k≤m) :
      D*logScale N^k≤C*logScale N^m :=
    mul_le_mul hDC (pow_le_pow_right₀ hlog hk) (pow_nonneg hlog₀ _) (by dsimp [C]; linarith)
  have hshD := hdom Csh hCsh.le (by dsimp [C]; linarith) msh (by dsimp [m]; omega)
  have hsiD := hdom Csi hCsi.le (by dsimp [C]; linarith) msi (by dsimp [m]; omega)
  have hslD := hdom Cs hCs.le (by dsimp [C]; linarith) ms (by dsimp [m]; omega)
  have haD := hdom Ca hCa.le (by dsimp [C]; linarith) ma (by dsimp [m]; omega)
  have hsmall (d : ℝ) (hd : c≤d) : tiny L d≤tiny L c := by
    unfold tiny
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by linarith))
      (mul_nonneg (by linarith) hH.le)
  have hp₀ : 0≤likelihoodScale N := by linarith
  have hss : 0≤sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hOffZ := hgood Z hZ.1.1
  let Zh := currentOffsetUp (scRf N) Z ξ
  have heZ : shift Zh ξ=Z := current_offset_down_up (scRf N) Z ξ
  obtain ⟨hShZ,hSigZ⟩ := hOffZ
  obtain ⟨S,hS,hSA,hSsum,hSrow⟩ := hSigZ
  change S⊆F.canon L.I.a (shift Zh ξ) A mc at hSA
  change |∑ i∈S,∑ j∈S.filter (fun j=>i < j),
    currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤tiny L csi at hSsum
  change ∀ i∈S,∑ j∈S.erase i,|currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤
    Csi*logScale N^msi*sStar2 F.E N at hSrow
  rw [heZ] at hSA hSsum hSrow
  change ∀ S₀ : Finset (Fin N),L.I.Prices F.E false (Cl*logScale N^ml) S₀ (shift Zh ξ) →
    ∀ S'⊆S₀,(∀ i∈S',∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,
      dPlus L.I.h N≤‖(F.rel L.I.a (shift Zh ξ) i k u).1‖)→
      ∃ O : Finset (Fin N),(O.card:ℝ)≤Csh*logScale N^msh*likelihoodScale N ∧
        ∑ i∈S'\O,∑ j∈(S'\O).erase i,
          |F.mult L.I.a (shift Zh ξ) i j*F.work L.I.a (shift Zh ξ) (Icc L.I.a L.I.b) i j-
            F.workAt L.I.a (shift Zh ξ) (ycur F L χ Zh (shift Zh ξ) i j) (Icc L.I.a L.I.b) i j|≤tiny L csh at hShZ
  rw [heZ] at hShZ
  refine ⟨?_,?_,?_⟩
  · intro D
    have h := haGood Z hZ.2.1 D
    simp [Step.from'] at h
    refine h.trans (mul_le_mul_of_nonneg_right haD ?_)
    exact add_nonneg hp₀ (sum_nonneg fun k _=>by positivity)
  · obtain ⟨O,hO,hSlowZ⟩ := hsGood Z hZ.1.2
    refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hslD hp₀),?_⟩
    have h := hSlowZ.trans (hsmall cs ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [currentSlowWeight,currentRaw,hF.prof,abs_mul,abs_of_nonneg (show 0≤charge N by unfold charge; positivity)] using h
  · refine ⟨Zh,S,hS.trans (mul_le_mul_of_nonneg_right hsiD hp₀),hSA,?_ ,?_,?_⟩
    · simpa only [frameFinePairs] using hSsum.trans (hsmall csi ((min_le_right _ _).trans (min_le_left _ _)))
    · intro i hi
      exact (hSrow i hi).trans (mul_le_mul_of_nonneg_right hsiD hss)
    · intro S₀ hprices S' hS' hsep
      obtain ⟨O,hO,hrest⟩ := hShZ S₀ hprices S' hS' hsep
      exact ⟨O,hO.trans (mul_le_mul_of_nonneg_right hshD hp₀),hrest.trans (hsmall csh (min_le_left _ _))⟩

end ChaosF.Proofs
