module
public import ChaosF.Section6.Proofs.CurrentAnnulusList
public import ChaosF.Section6.Proofs.CurrentListComparison
public import ChaosF.Section6.Proofs.CurrentStepGeometry
public import ChaosF.Section6.Proofs.CurrentVlasovPrice

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7

/-- Local current data on one realized array. The signed row cap is
retained with its signed-sum witness. All set quantifiers are over
finite lists, and the outer product-law event can be chosen on the
canonical restart without dependence on the physical run. -/
structure CurrentPointData {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Z : Config N) (A : ℝ) (mc : ℕ) (Λ Λa Bsh Bsig Bslow eSh eSig eSlow : ℝ) : Prop where
  annulus : ∀ D : Finset (Fin N),
    ((Dᶜ.filter fun i=>∃ k∈D,∃ u∈Icc L.I.a L.I.b,
      ‖(L.I.path F.E false u (Z i)).1-(L.I.path F.E false u (Z k)).1‖ < dPlus L.I.h N).card:ℝ)≤
      Λa*(likelihoodScale N+∑ k∈D,(1+‖(Z k).2‖))
  slow : ∃ O : Finset (Fin N),(O.card:ℝ)≤Bslow*likelihoodScale N ∧
    ∑ i∈Finset.univ\O,∑ j∈(Finset.univ\O).erase i,|currentSlowWeight F L Z i j|≤eSlow
  shifts : ∃ Zh : Config N,∃ C : Finset (Fin N),
    (Cᶜ.card:ℝ)≤Bsig*likelihoodScale N ∧ C⊆F.canon L.I.a Z A mc ∧
    |frameFinePairs C (currentSignedWeight F L χ Zh Z)|≤eSig ∧
    (∀ i∈C,∑ j∈C.erase i,|currentSignedWeight F L χ Zh Z i j|≤Bsig*sStar2 F.E N) ∧
    ∀ S₀ : Finset (Fin N),L.I.Prices F.E false Λ S₀ Z→∀ S⊆S₀,
      (∀ i∈S,∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,
        dPlus L.I.h N≤‖(F.rel L.I.a Z i k u).1‖)→
      ∃ O : Finset (Fin N),(O.card:ℝ)≤Bsh*likelihoodScale N ∧
        ∑ i∈S\O,∑ j∈(S\O).erase i,
          |F.mult L.I.a Z i j*F.work L.I.a Z (Icc L.I.a L.I.b) i j-
            F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j|≤eSh

set_option maxHeartbeats 700000 in
/-- Deterministic assembly of the current-step estimate. The absolute
shift test and signed shifted-reference test are put on one common
list. The only complete-component deletion needed in the output list
is for the uncapped slow part; the other omissions are restored at
the fast pair cap. -/
theorem current_point_assembly {N : ℕ} (F : Pred) (L : Restart N) (I : Step N)
    (χ : ℝ→ℝ) (Z : ℝ→Config N) (A : ℝ) (mc m : ℕ) (c₀ Λ₀ Λ Λa Bsh Bsig Bslow : ℝ)
    (Kp Kv eSh eSig eSlow eProj : ℝ) (S₀ : Finset (Fin N))
    {Bs : ℕ→ℝ} (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hN : 2≤N) (hβ : BetaRange F.E.β)
    (ha : I.a=L.I.a) (hb : I.b=L.I.b) (hh' : I.h=L.I.h) (hd : I.d=L.I.d)
    (hh : 0 < I.h) (ht : I.a≤I.b) (hR : 20*scRf N≤I.d/2)
    (hp : likelihoodScale N≤I.P) (hΛ₀ : 0≤Λ₀) (hΛ : Λ₀≤Λ)
    (hΛa : 0≤Λa) (hBsh : 0≤Bsh) (hBsig : 0≤Bsig) (hBslow : 0≤Bslow)
    (hKp : 0≤Kp) (hKv : 0≤Kv)
    (hList : StepList I F.E χ Z c₀ Λ₀ m S₀)
    (hData : CurrentPointData F L χ (Z I.a) A mc Λ Λa Bsh Bsig Bslow eSh eSig eSlow)
    (hPair : ∀ Q : Finset (Fin N),let C := F.canon L.I.a (Z I.a) A mc
      |F.Pi L.I.a (Z I.a) (fun _=>0) (Icc L.I.a L.I.b) C-
        F.Pi L.I.a (Z I.a) (fun _=>0) (Icc L.I.a L.I.b) (C\Q)|≤Kp*(Q.card:ℝ)*sStar2 F.E N)
    (hVcap : ∀ i j,|currentVlasovWeight F L (Z I.a) i j|≤Kv*sStar2 F.E N ∧
      (currentVlasovWeight F L (Z I.a) i j≠0→∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a (Z I.a) i j t).1‖≤20*scRf N))
    (hRaw : ∀ i j,IntervalIntegrable (currentRaw F L.I.a (Z I.a) i j) volume L.I.a L.I.b)
    (hProj : ∀ B : Finset (Fin N),
      |I.work F.E (fineK F.E F.Kt N) B (I.ref F.E Z false)-frameFinePairs B (currentFullWeight F L (Z I.a))|≤eProj) :
    ∃ S⊆S₀,I.IsList Z (Λ₀+(m:ℝ)*Bslow) m S ∧
      ∀ B⊆S,∀ Λ' : ℝ,I.IsList Z Λ' m B→
        |F.Pi L.I.a (Z I.a) (fun _=>0) (Icc L.I.a L.I.b) (F.canon L.I.a (Z I.a) A mc)-
          I.work F.E (fineK F.E F.Kt N) B (I.ref F.E Z false)|≤
          (Kp+(m:ℝ)*Kv+2*Bsig)*(Λ'+Bsig+Λ₀+Λa*(1+Λ₀)+Bsh)*I.P*sStar2 F.E N+
          eSh+eSig+eSlow+eProj := by
  have hss : 0≤sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hAnn : ∀ D : Finset (Fin N),
    ((Dᶜ.filter fun i=>∃ k∈D,∃ u∈Icc I.a I.b,
      ‖(I.path F.E false u (Z I.a i)).1-(I.path F.E false u (Z I.a k)).1‖ < dPlus I.h N).card:ℝ)≤
      Λa*(likelihoodScale N+∑ k∈D,(1+‖(Z I.a k).2‖)) := by
    intro D
    simpa only [Step.path,Step.from',if_false,ha,hb,hh'] using hData.annulus D
  obtain ⟨Rann,hRann,hRannCard,hRannSep⟩ :=
    current_annulus_list I F.E Z χ c₀ Λ₀ Λa m S₀ hList hh ht hΛa hp hAnn
  obtain ⟨Oslow,hOslow,hSlow⟩ := hData.slow
  obtain ⟨S,hS,hSslow,hListS⟩ := current_component_remove I Z S₀ Oslow Λ₀ Bslow m hList.contact.list
    (hOslow.trans (mul_le_mul_of_nonneg_left hp hBslow))
  obtain ⟨Zh,C,hCcard,hCA,hCsum,hCrow,hShift⟩ := hData.shifts
  have hprices := current_prices_geometry I L.I F.E ha hb hh' hd false Λ₀ S₀ (Z I.a) (by simpa [Step.from'] using hList.prices false)
  have hprices' := current_prices_mono L.I F.E false S₀ (Z I.a) Λ₀ Λ hΛ (by rw [←hh']; exact hh.le) hprices
  have hsep (i : Fin N) (hi : i∈Rann) (k : Fin N) (hk : k∉S₀) (u : ℝ) (hu : u∈Icc L.I.a L.I.b) :
      dPlus L.I.h N≤‖(F.rel L.I.a (Z I.a) i k u).1‖ := by
    have h := hRannSep i hi k hk u (by simpa only [ha,hb] using hu)
    simpa [hh',ha,Step.ref,Step.from',Env.bar,Pred.rel,Pred.path,Prod.fst_sub] using h
  obtain ⟨Osh,hOsh,hShift⟩ := hShift S₀ hprices' Rann hRann hsep
  let R := Rann\Osh
  have hRcard : (Rᶜ.card:ℝ)≤(Λ₀+Λa*(1+Λ₀)+Bsh)*I.P := by
    have hsub : Rᶜ⊆Rannᶜ∪Osh := by
      intro i hi
      simp only [R,Finset.mem_compl,Finset.mem_sdiff,not_and_or,not_not] at hi
      simpa only [Finset.mem_union,Finset.mem_compl] using hi
    have hcard : (Rᶜ.card:ℝ)≤(Rannᶜ.card:ℝ)+Osh.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Rannᶜ Osh)
    exact (hcard.trans (add_le_add hRannCard (hOsh.trans (mul_le_mul_of_nonneg_left hp hBsh)))).trans_eq (by ring)
  refine ⟨S,hS,hListS,?_⟩
  intro B hB Λ' hListB
  let A' := F.canon L.I.a (Z I.a) A mc
  let w := fun i j=>F.mult L.I.a (Z I.a) i j*F.work L.I.a (Z I.a) (Icc L.I.a L.I.b) i j
  let v := fun i j=>F.workAt L.I.a (Z I.a) (ycur F L χ Zh (Z I.a) i j) (Icc L.I.a L.I.b) i j
  let z := currentVlasovWeight F L (Z I.a)
  have hPiEq (D : Finset (Fin N)) : F.Pi L.I.a (Z I.a) (fun _=>0) (Icc L.I.a L.I.b) D=frameFinePairs D w := by
    simp only [Pred.Pi,frameFinePairs,w,pi_mark_zero,mul_one]
  have hcapA (Q : Finset (Fin N)) :
      |frameFinePairs A' w-frameFinePairs (A'\Q) w|≤(Kp*sStar2 F.E N)*(Q.card:ℝ) := by
    rw [←hPiEq,←hPiEq]
    exact (hPair Q).trans_eq (by ring)
  have hcapB := current_vlasov_deletion F L I Z S₀ B ((N:ℝ)^(-c₀)*I.d) Λ₀ Λ' m m (Kv*sStar2 F.E N)
    (mul_nonneg hKv hss) hsm ha hb hR hList.contact (hB.trans hS) hListB hVcap
  have hcapB' (Q : Finset (Fin N)) :
      |frameFinePairs B z-frameFinePairs (B\Q) z|≤((m:ℝ)*Kv*sStar2 F.E N)*(Q.card:ℝ) :=
    (hcapB Q).trans_eq (by ring)
  have hsym : ∀ i j,v i j-z i j=v j i-z j i := current_signed_symm F L χ Zh (Z I.a) hsm
  have hcmp := current_list_comparison A' B C R w v z
    (Kp*sStar2 F.E N) ((m:ℝ)*Kv*sStar2 F.E N) (Bsig*sStar2 F.E N) eSh eSig
    hCA (mul_nonneg hKp hss) (by positivity) (mul_nonneg hBsig hss)
    hcapA hcapB' hsym hCrow hShift hCsum
  have hbudget : (Bᶜ.card:ℝ)+Cᶜ.card+Rᶜ.card≤
      (Λ'+Bsig+Λ₀+Λa*(1+Λ₀)+Bsh)*I.P := by
    exact (add_le_add (add_le_add hListB.missing (hCcard.trans (mul_le_mul_of_nonneg_left hp hBsig))) hRcard).trans_eq (by ring)
  have hcmp' : |frameFinePairs A' w-frameFinePairs B z|≤
      (Kp+(m:ℝ)*Kv+2*Bsig)*(Λ'+Bsig+Λ₀+Λa*(1+Λ₀)+Bsh)*I.P*sStar2 F.E N+eSh+eSig := by
    refine hcmp.trans ?_
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbudget (by positivity)) le_rfl) le_rfl).trans_eq (by ring)
  have hBslow : B⊆Finset.univ\Oslow := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ho=>Finset.disjoint_left.mp hSslow (hB hi) ho⟩
  have hslow := current_slow_restrict F L (Z I.a) B (Finset.univ\Oslow) hBslow eSlow
    (by simpa only [ha,hb] using ht) hRaw hSlow
  have hproj := hProj B
  rw [abs_sub_comm] at hslow hproj
  rw [hPiEq]
  change |frameFinePairs A' w-I.work F.E (fineK F.E F.Kt N) B (I.ref F.E Z false)|≤_
  calc
    _ = |(frameFinePairs A' w-frameFinePairs B z)+(frameFinePairs B z-frameFinePairs B (currentFullWeight F L (Z I.a)))+
        (frameFinePairs B (currentFullWeight F L (Z I.a))-I.work F.E (fineK F.E F.Kt N) B (I.ref F.E Z false))| := by congr 1; ring
    _ ≤ _ := by
      linarith [hcmp',hslow,hproj,
        abs_add_le (frameFinePairs A' w-frameFinePairs B z) (frameFinePairs B z-frameFinePairs B (currentFullWeight F L (Z I.a))),
        abs_add_le ((frameFinePairs A' w-frameFinePairs B z)+(frameFinePairs B z-frameFinePairs B (currentFullWeight F L (Z I.a))))
          (frameFinePairs B (currentFullWeight F L (Z I.a))-I.work F.E (fineK F.E F.Kt N) B (I.ref F.E Z false))]

end ChaosF.Proofs
